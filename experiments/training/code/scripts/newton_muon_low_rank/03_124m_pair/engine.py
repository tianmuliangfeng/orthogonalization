"""Matched 124M training, complete momentum state, and checkpoint round-trip support."""
import copy
import hashlib
import math
import time
import numpy as np
import torch
from reference import ModelConfig,LlamaForCausalLM,ReferenceMuon,SharedInputNewtonMuon


def parameter_digest(model):
    h=hashlib.sha256()
    for name,p in model.named_parameters():
        h.update(name.encode());h.update(p.detach().cpu().contiguous().numpy().tobytes())
    return h.hexdigest()


def cpu_tree(x):
    if isinstance(x,torch.Tensor):return x.detach().cpu()
    if isinstance(x,dict):return {k:cpu_tree(v) for k,v in x.items()}
    if isinstance(x,list):return [cpu_tree(v) for v in x]
    if isinstance(x,tuple):return tuple(cpu_tree(v) for v in x)
    return x


class RestorableNewtonMuon(SharedInputNewtonMuon):
    def load_state_dict(self,state_dict):
        state_dict=copy.deepcopy(state_dict)
        expected={s['name']:s['kind'] for s in self._groups}
        observed={s['precond_group_name']:s['precond_kind'] for s in state_dict['state'].values() if 'precond_group_name' in s}
        if observed!=expected:raise ValueError('checkpoint preconditioner mapping mismatch')
        result=super().load_state_dict(state_dict)
        # PyTorch casts iterable optimizer state recursively; restore string metadata.
        for spec in self._groups:
            state=self.state[spec['members'][0]]
            state['precond_group_name']=spec['name'];state['precond_kind']=spec['kind']
        return result


class Engine:
    def __init__(self,c,method,data,device='cuda'):
        self.c=copy.deepcopy(c);self.method=method;self.data=data;self.device=torch.device(device)
        torch.use_deterministic_algorithms(c.get('deterministic_algorithms',False))
        torch.set_num_threads(1);torch.manual_seed(c['seed'])
        torch.backends.cuda.matmul.allow_tf32=False;torch.backends.cudnn.allow_tf32=False
        self.model=LlamaForCausalLM(ModelConfig(**c['model']),method)
        self.initial_sha256=parameter_digest(self.model);self.model.to(self.device)
        torch.set_num_threads(c['cpu_threads'])
        matrices=[p for _,p in self.model.matrix_named_parameters()]
        if method=='newton_full':self.opt=RestorableNewtonMuon(matrices,self.model.preconditioner_groups(),**c['newton'])
        elif method=='muon':self.opt=ReferenceMuon(matrices,**{k:c['newton'][k] for k in ('lr','momentum','ns_steps')})
        else:raise ValueError(method)
        self.adam=torch.optim.AdamW([p for _,p in self.model.backup_named_parameters()],lr=c['adam_lr'],betas=(.9,.95),eps=1e-8,weight_decay=0)
        self.step=0;self.training_seconds=0.;self.validation_seconds=0.;self.prefix_sha256=None

    def sync(self):
        if self.device.type=='cuda':torch.cuda.synchronize()

    def amp(self):
        import contextlib
        return torch.autocast('cuda',dtype=torch.bfloat16) if self.device.type=='cuda' else contextlib.nullcontext()

    def update(self):
        self.model.train();self.model.zero_grad(set_to_none=True)
        completed=self.step;cooldown=self.c['warmdown_steps']
        schedule_steps=self.c.get('schedule_steps',self.c['steps'])
        multiplier=1. if completed<schedule_steps-cooldown else max(0.,(schedule_steps-completed)/max(1,cooldown))
        self.opt.param_groups[0]['lr']=self.c['newton']['lr']*multiplier
        self.adam.param_groups[0]['lr']=self.c['adam_lr']*multiplier
        refresh=isinstance(self.opt,SharedInputNewtonMuon) and self.opt.precond_flag_for_step(completed)
        micro=self.c['microbatch'];global_batch=self.c['global_batch'];seq=self.c['model']['sequence_length']
        accumulation=global_batch//micro;total=0.
        self.sync();start=time.perf_counter()
        for j in range(accumulation):
            offset=(completed*global_batch+j*micro)*seq
            x,y=self.data.batch('train',offset,micro,self.device)
            with self.amp():_,loss=self.model(x,y,return_logits=False,precond_flag=refresh)
            (loss/accumulation).backward();total+=float(loss.detach())/accumulation
        if not math.isfinite(total):raise FloatingPointError('nonfinite loss')
        if not all(bool(torch.isfinite(p.grad).all()) for p in self.model.parameters()):raise FloatingPointError('nonfinite gradient')
        # Original trainer ordering: backup AdamW then hidden matrix optimizer.
        self.adam.step();self.opt.step();self.model.zero_grad(set_to_none=True)
        self.sync();elapsed=time.perf_counter()-start;self.training_seconds+=elapsed;self.step+=1
        if self.step==31:self.prefix_sha256=parameter_digest(self.model)
        return {'step':self.step,'train_loss':total,'lr_multiplier':multiplier,'refresh':refresh,'step_seconds':elapsed,
                'training_seconds':self.training_seconds,'tokens':self.step*global_batch*seq}

    @torch.no_grad()
    def evaluate(self,fp32=False):
        import contextlib
        self.model.eval();self.sync();start=time.perf_counter();total=0.;count=0
        seq=self.c['model']['sequence_length'];micro=1 if fp32 else self.c['eval_microbatch'];budget=self.c['validation_tokens']
        for offset in range(0,budget,micro*seq):
            batch=min(micro,(budget-offset)//seq);x,y=self.data.batch('probe_discovery',offset,batch,self.device)
            with contextlib.nullcontext() if fp32 else self.amp():_,loss=self.model(x,y,return_logits=False)
            total+=float(loss)*y.numel();count+=y.numel()
        self.sync();self.validation_seconds+=time.perf_counter()-start
        if count!=budget or not math.isfinite(total):raise ValueError('invalid validation')
        return {'step':self.step,'tokens':self.step*self.c['global_batch']*seq,'val_loss':total/count,
                'validation_tokens':count,'precision':'fp32' if fp32 else 'bf16','training_seconds':self.training_seconds}

    def snapshot(self):
        return cpu_tree({'step':self.step,'model':self.model.state_dict(),'matrix_optimizer':self.opt.state_dict(),
            'backup_optimizer':self.adam.state_dict(),'torch_rng':torch.get_rng_state(),
            'cuda_rng':torch.cuda.get_rng_state() if self.device.type=='cuda' else None,
            'initial_sha256':self.initial_sha256,'prefix_sha256':self.prefix_sha256,
            'training_seconds':self.training_seconds,'validation_seconds':self.validation_seconds})

    def restore(self,state):
        if state['initial_sha256']!=self.initial_sha256:raise ValueError('initialization mismatch')
        self.model.load_state_dict(state['model']);self.opt.load_state_dict(copy.deepcopy(state['matrix_optimizer']))
        self.adam.load_state_dict(copy.deepcopy(state['backup_optimizer']));self.step=state['step']
        self.prefix_sha256=state['prefix_sha256'];self.training_seconds=state['training_seconds'];self.validation_seconds=state['validation_seconds']
        torch.set_rng_state(state['torch_rng'])
        if self.device.type=='cuda':torch.cuda.set_rng_state(state['cuda_rng'])
