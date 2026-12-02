"""Condition-number-bounded covariance factors without changing the parent optimizer."""
import os
os.environ.setdefault('CUBLAS_WORKSPACE_CONFIG',':4096:8')
import math
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'04_low_rank_branch'))
from core import Engine, torch, install, to_device, corrected_direction, parameter_digest, cpu_tree
from io_utils import read, write_json, sha, digest_json, evaluate_panels, tensor_checkpoint, PackedData


def cap_factor(factor, cap, rho_max=.25):
    if not math.isfinite(cap) or cap<1:raise ValueError('condition cap must be finite and >= 1')
    background=float(factor['background']);top=float(factor['excess'].max())
    if background<=0 or top<0:raise ValueError('invalid covariance spectrum')
    rho=0. if cap==1 or top==0 else min(rho_max,background*(cap*cap-1)/top)
    scaled={**factor,'excess':factor['excess']*rho}
    actual=math.sqrt(1+float(scaled['excess'].max())/background)
    assert actual<=cap*(1+1e-6)
    return scaled,{'rho':rho,'condition_cap':cap,'actual_condition':actual,'background':background,'original_top_excess':top}


def cap_factors(factors, cap, rho_max=.25):
    pairs={n:cap_factor(f,cap,rho_max) for n,f in factors.items()}
    return {n:p[0] for n,p in pairs.items()},{n:p[1] for n,p in pairs.items()}


def source_hashes():
    here=Path(__file__).resolve().parent
    files={f'05_bounded_strength/{name}':sha(here/name) for name in ('bounded.py','screen.py','train_branch.py','run.py','test_bounded.py')}
    for stage,names in [('04_low_rank_branch',('core.py','io_utils.py')),
                        ('03_124m_pair',('engine.py','reference.py','temporal_math.py','data.py'))]:
        for name in names:files[f'{stage}/{name}']=sha(here.parent/stage/name)
    return files


def panels_for_stage(data,parent_panels,count):
    # Reused panels are explicitly development data, not fresh confirmations.
    result={'development_selection':parent_panels['selection'],
            'development_confirmation':parent_panels['confirmation'],
            'fresh_confirmation':parent_panels['branch_holdout']}
    used={d['document_sha256'] for group in parent_panels.values() for d in group}
    eligible=[]
    for line in (data.root/'documents.jsonl').read_text().splitlines():
        d=__import__('json').loads(line)
        if d['partition']=='probe_discovery' and d['start']>=524289 and d['tokens']>=1025 and d['document_sha256'] not in used:
            eligible.append(d)
    chosen=sorted(eligible,key=lambda d:d['document_sha256'])[:count]
    if len(chosen)!=count:raise ValueError('not enough unused branch documents')
    result['branch_holdout']=[{'document_sha256':d['document_sha256'],'start':d['start'],'length':1024} for d in chosen]
    ids=[d['document_sha256'] for group in result.values() for d in group]
    assert len(ids)==len(set(ids))
    return result


def load_parent(c,data_root):
    parent=Path(c['parent_prepared']);contract=read(parent/'contract.json');pointer=read(parent/'common_step80.json')
    assert pointer['sha256']==c['parent_checkpoint_sha256']==sha(parent/pointer['name'])
    data=PackedData(data_root,1024,contract['base_config']['validation_tokens'])
    assert data.identity==contract['dataset']
    assert sha(parent/'panels.json')==contract['panels_sha256']
    e=Engine(contract['base_config'],'newton_full',data);targets=contract['experiment']['targets'];install(e,targets)
    state=torch.load(parent/pointer['name'],map_location='cpu',weights_only=False)
    assert state['contract_hash']==digest_json(contract)
    e.restore(state['engine']);assert e.step==c['parent_step']
    initial=parameter_digest(e.model);assert initial==state['branchpoint_parameter_sha256']
    return e,state,contract,read(parent/'panels.json'),pointer
