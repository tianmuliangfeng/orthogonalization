import hashlib
import json
from pathlib import Path
import time
from core import torch
from data import PackedData, sha


def read(path):
    return json.loads(Path(path).read_text())


def write_json(path, value):
    path = Path(path); temporary = path.with_suffix(path.suffix+'.partial')
    temporary.write_text(json.dumps(value, indent=2, allow_nan=False)+'\n', encoding='utf-8')
    temporary.replace(path)


def digest_json(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def build_panels(data, config):
    p = config['panels']; groups = [[], []]
    for line in (data.root/'documents.jsonl').read_text().splitlines():
        doc = json.loads(line)
        if doc['partition'] != 'probe_discovery' or doc['start'] < p['exclude_before_token'] or doc['tokens'] < p['sequence_length']+1:
            continue
        groups[int(doc['document_sha256'][-16:],16)%2].append(doc)
    panels = {}
    for name, group in zip(('selection','confirmation'),groups):
        chosen = sorted(group, key=lambda d:d['document_sha256'])[:p['sequences_each']]
        if len(chosen) != p['sequences_each']:
            raise ValueError('insufficient independent documents')
        panels[name] = [{'document_sha256':d['document_sha256'],'start':d['start'],
                         'length':p['sequence_length']} for d in chosen]
    assert not {d['document_sha256'] for d in panels['selection']} & {d['document_sha256'] for d in panels['confirmation']}
    used={d['document_sha256'] for group in panels.values() for d in group}
    reserved=sorted([d for group in groups for d in group if d['document_sha256'] not in used],key=lambda d:d['document_sha256'])[:p['branch_holdout_sequences']]
    assert len(reserved)==p['branch_holdout_sequences']
    panels['branch_holdout']=[{'document_sha256':d['document_sha256'],'start':d['start'],'length':p['sequence_length']} for d in reserved]
    return panels


@torch.no_grad()
def evaluate_panels(engine, panels):
    engine.model.eval(); engine.sync(); begin = time.perf_counter(); result = {}
    for name, documents in panels.items():
        losses = []
        for doc in documents:
            x,y = engine.data.batch('probe_discovery',doc['start'],1,engine.device)
            _,loss = engine.model(x,y,return_logits=False)
            losses.append(float(loss))
        if not all(__import__('math').isfinite(x) for x in losses):
            raise FloatingPointError('nonfinite evaluation')
        result[name] = {'mean':sum(losses)/len(losses),'document_losses':losses,
                        'tokens':len(losses)*engine.c['model']['sequence_length'],'precision':'fp32'}
    engine.sync()
    return {'panels':result,'seconds':time.perf_counter()-begin,'step':engine.step}


def tensor_checkpoint(path, state):
    path=Path(path);temporary=path.with_suffix('.partial')
    if __import__('shutil').disk_usage(path.parent).free < 5*2**30:
        raise RuntimeError('less than 5 GiB free for atomic checkpoint')
    torch.save(state,temporary);temporary.replace(path)
    pointer={'name':path.name,'bytes':path.stat().st_size,'sha256':sha(path)}
    write_json(path.with_suffix('.json'),pointer)
    return pointer


def source_hashes():
    here=Path(__file__).resolve().parent
    runtime=('core.py','io_utils.py','prepare.py','branch.py','run.py','test_core.py')
    result={f'04_low_rank_branch/{name}':sha(here/name) for name in runtime}
    for name in ('engine.py','reference.py','temporal_math.py','data.py'):
        result[f'03_124m_pair/{name}']=sha(here.parent/'03_124m_pair'/name)
    return result
