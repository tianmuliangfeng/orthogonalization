"""Verified FineWeb streams. Matched sequential packed batches for both optimizers."""
import hashlib
import json
from pathlib import Path
import numpy as np
import torch


def sha(path):
    h=hashlib.sha256()
    with open(path,'rb') as f:
        for chunk in iter(lambda:f.read(2**20),b''):h.update(chunk)
    return h.hexdigest()


class PackedData:
    def __init__(self,root,sequence_length,validation_tokens):
        self.root=Path(root);self.sequence=sequence_length
        m=json.loads((self.root/'manifest.json').read_text())
        if m['schema']!='temporal_data_v1' or m['status']!='COMPLETE':raise ValueError('invalid dataset')
        if m.get('provenance',{}).get('synthetic'):raise ValueError('synthetic formal dataset rejected')
        if sha(self.root/'documents.jsonl')!=m['documents_sha256']:raise ValueError('document checksum mismatch')
        self.tokens={}
        for part,spec in m['files'].items():
            path=(self.root/spec['name']).resolve()
            if path.parent!=self.root.resolve() or sha(path)!=spec['sha256'] or path.stat().st_size!=2*spec['tokens']:raise ValueError('token checksum/size mismatch')
            array=np.memmap(path,dtype='<u2',mode='r')
            if int(array.max())>=50257:raise ValueError('invalid token id')
            self.tokens[part]=array
        seen=set();end={k:0 for k in self.tokens}
        for line in (self.root/'documents.jsonl').read_text().splitlines():
            d=json.loads(line);key=d['document_sha256'];part=d['partition']
            expected='probe_discovery' if int(key[:16],16)%20==0 else 'train'
            if key in seen or part!=expected or d['start']!=end[part]:raise ValueError('split or coverage mismatch')
            seen.add(key);end[part]+=d['tokens']
        if end!={k:v['tokens'] for k,v in m['files'].items()}:raise ValueError('incomplete coverage')
        if validation_tokens%sequence_length or validation_tokens+1>len(self.tokens['probe_discovery']):raise ValueError('invalid validation budget')
        self.validation_tokens=validation_tokens
        self.identity={'manifest_sha256':sha(self.root/'manifest.json'),'documents_sha256':m['documents_sha256'],
            'files':m['files'],'sequence_length':sequence_length,'validation_tokens':validation_tokens,
            'sampling':'sequential packed token stream; no training wrap permitted; document-disjoint validation prefix',
            'evidence_role':'existing_discovery_corpus_not_external_final_holdout'}

    def batch(self,part,start,sequences,device):
        length=sequences*self.sequence;end=start+length+1
        if end>len(self.tokens[part]):raise ValueError('dataset exhausted; training wrap forbidden')
        a=np.array(self.tokens[part][start:end],dtype=np.int64)
        x=torch.from_numpy(a[:-1].reshape(sequences,self.sequence)).to(device)
        y=torch.from_numpy(a[1:].reshape(sequences,self.sequence)).to(device)
        return x,y
