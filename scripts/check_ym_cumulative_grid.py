#!/usr/bin/env python3
"""Checkpointed actual L=4 cumulative Taylor quadrature; float64 integrands.
Prepare exact external aliases once, run bounded independent nodes, then collect.
Never interpret an incomplete grid or the resulting finite sum as a directed AF proof.
"""
import argparse
import hashlib
import json
import os
from fractions import Fraction
from itertools import product
from pathlib import Path
import numpy as np
import torch as t
from check_ym_exact_external_alias_taylor import run as exact_aliases
from check_ym_mixed_wave_taylor import Taylor

SOURCES=("check_ym_exact_external_alias_taylor.py","check_ym_mixed_wave_taylor.py",
         "check_ym_mixed_wave_generated.py","check_ym_lifted_directed_strip.py",
         "check_ym_cumulative_grid.py")

def signature():
    base=Path(__file__).resolve().parent
    return {n:hashlib.sha256((base/n).read_bytes()).hexdigest() for n in SOURCES}

def save(path,data):
    tmp=path.with_suffix(f'.{os.getpid()}.tmp')
    tmp.write_text(json.dumps(data,sort_keys=True,allow_nan=False)+'\n')
    tmp.replace(path)

def load(path):return json.loads(path.read_text())

def prepare(root):
    qs=exact_aliases();flags=list(product((0,1),repeat=4));aliases=[]
    for k,q in zip(flags,qs):
        if any(any(x!=0 for x in a) for a in q):
            aliases.append({'flags':list(k),'jets':[[str(x) for x in a] for a in q]})
    assert len(aliases)==3
    save(root/'aliases.json',{'sources':signature(),'aliases':aliases})

def read_aliases(root):
    r=load(root/'aliases.json');assert r['sources']==signature(), 'stale alias certificate'
    out=[]
    for a in r['aliases']:
        q=np.zeros((3,4,3),complex)
        for j,vec in enumerate(a['jets']):q[j,:,2]=[float(Fraction(x))*1j**j for x in vec]
        out.append((np.pi*np.array(a['flags']),t.as_tensor(q)))
    return out

def evaluate(root,M,part,start,count):
    aa=read_aliases(root);N=M if part=='outer' else 2*M
    h=Taylor(2 if part=='outer' else 1)
    haar=h.haar() if part=='outer' else sum(h.haar(q,p,.5) for p,q in aa)
    for i in range(start,min(start+count,N**4)):
        path=root/f'M{M}-{part}-{i}.json'
        if path.exists():
            r=load(path);assert r['sources']==signature() and (r['grid'],r['part'],r['index'])==(M,part,i)
            continue
        k=2*np.pi*np.array(np.unravel_index(i,(N,)*4))/N
        if part=='outer':td,ds=h.integrand(k);row=td+ds.sum(0)
        else:
            row=np.zeros(3)
            for p,q in aa:
                td,ds=h.integrand(k,q,p,.5);row+=td+ds.sum(0)
        save(path,{'sources':signature(),'grid':M,'part':part,'index':i,'det':row.tolist(),'haar':haar.tolist()})
        print('CHECKPOINT',path,flush=True)

def collect(root,M):
    vals={};counts={};complete=True
    for part,N in [('outer',M),('prior',2*M)]:
        rows=[];haars=[]
        for i in range(N**4):
            path=root/f'M{M}-{part}-{i}.json'
            if not path.exists():continue
            r=load(path);assert r['sources']==signature() and (r['grid'],r['part'],r['index'])==(M,part,i)
            rows.append(r['det']);haars.append(r['haar'])
        counts[part]=[len(rows),N**4]
        if len(rows)!=N**4:complete=False;continue
        assert np.max(np.abs(np.asarray(haars)-haars[0]))<1e-10
        vals[part]=(np.mean(rows,axis=0)+haars[0])*(1 if part=='outer' else 16)
    out={'grid':M,'counts':counts,'complete':complete,'parts':{k:v.tolist() for k,v in vals.items()}}
    if complete:out['cumulative']=(vals['outer']+vals['prior']).tolist()
    print(json.dumps(out,allow_nan=False),flush=True)
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('action',choices=['prepare','outer','prior','collect']);p.add_argument('--grid',type=int,default=1);p.add_argument('--root',type=Path,required=True);p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=1);a=p.parse_args()
    assert a.grid>=1 and a.start>=0 and a.count>=1
    a.root.mkdir(parents=True,exist_ok=True)
    if a.action=='prepare':prepare(a.root)
    elif a.action=='collect':collect(a.root,a.grid)
    else:evaluate(a.root,a.grid,a.action,a.start,a.count)
