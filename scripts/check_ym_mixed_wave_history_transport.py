#!/usr/bin/env python3
"""Actual previous-shell Taylor transport, L=4, final internal grid M=1.
Independent checkpoint batches; no infinite-volume coefficient claim.
"""
import os
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import argparse,json
from itertools import product
import numpy as np
import torch as t
from check_ym_mixed_wave_taylor import Taylor,mul,const,sites,phase

def aliases():
    h=Taylor(2);p=np.zeros(4);q=const(h.external().numpy());U,V,_,_=h.lifts[-1].linear(p,1)
    w=mul(V+mul(U,h.history(tuple(p),1)[-1][1]),q).reshape(3,16,4,3);ss=sites(2);out=[]
    for n in ss:
        k0=np.pi*n;E=phase(ss,-k0,-.5)/16;v=mul(E,w,lambda a,b:np.einsum('x,xij->ij',a,b));out.append((k0,v))
    # Independent reassembly, including all tiny float coefficients.
    reconstructed=sum(mul(phase(ss,k0,.5),v,lambda a,b:a[:,None,None]*b[None,:,:]) for k0,v in out)
    assert np.max(abs(w-reconstructed))<1e-10
    return out

def run(start,count):
    aa=aliases();h=Taylor(1);nodes=sites(2);out=[]
    # All 16 alias amplitudes included in the reconstruction. Drop only
    # numerically zero amplitude jets from this float diagnostic, not an interval proof.
    active=[(k,v) for k,v in aa if np.max(abs(v))>1e-11]
    print('active aliases',[(k.tolist(),np.max(abs(v),axis=(1,2)).tolist()) for k,v in active],flush=True)
    for i in range(start,min(start+count,16)):
        k=np.pi*nodes[i];row=np.zeros(3)
        for p,q in active:
            td,ds=h.integrand(k,t.as_tensor(q),p,.5);row+=td+ds.sum(0)
        # There are 16 inner momenta per final supercell; sum, not mean.
        record={'node':i,'det':row.tolist()};out.append(record);print(json.dumps(record),flush=True)
    haar=16*sum(h.haar(t.as_tensor(q),p,.5) for p,q in active)
    print('RECEIPT',json.dumps({'start':start,'nodes':out,'haar':haar.tolist()}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--start',type=int,default=0);p.add_argument('--count',type=int,default=4);a=p.parse_args();run(a.start,a.count)
