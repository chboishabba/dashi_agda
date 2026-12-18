#!/usr/bin/env python3
"""Directional weighted Wiener winding bound for the actual signed loop.
Exact rational bounds. No sampled inverse or sampled norm is a certificate.
"""
import argparse,json,hashlib
from fractions import Fraction as Q
from pathlib import Path
from math import lcm
import numpy as np
from check_ym_localized_inverse import matrix, maxabs,schur,Z
from check_ym_corrected_loop_budget import assemble,cap

def run(checkpoint,proposal,output):
    raw=Path(checkpoint).read_bytes();data=json.loads(raw);f=np.load(proposal);d=int(f['denominator']);P={tuple(map(int,k)):m for k,m in zip(f['keys'],f['numerators'])};hden=lcm(*(Q(v).denominator for k,m in data['H'] for row in m for v in row));H={tuple(k[1:]):matrix(m,hden) for k,m in data['H']};n=45;dd=d*hden
    assert all(np.array_equal(v,P[tuple(-x for x in k)].T) for k,v in P.items())
    dot=n*max(map(maxabs,H.values()))*max(map(maxabs,P.values()));assert dot<2**53 and len(H)*dot+dd<2**62 and n*(len(H)*dot+dd)<2**63
    R={};Pf={k:v.astype(float) for k,v in P.items()}
    for k,m in H.items():
        mf=m.astype(float)
        for l,w in Pf.items():
            a=tuple(x+y for x,y in zip(k,l));v=(mf@w).astype(np.int64)
            if a in R:R[a]-=v
            else:R[a]=-v
    R[Z]+=dd*np.eye(n,dtype=np.int64)
    pc={k:Q(schur(v),d) for k,v in P.items()};rc={k:Q(schur(v),dd) for k,v in R.items()};assert sum(rc.values())<1
    B=assemble(data,'bubble');T=assemble(data,'transverse');L=assemble(data,'longitudinal');bc=[{k[1:]:cap(v) for k,v in B.items() if k[0]==j} for j in range(3)];cc={}
    for k in T.keys()|L.keys():
        if k[0]!=2:continue
        zero=[[Q(0)]*45 for _ in range(45)];cc[k[1:]]=cap([[2*x+y for x,y in zip(a,b)] for a,b in zip(T.get(k,zero),L.get(k,zero))])
    def wc(a,axis,w,j=0):return sum(v*w**abs(k[axis])*Q(abs(k[0])**j,2 if j==2 else 1) for k,v in a.items())
    def candidate(axis,w):
        p=[wc(pc,axis,w,j) for j in range(3)];r=[wc(rc,axis,w,j) for j in range(3)]
        if r[0]>=1:return None
        u=1/(1-r[0]);g=[p[0]*u,p[1]*u+p[0]*r[1]*u*u,p[2]*u+p[1]*r[1]*u*u+p[0]*(r[2]*u*u+r[1]**2*u**3)]
        b=[wc(x,axis,w) for x in bc];c=wc(cc,axis,w)
        # left inverse has no p shift, right inverse is shifted. Physical adjoints preserve weighted caps.
        bsum=sum(b[i]*b[j]*g[2-i-j] for i in range(3) for j in range(3-i))
        norm=Q(n,2)*g[0]*(c+bsum)
        return norm,r[0]
    rows=[]
    for axis in range(4):
        opts=[]
        for w in [Q(5,4),Q(3,2),Q(7,4),Q(2),Q(9,4),Q(5,2),Q(3)]:
            a=candidate(axis,w)
            if a:opts.append((w,*a))
        assert opts
        rows.append(opts)
    result=[]
    for M in [12,16,24,32,40,48,56,64,80,96]:
        chosen=[min(opts,key=lambda x:x[1]/x[0]**M) for opts in rows];err=sum(a/w**M for w,a,r in chosen)
        print(M,float(err),[str(w) for w,a,r in chosen],flush=True)
        result.append({'M':M,'bound':str(err),'bound_float':float(err),'weights':[str(w) for w,a,r in chosen],'weighted_residual_caps':[str(r) for w,a,r in chosen]})
    Path(output).write_text(json.dumps({'checkpoint_sha256':hashlib.sha256(raw).hexdigest(),'proposal_sha256':hashlib.sha256(Path(proposal).read_bytes()).hexdigest(),'bounds':result,'scope':'Exact absolute winding error for the actual first-shell total on exact M^4 quadrature. Floating grid rounding is separate.'},indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('checkpoint');p.add_argument('proposal');p.add_argument('output');a=p.parse_args();run(a.checkpoint,a.proposal,a.output)
