#!/usr/bin/env python3
"""Directed local joint Bloch certificate at actual L=4 sign nodes.
Float Cholesky proposes a rational preconditioner; integer residuals certify it.
No floating-point vertex/loop interval or global covering claim.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.sparse import coo_matrix
from scipy.linalg import cholesky, solve_triangular
from check_ym_lifted_directed_strip import rows, coeff
from check_ym_joint_whitened_strip import compose, ceil_sqrt
from check_ym_mixed_wave_generated import Lift

LIMIT=2**63-1

def imax(a):
    return max(abs(int(a.min())),abs(int(a.max()))) if a.size else 0

def matmul(a,b):
    assert a.shape[1]==b.shape[0]
    assert a.shape[1]*imax(a)*imax(b)<=LIMIT, 'integer product overflow budget'
    return a@b

def norm(a,den):
    assert max(a.shape)*imax(a)<=LIMIT
    r=int(np.abs(a).sum(axis=1).max());c=int(np.abs(a).sum(axis=0).max())
    return ceil_sqrt(Q(r*c,den*den))

def stencil():
    _,_,A,B=rows(Lift(2));U,V,_,_=rows(Lift(1));D=compose(B,U)
    n=720+45;nf=len(A);terms=defaultdict(list);den=1
    for offset,X in ((0,A),(720,D)):
        for (i,j,d),v in coeff(X).items():
            terms[d].append((i,j+offset,v));den=lcm(den,v.denominator)
    assert nf==1536
    mats={}
    for d,items in terms.items():
        a,b,v=zip(*items);m=coo_matrix((np.array([int(x*den) for x in v],np.int64),(a,b)),shape=(nf,n)).tocsr()
        mats[d]=m
    return mats,den

def certify(mats,den,flags,bits=14):
    signs={d:(-1)**sum(a*b for a,b in zip(flags,d)) for d in mats}
    assert sum(imax(a.data) for a in mats.values())<=LIMIT
    w=sum((signs[d]*a for d,a in mats.items())).toarray()
    H=matmul(w.T,w).astype(float)/den**2
    # Candidate only; correctness below uses integer arithmetic, not this factorization.
    C=cholesky(H,lower=False);scale=2**bits
    L=np.rint(solve_triangular(C,np.eye(C.shape[0]))*scale).astype(np.int64)
    assert np.max(abs(L[720:,:720]))==0
    base=matmul(w,L);cd=den*scale
    assert cd*cd+base.shape[0]*imax(base)**2<=LIMIT
    E=matmul(base.T,base)-np.eye(base.shape[1],dtype=np.int64)*cd**2
    assert E.shape[1]*imax(E)<=LIMIT
    eps0=Q(int(np.abs(E).sum(axis=1).max()),cd**2)
    assert eps0<Q(1,10)
    # Exact first derivative matrices with signs accumulated BEFORE absolute norms.
    first=[np.zeros_like(base) for _ in range(4)];tail=[];absolute=[]
    for d,a in mats.items():
        assert a.shape[1]*imax(a.data)*imax(L)<=LIMIT
        v=signs[d]*(a@L);size=sum(map(abs,d))
        if size:
            for j in range(4):
                assert imax(first[j])+abs(d[j])*imax(v)<=LIMIT
                first[j]+=d[j]*v
            tail.append((size,norm(v,cd)))
            absolute.append(size*norm(v,cd))
    slope=sum(norm(a,cd) for a in first);raw_slope=sum(absolute)
    b0=ceil_sqrt(1+eps0)
    # e^z-1-z <= |z|²/[2(1-|z|)] for |z|<1. Applies to both sharp sides.
    def perturb(s):
        assert all(s*n<1 for n,_ in tail)
        return s*slope+sum(v*(s*n)**2/(2*(1-s*n)) for n,v in tail)
    def defect(s):
        e=perturb(s);return eps0+2*b0*e+e*e
    lo,hi=0,10000000
    while hi-lo>1:
        m=(lo+hi)//2
        if defect(Q(m,10**9))<=Q(1,2):lo=m
        else:hi=m
    s=Q(lo,10**9);assert s>0 and defect(s)<=Q(1,2)
    # Bottom right of raw H^-1 is L22 [whitened inverse]22 L22^sharp.
    l2=norm(L[720:,720:],scale);g2=l2*l2/(1-defect(s))
    out={'flags':list(flags),'denominator':den,'preconditioner_bits':bits,'base_defect':float(eps0),'base_defect_exact':str(eps0),'signed_slope':float(slope),'unsigned_slope':float(raw_slope),'local_radius':str(s),'local_radius_float':float(s),'local_defect_upper':float(defect(s)),'outer_inverse_upper':float(g2),'outer_inverse_exact':str(g2)}
    print(out,flush=True);return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--flags',nargs=4,type=int,default=[0]*4);p.add_argument('--bits',type=int,default=14);a=p.parse_args();assert all(x in (0,1) for x in a.flags) and 8<=a.bits<=16
    certify(*stencil(),a.flags,a.bits)
