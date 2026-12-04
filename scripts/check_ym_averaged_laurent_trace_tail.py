#!/usr/bin/env python3
"""Actual averaged flat first shell: exact Laurent trace moments and inverse tail.
The constant coefficient integrates the finite Laurent polynomial on T^4.
No full-loop, generated-depth, or interacting sign claim.
"""
from fractions import Fraction as Q
from collections import defaultdict
from math import lcm
import numpy as np
from check_ym_lifted_directed_strip import rows, gram, Z, add
from check_ym_mixed_wave_generated import Lift

N=45
LIMIT=2**63-1

def mx(a):return max(abs(int(a.min())),abs(int(a.max())))

def multiply(A,B):
    C={}
    for d,a in A.items():
        for e,b in B.items():
            m=N*mx(a)*mx(b)
            f=add(d,e)
            assert m+(mx(C[f]) if f in C else 0)<=LIMIT
            t=a@b
            if f in C:C[f]+=t
            else:C[f]=t
    return {d:a for d,a in C.items() if np.any(a)}

def ct_trace(A):
    return sum(int(a) for a in np.diag(A[Z])) if Z in A else 0

def ct_norm_squared(A):
    # Python unbounded integers for the scalar accumulation.
    return sum(int(x)**2 for a in A.values() for x in a.ravel())

def run():
    _,_,A,_=rows(Lift(1));H=gram(A,A)
    den=lcm(*(v.denominator for v in H.values()))
    hs=defaultdict(lambda:np.zeros((N,N),dtype=np.int64))
    for (i,j,d),v in H.items():hs[d][i,j]=int(v*den)
    assert all(np.array_equal(a.T,hs[tuple(-x for x in d)]) for d,a in hs.items())
    # Original uniform averaged coercivity and upper bound: 1/48 <= H <= 75/2.
    # R=I-H/40 is positive, ||R|| <= 1919/1920.
    b=40;denR=b*den
    R={d:-a.copy() for d,a in hs.items()};R[Z]+=denR*np.eye(N,dtype=np.int64)
    R2=multiply(R,R);R3=multiply(R2,R)
    moments=[Q(N),Q(ct_trace(R),denR),Q(ct_norm_squared(R),denR**2),Q(ct_trace(R3),denR**3),Q(ct_norm_squared(R2),denR**4)]
    assert Q(ct_trace(R2),denR**2)==moments[2]
    rho=1-Q(1,48*b)
    for i in range(1,5):assert 0<=moments[i]<=rho*moments[i-1]
    for n in (1,3):
        approx=sum(moments[:n+1])/b
        tail=48*moments[n+1]
        uniform=48*N*rho**(n+1)
        assert tail<=uniform
        print('order',n,'CT inverse polynomial trace',str(approx),float(approx),'trace tail cap',str(tail),float(tail),'uniform cap',float(uniform),'ratio',float(tail/uniform),flush=True)
    print('actual H Laurent terms',len(H),'shift count',len(hs),'denominator',den,'moment list',[str(x) for x in moments],flush=True)
    print('PASS exact averaged Laurent trace moments; tail bound only',flush=True)
if __name__=='__main__':run()
