#!/usr/bin/env python3
"""Residual-directed extension with original-row certificates and retained identity.
Selected finite affine charts; no semantic admission inferred from coordinates.
"""
from itertools import product
import numpy as np
from check_mediated_carry_fibre import solve, edges, selected, split, reopen


def acquire(A,C,b,immutable):
    A,C,b=(np.asarray(v,dtype=np.int64)%3 for v in (A,C,b))
    m,n=A.shape;k=C.shape[1]
    assert C.shape[0]==m and b.shape==(m,)
    if np.any(C[list(immutable)]):raise ValueError('extension alters protected row')
    (_,K),_=solve(A.T,np.zeros(n,dtype=np.int64),m)
    Z,dual=solve(K@C%3,K@b%3,k)
    if Z is None:
        lam=dual@K%3
        assert not np.any(lam@A%3) and not np.any(lam@C%3) and lam@b%3
        return None,lam
    z0,D=Z
    X,_=solve(A,(b-C@z0)%3,n);x0,B=X
    lifts=[]
    for v in D:
        S,_=solve(A,-C@v%3,n);lifts.append(S[0])
    return (z0,D,x0,B,np.asarray(lifts,dtype=np.int64).reshape(len(D),n)),None


def reopen_extension(packet,t,u):
    z,D,x,B,L=packet
    return (x+t@L+u@B)%3,(z+t@D)%3


def main():
    rng=np.random.default_rng(369);cases=assignments=positive=negative=0
    for _ in range(600):
        m,n,k=map(int,rng.integers(1,4,3));A=rng.integers(0,3,(m,n));C=rng.integers(0,3,(m,k));b=rng.integers(0,3,m)
        protected=tuple(i for i in range(m) if rng.integers(0,3)==0);C[list(protected)]=0
        p,dual=acquire(A,C,b,protected)
        ref={v for v in product(range(3),repeat=n+k) if np.array_equal((A@v[:n]+C@v[n:])%3,b)}
        assignments+=3**(n+k);cases+=1
        if p is None:assert not ref and dual@b%3;negative+=1;continue
        z,D,x,B,L=p;got=set()
        for t in product(range(3),repeat=len(D)):
            for u in product(range(3),repeat=len(B)):
                xx,zz=reopen_extension(p,np.array(t,dtype=int),np.array(u,dtype=int));got.add(tuple(np.r_[xx,zz]))
        assert got==ref and len(got)==3**(len(D)+len(B));positive+=1
    print('PASS',cases,'protected-row extension systems;',assignments,'assignments;',positive,'compatible;',negative,'contradictions')
    # Same proposed coordinate, different obstruction direction. The first row is protected.
    A=np.array([[1],[1],[1]]);b=np.array([0,1,0]);C=np.array([[0],[1],[0]])
    p,_=acquire(A,C,b,(0,2));assert p is not None and tuple(p[0])==(1,)
    p,w=acquire(A,np.array([[0],[0],[0]]),b,(0,2));assert p is None and w@b%3
    try:acquire(A,np.array([[1],[0],[0]]),b,(0,2))
    except ValueError:pass
    else:raise AssertionError('protected source row modified')
    # Actual selected T18 overlap: one shared B coordinate differs. Allow only
    # an explicitly declared correction of the BC copy, never of AB or other rows.
    for a,c in product(range(3),repeat=2):
        # fixed original reads x=a, y=c, and declared seam x-y+z=0
        A=np.array([[1,0],[0,1],[1,-1]]);C=np.array([[0],[0],[1]]);b=np.array([a,c,0]);p,_=acquire(A,C,b,(0,1))
        assert p is not None and tuple(p[0])==((c-a)%3,)
    print('PASS protected-source, wrong-direction and nine marked seam corrections')
    # Two actual selected carry sources with shared promoted cell. All original
    # source data and next-cover participant identity must survive reopening.
    for _ in range(300):
        s=rng.integers(0,3,19);y,r=split(s);n=np.r_[y,rng.integers(0,3,16)];v,q=split(n)
        n2=reopen(v,q);s2=reopen(n2[:3],r)
        assert np.array_equal(n2,n) and np.array_equal(s2,s)
        assert np.array_equal(selected(edges(s2)),n2[:3])
        wrong=n2.copy();wrong[0]=(wrong[0]+1)%3
        assert not np.array_equal(selected(edges(s2)),wrong[:3])
    print('PASS 300 anchored two-cover readbacks and mismatched carried-cell controls')


if __name__=='__main__':main()
