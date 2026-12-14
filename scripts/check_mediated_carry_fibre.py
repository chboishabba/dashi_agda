#!/usr/bin/env python3
"""Original T18 overlap chart + #1598 selected face-sum law (F3).
Finite reference; independent face and external admissibility not inferred.
"""
from itertools import product
import numpy as np


def solve(A,b,n):
    A=np.asarray(A,dtype=np.int64).reshape(-1,n)%3
    b=np.asarray(b,dtype=np.int64)%3
    M=np.column_stack((A,b,np.eye(len(b),dtype=np.int64)))
    piv=[];k=0
    for j in range(n):
        hits=np.flatnonzero(M[k:,j])
        if not len(hits):continue
        i=k+int(hits[0]);M[[i,k]]=M[[k,i]];M[k]=M[k]*M[k,j]%3
        a=M[:,j].copy();a[k]=0;M=(M-a[:,None]*M[k])%3
        piv.append(j);k+=1
    for row in M[k:]:
        if row[n]:
            w=row[n+1:];assert not np.any(w@A%3) and w@b%3!=0
            return None,w
    x=np.zeros(n,dtype=np.int64);x[piv]=M[:k,n]
    free=[j for j in range(n) if j not in piv]
    B=np.zeros((len(free),n),dtype=np.int64)
    for i,j in enumerate(free):B[i,j]=1;B[i,piv]=-M[:k,j]%3
    assert np.array_equal(A@x%3,b) and not np.any(A@B.T%3)
    return (x,B),None


def edges(s):
    a,b,c,u,v,w=s[:18].reshape(6,3)
    return np.r_[a,b,u,b,c,v,c,a,w,s[18]]


def overlap_matrix():
    E=np.eye(28,dtype=np.int64)
    return np.vstack((E[3:6]-E[9:12],E[12:15]-E[18:21],E[21:24]-E[:3]))%3


def selected(raw):
    a,b,c=raw[:3],raw[3:6],raw[12:15]
    return np.r_[(a+b+c)[:2]%3,raw[27]]


def split(s):
    return selected(edges(s)),np.r_[s[:6],s[8:18]]


def reopen(y,r):
    a,b=r[:3],r[3:6];c=np.r_[(y[:2]-a[:2]-b[:2])%3,r[6]]
    return np.r_[a,b,c,r[7:],y[2]]


def matrix(f,n):return np.stack([f(x) for x in np.eye(n,dtype=np.int64)],axis=1)%3


def main():
    rng=np.random.default_rng(369);E=overlap_matrix();P=matrix(selected,28)
    (base,B),bad=solve(E,np.zeros(9,dtype=np.int64),28);assert bad is None and len(B)==19
    for y in product(range(3),repeat=3):
        (z,F),bad=solve(np.vstack((E,P)),np.r_[np.zeros(9,dtype=np.int64),y],28)
        assert bad is None and len(F)==16
        for r in [np.zeros(16,dtype=np.int64),*np.eye(16,dtype=np.int64),*rng.integers(0,3,(16,16))]:
            s=reopen(np.array(y),r);raw=edges(s);v,w=split(s)
            assert np.array_equal(v,y) and np.array_equal(w,r)
            assert not np.any(E@raw%3) and np.array_equal(P@raw%3,y)
    print('PASS 27 output fibres, rank 19 -> 3, 891 residual reconstructions')
    # Fixed source-local reads and target demands on the ORIGINAL rows.
    # Duplicate contradictory rows with no reliance on a synthetic flag.
    I=np.eye(28,dtype=np.int64);trials=0;pos=neg=0
    for j in range(100):
        raw=edges(rng.integers(0,3,19));ids=rng.choice(28,8,replace=False)
        A=np.vstack((E,P,I[ids]));b=A@raw%3
        (z,F),bad=solve(A,b,28);assert bad is None;pos+=1
        A=np.vstack((A,I[ids[0]]));b=np.r_[b,(b[12]+1)%3]
        no,w=solve(A,b,28);assert no is None and not np.any(w@A%3) and w@b%3;neg+=1
    # A genuine overlap contradiction involving different original reads.
    A=np.vstack((E,I[3],I[9]));b=np.r_[np.zeros(9,dtype=np.int64),0,1]
    no,w=solve(A,b,28);assert no is None and w[0]!=0 and w[-1]!=0 and w[-2]!=0
    print('PASS',pos,'positive demands,',neg+1,'original-row contradiction witnesses')
    # Compose two selected carries: first output used as participant A
    # of the second. All source fibres remain, no implicit independent face.
    # 19 first coords, second independent B,C,three syntheses,face = 16.
    def two(s):
        y=selected(edges(s[:19]));t=np.r_[y,s[19:]]
        return np.r_[y,selected(edges(t))]
    M=matrix(two,35)
    for y in product(range(3),repeat=3):
        (z,F),bad=solve(M[3:],np.array(y),35);assert bad is None and len(F)==32
        for c in rng.integers(0,3,(8,32)):
            x=(z+c@F)%3;assert np.array_equal(two(x)[3:],y)
            v,r=split(x[:19]);w,s=split(np.r_[v,x[19:]])
            assert np.array_equal(reopen(v,r),x[:19])
            assert np.array_equal(reopen(w,s),np.r_[v,x[19:]])
    # Cyclic rotation of all three participants and synthesis cells.
    for s in rng.integers(0,3,(300,19)):
        cells=s[:18].reshape(6,3);rot=np.r_[cells[[1,2,0,4,5,3]].ravel(),s[18]]
        assert np.array_equal(split(s)[0],split(rot)[0])
    print('PASS two-depth rank 35 -> 3, 216 lifted witnesses; 300 cyclic coordinate transports')

    # Actual target contradiction: all source x reads zero, target x one.
    A=np.vstack((E,P[0],I[0],I[3],I[12]));b=np.r_[np.zeros(9,dtype=np.int64),1,0,0,0]
    no,w=solve(A,b,28);assert no is None and all(w[9:])
    print('PASS target/source incompatibility certificate')
    # Arbitrary selected chain: subsequent source participant A is the
    # previous output, with 16 newly supplied coordinates per step.
    for d in (1,2,3,9,24,100):
        for _ in range(20):
            initial=rng.integers(0,3,3);fresh=rng.integers(0,3,(d,16))
            y=initial;receipts=[]
            for f in fresh:
                y,r=split(np.r_[y,f]);receipts.append(r)
            recovered=[]
            for r in reversed(receipts):
                s=reopen(y,r);y=s[:3];recovered.append(s[3:])
            assert np.array_equal(y,initial) and np.array_equal(recovered[::-1],fresh)
    print('PASS 120 arbitrary-depth chain round trips through depth 100')


if __name__=='__main__':main()
