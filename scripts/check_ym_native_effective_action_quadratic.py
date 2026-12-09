#!/usr/bin/env python3
"""Exact native dyadic quadratic interpolation and integrated jet controls."""
from itertools import product
from random import Random
from fractions import Fraction as Q
from collections import defaultdict

def run(M, seed):
    rng=Random(seed); L=2*M; axes=range(4); pairs=[(i,j) for i in axes for j in axes if i<j]
    cs=list(product(range(M),repeat=4)); fs=list(product(range(L),repeat=4))
    def step(x,i,n,s=1): return tuple((a+s*(k==i))%n for k,a in enumerate(x))
    A={(x,i):rng.randrange(-5,6) for x in cs for i in axes}
    def curl(a,x,i,j,n): return a[x,i]+a[step(x,i,n),j]-a[step(x,j,n),i]-a[x,j]
    F={(x,i,j):curl(A,x,i,j,M) for x in cs for i,j in pairs}
    def interp(data,x,active):
        root=tuple(a//2 for a in x); odd=[k for k in axes if k not in active and x[k]%2]
        total=0
        for bits in product((0,1),repeat=len(odd)):
            y=list(root)
            for k,b in zip(odd,bits):y[k]=(y[k]+b)%M
            total+=data[(tuple(y),*active)]
        return Q(total,2**(len(odd)+len(active)))
    a={(x,i):interp(A,x,(i,)) for x in fs for i in axes}
    f={(x,i,j):curl(a,x,i,j,L) for x in fs for i,j in pairs}
    checks=0
    for x in fs:
        for i,j in pairs:
            assert f[x,i,j]==interp(F,x,(i,j));checks+=1
    for x in cs:
        r=tuple(2*v for v in x)
        for i in axes:
            assert a[r,i]+a[step(r,i,L),i]==A[x,i];checks+=1
    E=sum(v*v for v in F.values()); Ef=sum(v*v for v in f.values())
    D=sum((F[step(x,k,M),i,j]-F[x,i,j])**2 for x in cs for i,j in pairs for k in axes)
    Dtrans=sum((F[step(x,k,M),i,j]-F[x,i,j])**2 for x in cs for i,j in pairs for k in axes if k not in (i,j))
    Dact=D-Dtrans
    assert 0<=E-Ef<=Q(1,8)*Dtrans;checks+=1
    def oriented(x,i,j): return f[x,i,j] if i<j else -f[x,j,i]
    adj={(x,i):sum(oriented(x,i,j)-oriented(step(x,j,L,-1),i,j) for j in axes if i!=j) for x in fs for i in axes}
    assert sum(v*v for v in adj.values())<=Q(3,2)*Dact;checks+=1
    for i in axes:
        assert sum(a[x,i] for x in fs)==8*sum(A[x,i] for x in cs);checks+=1
    h={key:Q(rng.randrange(-2,3)) for key in a}
    for x in fs:
        for i in axes:
            if x[i]%2==0 and all(x[j]%2==0 for j in axes if j>i):h[x,i]=Q(0)
            if x[i]%2 and all(x[j]%2==0 for j in axes if j!=i):h[x,i]=Q(0)
    dh={(x,i,j):curl(h,x,i,j,L) for x in fs for i,j in pairs}
    assert sum(v*v for v in h.values())<=48*sum(v*v for v in dh.values());checks+=1
    assert sum(f[k]*dh[k] for k in f)==sum(adj[k]*h[k] for k in h);checks+=1
    assert sum((f[k]+dh[k])**2 for k in f)>=Ef-48*sum(v*v for v in adj.values());checks+=1
    return checks

if __name__=='__main__':
    total=0
    for M in (2,3,4):
        n=sum(run(M,i) for i in range(3));total+=n;print(f'M={M}: {n} exact assertions PASS')
    print(f'PASS {total} exact assertions')
