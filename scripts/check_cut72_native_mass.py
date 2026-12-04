#!/usr/bin/env python3
"""Independent rational model of Cut72 native cylinder/table laws."""
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random
from collections import defaultdict

V = ((1,1,1),(1,0,-1),(1,-2,1))
W = (2,3,1)
LAM = (0,1,3)

def hat(u):
    return tuple(sum(a*b for a,b in zip(row,u)) for row in V)

def kernel(u,v,x):
    if x is None:
        return [(LAM[j],LAM[k],6*W[j]*u[j]*v[k] if j==k else 0)
                for j,k in product(range(3),repeat=2)]
    return [(LAM[j],LAM[k],W[j]*V[j][x]*u[j]*W[k]*V[k][x]*v[k])
            for j,k in product(range(3),repeat=2)]

def insert(table,s,q,w):
    for i,(a,b,z) in enumerate(table):
        if (a,b)==(s,q):
            table[i]=(s,q,z+w)
            return
    table.append((s,q,w))

def advance(table,K):
    nxt=[]
    for s,q,z in table:
        for a,b,w in K:
            insert(nxt,s+a,q+b,z*w)
    return [(s,q,w) for s,q,w in nxt if w]

def pair_table(f,g,p):
    table=[(0,0,1)]
    for i,(u,v) in enumerate(zip(f,g)):
        table=advance(table,kernel(hat(u),hat(v),p[i] if i<len(p) else None))
    return table

def read(table,t):
    return sum(w*(3-s)**t*(3-q)**t for s,q,w in table)

def triangle(fs,p,t):
    return sum((1 if i==j else 2)*read(pair_table(f,fs[j],p),t)
               for i,f in enumerate(fs) for j in range(i,len(fs)))

def field(f,d):
    return {p:prod(f[i][x] for i,x in enumerate(p)) for p in product(range(3),repeat=d)}

def step(a):
    b={}
    for p,v in a.items():
        lap=0
        for i,x in enumerate(p):
            for y in (x-1,x+1):
                if 0<=y<3: lap+=v-a[p[:i]+(y,)+p[i+1:]]
        b[p]=3*v-lap
    return b

def direct_pair(a,b,p):
    return sum(x*b[q] for q,x in a.items() if q[:len(p)]==p)

def main():
    rng=Random(72); local=pair=mass=split=table_checks=0
    for _ in range(32):
        u,v=(tuple(Q(rng.randrange(-4,5),rng.randrange(1,5)) for _ in range(3)) for _ in range(2))
        children=[kernel(u,v,x) for x in range(3)]
        for i,(_,_,w) in enumerate(kernel(u,v,None)):
            assert sum(k[i][2] for k in children)==w; local+=1
        # Arbitrary readout; signed collisions and exact zero removal.
        tab=[(0,0,Q(2,3)),(0,0,Q(-2,3)),(1,3,Q(-5,7))]
        K=kernel(u,v,0); nxt=advance(tab,K)
        F=lambda s,q: Q(s*s-2*q+1,3+s+q)
        assert sum(z*F(s,q) for s,q,z in nxt)==sum(z*w*F(s+a,q+b) for s,q,z in tab for a,b,w in K)
        assert len({(s,q) for s,q,z in nxt})==len(nxt) and all(z for _,_,z in nxt)
        table_checks+=1
    for d in range(5):
        fs=[tuple(tuple(Q(rng.randrange(-3,4),rng.randrange(1,4)) for _ in range(3)) for _ in range(d)) for _ in range(3)]
        arrays=[field(f,d) for f in fs]
        prefixes=[p for k in range(d+1) for p in product(range(3),repeat=k)]
        tables={(i,j,p):pair_table(f,g,p) for i,f in enumerate(fs) for j,g in enumerate(fs) for p in prefixes}
        for t in range(4):
            summed={p:sum(a[p] for a in arrays) for p in arrays[0]}
            for p in prefixes:
                total=0; ordered=0
                for i in range(len(fs)):
                    for j in range(len(fs)):
                        got=read(tables[i,j,p],t)
                        assert got==6**(2*d)*direct_pair(arrays[i],arrays[j],p); pair+=1
                        ordered+=got
                        if i<=j: total+=(1 if i==j else 2)*got
                assert total==ordered==6**(2*d)*direct_pair(summed,summed,p); mass+=1
                if len(p)<d:
                    assert total==sum(sum((1 if i==j else 2)*read(tables[i,j,p+(x,)],t) for i in range(len(fs)) for j in range(i,len(fs))) for x in range(3)); split+=1
            arrays=[step(a) for a in arrays]
        print(f'd={d}: all prefixes, horizons 0..3 PASS',flush=True)
    f=((1,0,-1),)*60
    for k in (0,1,12,30,60):
        p=(0,)*k
        assert triangle([f],p,32)==6**120*2**(60-k)*(3-60)**64
    assert triangle([((1,1,1),),((-1,-1,-1),)],(),2)==0
    assert triangle([],(),2)==0
    print(f'PASS local={local} table={table_checks} bilinear={pair} mass={mass} split={split}; 5 analytic + 2 zero controls')

if __name__=='__main__': main()
