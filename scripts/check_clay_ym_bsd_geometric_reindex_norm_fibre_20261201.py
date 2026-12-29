#!/usr/bin/env python3
"""Independent finite controls for native dyadic reorder and signed CM fibres.
Not Agda/Lean acceptance, not physical Wilson rate or universal BSD.
Classical finite permutations and Gaussian norm arithmetic; DASHI source audit.
"""
from itertools import permutations, product
from math import gcd, isqrt
from functools import lru_cache

def require(ok):
    if not ok:
        raise AssertionError("geometric control failed")

nperm=0
for n in range(8):
    source=list(range(n))
    for target in permutations(source):
        labels=source[:]
        values=[3*i-7 for i in source]
        swaps=[]
        for pos,want in enumerate(target):
            j=labels.index(want,pos)
            while j>pos:
                labels[j-1],labels[j]=labels[j],labels[j-1]
                values[j-1],values[j]=values[j],values[j-1]
                swaps.append(j-1)
                j-=1
        require(tuple(labels)==target and values==[3*i-7 for i in target])
        for j in reversed(swaps):
            labels[j],labels[j+1]=labels[j+1],labels[j]
        require(labels==source)
        nperm+=1

ng=0
for m in range(1,5):
    original=[(s,a) for s in product(range(2*m),repeat=4) for a in range(4)]
    selected=[]
    spectators=[]
    for c in product(range(m),repeat=4):
        for a in range(4):
            for slot in range(16):
                off=[(slot>>i)&1 for i in range(4)]
                off[0],off[a]=off[a],off[0]
                f=tuple(2*c[i]+off[i] for i in range(4))
                (selected if slot<2 else spectators).append((f,a))
            first,second=selected[-2:]
            x=list(first[0])
            x[a]=(x[a]+1)%(2*m)
            require(second==(tuple(x),a))
            x[a]=(x[a]+1)%(2*m)
            cc=list(c)
            cc[a]=(cc[a]+1)%m
            require(tuple(x)==tuple(2*z for z in cc))
    target=selected+spectators
    require(len(target)==len(set(target))==len(original) and set(target)==set(original))
    lookup={v:i for i,v in enumerate(original)}
    perm=[lookup[v] for v in target]
    inverse=[None]*len(perm)
    for j,i in enumerate(perm):
        inverse[i]=j
    require(all(perm[inverse[i]]==i for i in range(len(perm))))
    ng+=len(target)

@lru_cache(None)
def fibre(n):
    out=set()
    for x in range(-isqrt(n),isqrt(n)+1):
        t=n-x*x
        y=isqrt(t)
        if y*y!=t:
            continue
        for v in {y,-y}:
            if v%2==0 and (x+v)%4==1:
                out.add((x,v))
    return out

def mul(a,b,z):
    x,y=z
    return a*x-b*y,a*y+b*x

def sm(n):
    return tuple(sum(z[i] for z in fibre(n)) for i in (0,1))

primes=(5,13,17,29,37,41,53,61,73,89,97)
pts=[(x,y) for x,y in product(range(-32,33),repeat=2) if y%2==0 and (x+y)%4==1]
ndes=0
both=0
checks=0
for p in primes:
    a,b=next((x,y) for x,y in fibre(p) if y>0)
    for x,y in pts:
        N=x*x+y*y
        if N%p:
            continue
        quot=[]
        for B in (b,-b):
            U=x*a+y*B
            V=y*a-x*B
            if V%p:
                continue
            require(U%p==0)
            u,v=U//p,V//p
            require(v%2==0 and (u+v)%4==1)
            require(mul(a,B,(u,v))==(x,y) and (u*u+v*v)*p==N)
            quot.append((u,v))
        require(bool(quot))
        require((len(quot)==2)==(x%p==0 and y%p==0))
        both+=len(quot)==2
        ndes+=1
    for n in range(1,101):
        A={mul(a,b,z) for z in fibre(p*n)}
        B={mul(a,-b,z) for z in fibre(p*n)}
        require(A|B==fibre(p*p*n) and A&B=={mul(p,0,z) for z in fibre(n)})
        require(sm(p*p*n)==tuple(2*a*u-p*v for u,v in zip(sm(p*n),sm(n))))
        checks+=1

cop=0
for m,n in product(range(1,51),repeat=2):
    if gcd(m,n)!=1:
        continue
    pairs=[mul(a,b,z) for a,b in fibre(m) for z in fibre(n)]
    require(set(pairs)==fibre(m*n) and len(pairs)==len(set(pairs)))
    cop+=1
require((nperm,ng,ndes,both,checks,cop)==(5914,22656,494,26,1100,1547))
print(f"PASS permutations={nperm} labels={ng} split_descent={ndes} overlap={both} euler={checks} coprime={cop}")
