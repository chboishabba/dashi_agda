#!/usr/bin/env python3
"""Exact additive tangent of the actual open-time hierarchical averaged chart.
Checks edge partitions, every translated path, inverse and flat kernel.
No continuous nonabelian integral or mass-gap claim.
"""
from fractions import Fraction as F
from itertools import product
from random import Random

D=4
local=list(product((0,1),repeat=D))
zero=(0,)*D
rng=Random(369)
checks=0

def check(x):
    global checks
    assert x
    checks+=1

def vertices(n,l): return product(range(n),range(n),range(n),range(l))
def step(x,i,n,l):
    y=list(x); y[i]+=1
    if i<3:y[i]%=n
    elif y[i]>=l:return None
    return tuple(y)
def edges(n,l):
    return [(x,i) for x in vertices(n,l) for i in range(D) if step(x,i,n,l) is not None]
def root(x):return tuple(t//2 for t in x)
def orig(b,y):return tuple(2*a+t for a,t in zip(b,y))

def split(U,n,l):
    m,k=n//2,l//2
    roots=list(vertices(m,k))
    coarse=edges(m,k)
    tree=set(); selected={}; T={}
    for b in roots:
        T[orig(b,zero)]=F(0)
        for y in local[1:]:
            i=max(j for j in range(D) if y[j]); p=list(y);p[i]=0
            a=orig(b,p);x=orig(b,y)
            tree.add((a,i)); T[x]=T[a]+U[a,i]
    for b,i in coarse:
        y=tuple(int(j==i) for j in range(D)); selected[orig(b,y),i]=(b,i)
    W={(b,i):T[e[0]]+U[e]-T[step(e[0],e[1],n,l)] for e,(b,i) in selected.items()}
    V={}; kind={}
    for x,i in U:
        y=step(x,i,n,l); e=(x,i); b=root(x)
        u=T[x]+U[e]-T[y]
        if e in tree:
            check(u==0);continue
        if e in selected:
            check(u==W[b,i]);continue
        crossing=b!=root(y)
        kind[e]=(b,i) if crossing else None
        V[e]=u-(W[b,i] if crossing else 0)
    check(len(U)==3*n**3*l+n**3*(l-1))
    check(len(coarse)==3*m**3*k+m**3*(k-1))
    check(len(tree)==15*len(roots))
    check(len(V)==len(U)-len(tree)-len(coarse))
    check(tree|set(selected)|set(V)==set(U))
    check(len(tree)+len(selected)+len(V)==len(U))
    Q={}
    for b,i in coarse:
        total=F(0)
        for y in local:
            a=orig(b,y); z=step(a,i,n,l); w=step(z,i,n,l)
            check(root(w)==step(b,i,m,k))
            check((root(a)!=root(z))+(root(z)!=root(w))==1)
            total+=V.get((a,i),0)+V.get((z,i),0)
        Q[b,i]=W[b,i]+total/16
    return Q,(n,l,T,tree,selected,V,kind)

def join(Q,record):
    n,l,T,tree,selected,V,kind=record
    W={}
    for b,i in Q:
        total=F(0)
        for y in local:
            a=orig(b,y);z=step(a,i,n,l)
            total+=V.get((a,i),0)+V.get((z,i),0)
        W[b,i]=Q[b,i]-total/16
    U={}
    for x,i in edges(n,l):
        e=(x,i);y=step(x,i,n,l)
        if e in tree:u=0
        elif e in selected:u=W[selected[e]]
        else:u=V[e]+(W[kind[e]] if kind[e] is not None else 0)
        U[e]=u+T[y]-T[x]
    return U

def boundary_forward(B,T):
    # Keep every external temporal crossing independently; gauges are
    # identity on the actual external endpoint, act only at the core vertex.
    return [(side,root(x),value+(T[x] if side else -T[x])) for side,x,value in B]

for n,l,depth in ((4,2,1),(4,4,1),(8,4,2),(8,8,2)):
    U={e:F(rng.randrange(-7,8),3) for e in edges(n,l)}
    phi={x:F(rng.randrange(-4,5),5) for x in vertices(n,l)}
    toron=(F(1,7),F(-3,7),F(2,7),F(4,7))
    U2={(x,i):u+phi[step(x,i,n,l)]-phi[x]+toron[i] for (x,i),u in U.items()}
    # Preserve the distinct original physical crossing labels, even when
    # several have the same coarse root after a tree change.
    B=[(side,(x,y,z,l-1 if side else 0),F(rng.randrange(-5,6),3))
       for side,x,y,z in product((0,1),range(n),range(n),range(n))]
    B0=B[:]; records=[]; br=[]; q=U;q2=U2; nn,ll=n,l
    for j in range(depth):
        q,rec=split(q,nn,ll);q2,rec2=split(q2,nn,ll)
        check(rec[5]==rec2[5])  # exact relative kernel: gradients and flat torons
        records.append(rec);br.append((B,rec[2]));B=boundary_forward(B,rec[2])
        check(len(B)==2*n**3)
        nn//=2;ll//=2
    for rec in records[::-1]:q=join(q,rec)
    check(q==U)
    # Reverse each boundary change with its actual saved core endpoint.
    for old,T in br[::-1]:
        recovered=[(side,x,value-(T[x] if side else -T[x]))
                   for (side,x,_),(_,b,value) in zip(old,B) if b==root(x)]
        check(recovered==old);B=recovered
    check(B==B0)
    print('spatial/time/depth',n,l,depth,'internal fine',len(U),'boundary',len(B0))
print(f'{checks} exact assertions PASS')
