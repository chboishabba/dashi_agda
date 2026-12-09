#!/usr/bin/env python3
"""P.40 exact endpoint incidence, covariant cycle telescoping and probe comparisons."""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction as F
from random import Random

checks=0
def check(b):
    global checks
    assert b
    checks+=1

# Original endpoint readout, all boundary crossings, independent of plane spacing.
for L,planes in [(3,{0}), (5,{0,3}), (6,{0}), (8,{0,5}), (9,{0,4})]:
    def step(x,i,d=1): return tuple((a+d*(j==i))%L for j,a in enumerate(x))
    def sigma(x): return any(a in planes for a in x)
    def retained(e):
        x,i=e; return sigma(x) and sigma(step(x,i))
    def crossing(e):
        x,i=e; return sigma(x)!=sigma(step(x,i))
    def adjret(x): return {step(x,i,d) for i in range(4) for d in (-1,1) if sigma(step(x,i,d))}
    supports=set(); mixed_by_probe=defaultdict(list); regular=[]
    for x in product(range(L),repeat=4):
        for i,j in combinations(range(4),2):
            vs=(x,step(x,i),step(step(x,i),j),step(x,j))
            es=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            n=sum(sigma(y) for y in vs)
            if 0<n<4:
                check(n in (2,3))
                check(sum(crossing(e) for e in es)==2)
                check(sum(retained(e) for e in es)==n-1)
                A=frozenset(e for e in es if not retained(e))
                check(len(A) in (2,3)); check(A not in supports); supports.add(A)
                for e in es:
                    y,k=e; z=step(y,k)
                    if not sigma(y) and not sigma(z):
                        mixed_by_probe[e].append(es)
                        if len(adjret(y))==len(adjret(z))==1:
                            regular.append(e)
            else:
                check(not any(crossing(e) for e in es))
    for e in regular: check(len(mixed_by_probe[e])==1)
    check(len(regular)>0 if L>=6 else True)
    # All regular face elementary tangential cycles have distinct probes and
    # bounded row congestion (<=4 per face); use actual open endpoints.
    use=defaultdict(int)
    for normal in range(4):
        for plane in planes:
            for side in (-1,1):
                for x in product(range(L),repeat=4):
                    if x[normal]!=(plane+side)%L or sigma(x): continue
                    for i,j in combinations([d for d in range(4) if d!=normal],2):
                        vs=(x,step(x,i),step(step(x,i),j),step(x,j))
                        if not all(not sigma(y) and adjret(y)=={step(y,normal,-side)} for y in vs): continue
                        edges=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
                        for e in edges:
                            check(len(mixed_by_probe[e])==1)
                            use[e]+=1
    check(all(c<=4 for c in use.values()))

# Exact rational SU2 parallel transports, telescoping and cycle duality.
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def sc(c,a): return tuple(c*x for x in a)
def ip(a,b): return sum(x*y for x,y in zip(a,b))
def n2(a): return ip(a,a)
def conj(a): return (a[0],-a[1],-a[2],-a[3])
def mul(x,y):
    a,b,c,d=x;e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def ad(u,v): return mul(mul(u,v),conj(u))
I=(F(1),F(0),F(0),F(0)); O=sc(0,I)
rng=Random(369)
def lie(): return (F(0),*(F(rng.randrange(-4,5),3) for _ in range(3)))
def unit():
    v=lie(); z=n2(v); return add(sc((1-z)/(1+z),I),sc(2/(1+z),v))
for length in (3,4,5,8):
    for _ in range(150):
        qs=[unit() for i in range(length)]; v=[lie() for i in range(length)]; j=[lie() for i in range(length)]
        D=[sub(v[i],ad(qs[i],v[(i+1)%length])) for i in range(length)]
        H=I; jj=O; dd=O; residual=O
        for q,x,d in zip(qs,j,D):
            jj=add(jj,ad(H,x)); dd=add(dd,ad(H,d)); residual=add(residual,ad(H,sub(x,d))); H=mul(H,q)
        check(dd==sub(v[0],ad(H,v[0])))
        check(residual==sub(jj,dd))
        z=(F(0),*H[1:]); z=z if n2(z) else (F(0),F(1),F(0),F(0))
        check(ad(H,z)==z)
        check(ip(z,jj)==ip(z,residual))
        check(ip(z,jj)**2<=length*n2(z)*sum(n2(sub(x,d)) for x,d in zip(j,D)))
        # Gradient of the normalized trace under left perturbation.
        check(mul(jj,H)[0]==-ip(jj,(F(0),*H[1:])))
        # Exact affine tree reconstruction for an exact coboundary.
        a=v[0]
        for q,d in zip(qs,D): a=ad(conj(q),sub(a,d))
        check(a==v[0])
# Actual finite crossing-shift transport of mixed plaquette words.
for _ in range(300):
    a,b,w,q,h1,h2=[unit() for i in range(6)]
    P=mul(mul(mul(a,w),conj(b)),conj(q))
    ap,bp,qp=mul(h1,a),mul(h2,b),mul(mul(h1,q),conj(h2))
    Pp=mul(mul(mul(ap,w),conj(bp)),conj(qp))
    check(Pp==ad(h1,P)); check(Pp[0]==P[0])
# Equal individual conjugacy classes do not determine the joint cycle tuple.
i=(F(0),F(1),F(0),F(0)); j=(F(0),F(0),F(1),F(0))
check(i[0]==j[0]); check(mul(i,i)[0]!=mul(i,j)[0])
print(f'{checks} exact assertions PASS')
