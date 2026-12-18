#!/usr/bin/env python3
"""Exact finite controls for P.25; no continuous Wilson or Clay claim."""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1

# Unnormalized likelihoods are squares, so midpoint partition is rational.
weights = [(1,2,3,4),(4,3,2,1),(1,1,1,1),(1,1,8,1),(2,5,1,3)]
for u,v in product(weights, repeat=2):
    Z0,Z1,Zm=sum(x*x for x in u),sum(x*x for x in v),sum(x*y for x,y in zip(u,v))
    p=[F(x*x,Z0) for x in u]; q=[F(x*x,Z1) for x in v]
    H2=F(Zm*Zm,Z0*Z1)
    h=[F(y,x) for x,y in zip(u,v)]; l,k=min(h),max(h)
    check(0 < H2 <= 1)
    check(H2 == sum(w*x for w,x in zip(p,h))**2/sum(w*x*x for w,x in zip(p,h)))
    check(H2 >= 4*l*k/(l+k)**2)
    for x in h: check(x*x <= (l+k)*x-l*k)
    for t in (F(1,4),F(1,2),F(3,4)):
        m=[t*x+(1-t)*y for x,y in zip(p,q)]
        R=sum(x*y/z for x,y,z in zip(p,q,m))
        check(R>=H2)
    # Independent observations multiply affinities, e.g. past/future.
    check(F(sum(u[i]*v[i]*u[j]*v[j] for i,j in product(range(4),repeat=2))**2,Z0**2*Z1**2)==H2**2)
    # Conditional likelihood ratio factors telescope on either elimination order.
    st=list(product((0,1),repeat=2))
    for order in permutations(range(2)):
        for i,s in enumerate(st):
            ratio=F(1); known=[]
            for a in order:
                cell=[j for j,t in enumerate(st) if all(t[b]==s[b] for b in known)]
                known.append(a)
                nextcell=[j for j in cell if st[j][a]==s[a]]
                ratio*=sum(p[j] for j in nextcell)*sum(q[j] for j in cell)/(sum(q[j] for j in nextcell)*sum(p[j] for j in cell))
            check(ratio==p[i]/q[i])
    # Marginal affinity cannot decrease: squared CS on each fibre.
    for a in range(2):
        for z in (0,1):
            cell=[i for i,s in enumerate(st) if s[a]==z]
            check(F(sum(u[i]*v[i] for i in cell)**2,Z0*Z1)<=sum(p[i] for i in cell)*sum(q[i] for i in cell))

# Explicit refinement of arbitrary periodic interval lengths. Every previous
# open cell lies inside a next-coarser closed cell, and its boundary cannot
# touch two next-coarser open components.
def levels(L,d):
    P=set(range(0,L,d)); result=[P]
    while len(P)<L:
        points=sorted(P); Q=set(P)
        for i,x in enumerate(points):
            y=points[i+1] if i+1<len(points) else points[0]+L
            if y-x>1: Q.add((x+(y-x)//2)%L)
        assert Q>P
        result.append(Q); P=Q
    return result

def intervals(L,P):
    points=sorted(P)
    return [tuple((x+j)%L for j in range((points[i+1] if i+1<len(points) else points[0]+L)-x+1)) for i,x in enumerate(points)]

for L in range(4,49):
    for d in range(2,L+1):
        lev=levels(L,d)
        widths=[]
        for coarse,fine in zip(lev,lev[1:]):
            big=intervals(L,coarse); small=intervals(L,fine)
            widths.append(max(len(b)-1 for b in big))
            check(coarse<=fine)
            for a in small:
                check(any(set(a)<=set(b) for b in big))
                check(len({i for i,b in enumerate(big) if set(a)&set(b[1:-1])})<=1)
        check(sum(widths)<=3*d)
        check(len(lev[-1])==L)
        if L>=12*d:
            n=L
            for h in reversed(widths):
                check(2*h<n); n-=2*h
            check(n>=F(L,2))

# Actual 4D plaquette base supports and coarse cell closures on an irregular
# periodic grid. Test original factors and generated fine-cell factor scopes.
L=7; lev=levels(L,3)
for coarse,fine in zip(lev,lev[1:]):
    big=intervals(L,coarse); small=intervals(L,fine)
    interior={x:i for i,b in enumerate(big) for x in b[1:-1]}
    def cell(x):
        if any(t in coarse for t in x): return None
        return tuple(interior[t] for t in x)
    for x in product(range(L),repeat=4):
        for i in range(4):
            for j in range(i+1,4):
                y=tuple((v+(k==i))%L for k,v in enumerate(x))
                z=tuple((v+(k==j))%L for k,v in enumerate(x))
                check(len({cell(t) for t in (x,y,z)}-{None})<=1)
    for box in product(small,repeat=4):
        # A generous closure includes every actual generated neighbour.
        check(len({cell(x) for x in product(*box)}-{None})<=1)

print(f'P25 exact finite controls: {checks} PASS')
