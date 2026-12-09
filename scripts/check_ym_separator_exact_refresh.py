#!/usr/bin/env python3
"""P.24 exact finite separator refresh and period-growing spectral controls."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks = 0


def check(ok):
    global checks
    assert ok
    checks += 1


# Nonproduct periodic spin law, exact separator integration. This tests the
# factor/conditional projection algebra, not continuous Wilson Haar.
L = 6
states = list(product((0, 1), repeat=L))
S = frozenset((0, 2, 4))
blocks = [frozenset((i,)) for i in (1, 3, 5)]
neighbours = {i: frozenset(((i-1) % L, (i+1) % L)) for i in (1, 3, 5)}
allids = frozenset(range(L))
for edgeweights in ((1, 3, 2, 5), (8, 1, 1, 8), (1, 1, 1, 1)):
    raw = [prod(edgeweights[2*x[i]+x[(i+1)%L]] for i in range(L)) for x in states]
    mu = [F(v, sum(raw)) for v in raw]
    def proj(f, ids):
        ids = sorted(ids)
        numer, denom = {}, {}
        keys = [tuple(x[i] for i in ids) for x in states]
        for key, w, v in zip(keys, mu, f):
            numer[key] = numer.get(key, 0) + w*v
            denom[key] = denom.get(key, 0) + w
        return tuple(numer[key]/denom[key] for key in keys)
    def norm(f):
        return sum(w*v*v for w,v in zip(mu,f))
    def sub(f,g):
        return tuple(a-b for a,b in zip(f,g))
    funcs = [tuple(F((-1)**sum(x[i] for i in ids)) for x in states)
             for ids in (frozenset(i for i in range(L) if mask>>i&1) for mask in range(1<<L))]
    funcs += [tuple(F((sum((i+1)*x[i] for i in range(L)) % 7)-3) for x in states)]
    for n in (3, 4, 5, 6):
        for f in funcs:
            p = proj(f,S)
            residual = norm(sub(f,p))
            fine = fibre = coarse = 0
            for o in range(L):
                V = frozenset((o+j)%L for j in range(n))
                I = [b for b in blocks if b <= V]
                K = frozenset(s for s in S&V if all(b in I or s not in neighbours[next(iter(b))] for b in blocks))
                U = K | frozenset().union(*I)
                check(U <= V)
                X, H, G = allids-U, (allids-U)|S, S-K
                xf, hf, gp = proj(f,X), proj(f,H), proj(p,G)
                check(proj(p,X)==gp)
                d = norm(sub(f,xf))
                phi = norm(sub(f,hf))
                v = norm(sub(p,gp))
                check(d == phi + norm(sub(hf,xf)))
                check(d >= phi+v)
                original = norm(sub(f,proj(f,allids-V)))
                check(original >= d)
                inner = S & frozenset((o+j)%L for j in range(1,n-1))
                check(inner <= K)
                check(v >= norm(sub(p,proj(p,S-inner))))
                fine += original/n
                fibre += phi/n
                coarse += norm(sub(p,proj(p,S-inner)))/(n-2)
            check(fibre >= residual)
            check(fine >= residual+F(n-2,n)*coarse)

# Original positive-link base geometry in 4D: a retained single-base
# separator layer separates all eliminated components even across seams.
for L in (4, 5, 6, 7, 8):
    coords = list(product(range(L), repeat=4))
    sep = {0, L//2}
    def cell(x):
        if any(t in sep for t in x):
            return None
        return tuple(t>L//2 for t in x)
    for x in coords:
        for i in range(4):
            for j in range(i+1,4):
                y = tuple((v+(k==i))%L for k,v in enumerate(x))
                z = tuple((v+(k==j))%L for k,v in enumerate(x))
                labels = {cell(t) for t in (x,y,z)}-{None}
                check(len(labels)<=1)

# Telescoping 4D incidence budget, irrespective of number of scales.
for n0 in (16, 32, 64):
    for hs in product((1, 2, 3),repeat=3):
        ns=[n0]
        for h in hs:
            ns.append(ns[-1]-2*h)
        if ns[-1]<=0:
            continue
        ratio=F(1)
        for n,m,h in zip(ns,ns[1:],hs):
            check(ratio*F(n-h+1,n)**4 >= F(ns[-1],n0)**4)
            ratio*=F(m,n)**4
        check(ratio==F(ns[-1],n0)**4)

# Positive finite relative spectral measures include x>1. The second
# decrement kills the plateau and does not allow negative-frequency cancellation.
xs=(F(1,4),F(1,2),F(3,4),F(9,10),F(1),F(5,4))
for weights in product((F(0),F(1,7),F(1)),repeat=len(xs)):
    for n in (0,1,3,7):
        moments=[sum(w*x**j for w,x in zip(weights,xs)) for j in (n,n+1,n+2)]
        d2=moments[0]-2*moments[1]+moments[2]
        check(d2==sum(w*x**n*(1-x)**2 for w,x in zip(weights,xs)))
        check(d2>=0)
        for q,s in ((F(1,2),F(9,10)),(F(3,4),F(9,10))):
            band=sum(w*(1-x) for w,x in zip(weights,xs) if q<=x<=s)
            check((1-s)*q**n*band<=d2)
print(f'P24 exact finite controls: {checks} PASS')
