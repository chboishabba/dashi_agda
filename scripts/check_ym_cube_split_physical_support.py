#!/usr/bin/env python3
"""P.22 exact finite controls; not continuous Wilson or continuum acceptance."""
from fractions import Fraction as F
from itertools import product
from math import prod

count = 0

def check(ok):
    global count
    assert ok
    count += 1

# Weighted exterior-information split: use the exact lower envelope
# D >= (sqrt(q)*y - eta/sqrt(q)*x)_+^2, not an assumed sign of the cross term.
for sq, eta, x, y in product((F(1), F(3, 4), F(1, 2)),
                              (F(0), F(1, 100), F(1, 10), F(1, 2), F(2)),
                              (F(0), F(1, 3), F(1), F(3), F(10)),
                              (F(0), F(1, 3), F(1), F(3), F(10))):
    q = sq*sq
    D = max(F(0), sq*y-eta*x/sq)**2
    delta = 2*eta*eta/(q+2*eta*eta)
    check(x*x+D >= x*x/2+(1-delta)*q*y*y)
    check((1-delta)*q == q*q/(q+2*eta*eta))
    for d in (F(1, 10), F(1, 3), F(1, 2), F(9, 10)):
        check(D >= (1-d)*q*y*y-(1-d)*eta*eta*x*x/(d*q))
        check(d*(sq*y-eta*x/sq)**2 - (1-d)*d*q*y*y
              +(1-d)*eta*eta*x*x/q == (d*sq*y-eta*x/sq)**2)

# Actual conditional projections on a positive nonproduct finite law.
S = list(product((0, 1), repeat=3))
for weights in ((1,)*8, (1, 3, 1, 7, 2, 5, 8, 2), (7, 1, 1, 7, 1, 7, 7, 1)):
    mu = tuple(F(w, sum(weights)) for w in weights)
    def P(f, axes):
        return tuple(sum(w*v for t,w,v in zip(S,mu,f) if all(s[i]==t[i] for i in axes)) /
                     sum(w for t,w in zip(S,mu) if all(s[i]==t[i] for i in axes)) for s in S)
    def sub(f,g): return tuple(a-b for a,b in zip(f,g))
    def norm(f): return sum(w*v*v for w,v in zip(mu,f))
    for f in product((-1, 1), repeat=8):
        Q, G, H, X = P(f,(0,)), P(f,()), P(f,(0,1)), P(f,(1,))
        check(norm(sub(f,X)) == norm(sub(f,H))+norm(sub(H,X)))
        g = sub(Q,G)
        check(norm(g) == norm(sub(Q,P(Q,(1,))))+norm(sub(P(Q,(1,)),G)))
        check(norm(sub(Q,G)) == norm(sub(Q,P(Q,()))) )
        check(norm(sub(f,G)) == norm(sub(f,Q))+norm(sub(Q,G)))

# Exact upward split composition (BBLR Theorems 100–101).
for w0 in (F(1, 5), F(1), F(2)):
    for A in product((F(1), F(2), F(3)),repeat=3):
        for B in product((F(1), F(5,4), F(2)),repeat=3):
            w = w0
            for a,b in zip(A,B): w = min(1/a,w/b)
            check(w == min([w0/prod(B)]+[1/(A[j]*prod(B[j+1:])) for j in range(3)]))
            for j in range(3):
                check(prod(B[j:]) <= prod(B))

# Exact base-point support counting on a 4D torus, including wrap.
# A support inside an r^4 base box intersects at most (r+n-1)^4 cube origins.
for L,n,r in ((6,2,1),(6,2,3),(8,3,4),(8,2,7),(8,3,8)):
    origins = {(s-d)%L for s in range(r) for d in range(n)}
    check(len(origins)**4 == min(L,r+n-1)**4)
    check(len(origins)**4 <= (r+n-1)**4)
    check(F((2*n+1)**4,n**4) <= F(625,16))

# Exact finite range schedule support propagation: a conditional update on
# a 1D nearest-neighbour cycle changes dependencies only when it hits support.
L=7
for seq in product(range(L),repeat=4):
    support={0}
    for i in seq:
        if i in support:
            support=(support-{i})|{(i-1)%L,(i+1)%L}
    if all(i not in {0,1,6} for i in seq): check(support=={0})
    check(all(min(i,L-i)<=4 for i in support))

print(f'P22 exact finite controls: {count} PASS')
