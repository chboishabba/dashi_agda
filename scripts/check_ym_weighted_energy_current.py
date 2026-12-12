#!/usr/bin/env python3
"""Exact finite controls for weighted direct energy response and zero modes."""
from fractions import Fraction as F
from itertools import product

checks = 0
def ck(ok):
    global checks
    assert ok
    checks += 1

# Exact weighted action-score split, including chart Jacobian and sign.
for u, v, j, w0, w1, wi, c, d in product(range(-1, 2), repeat=8):
    A = u + v - j
    direct = c * (w0*u + w1*v) + d
    remainder = c*((w0-wi)*u + (w1-wi)*v + wi*j) + d
    ck(direct == c*wi*A + remainder)

# Fundamental plus adjoint SU(2), normalized by total dimension 5.
# Use Lie units with fundamental Casimir 3 and adjoint Casimir 8.
for n in range(-100, 101):
    t = F(n, 100)
    s = (2*(1-t) + 4*(1-t*t))/5
    sC = (6*(1-t) + 32*(1-t*t))/5
    ck(sC - 7*s == -F(4,5)*(1-t)**2)

# Flat horizontal projection, scalar weight commutator and zero constant term.
for n in range(2, 6):
    for weights in product(range(-1, 2), repeat=n):
        for v in product(range(-1, 2), repeat=n):
            mean = F(sum(v), n)
            ell = [x-mean for x in v]
            ck(sum(ell) == 0)
            pwell = F(sum(w*x for w,x in zip(weights,ell)), n)
            comm = F(sum((w-weights[0])*x for w,x in zip(weights,ell)), n)
            ck(pwell == comm)
            ck(abs(pwell) <= max(abs(w-weights[0]) for w in weights)*sum(map(abs,ell))/n)

# Finite periodic block-sum transport of signed scalar covariance kernels.
# In dimension one the total row scales by m; in dimension four by m**4.
# Tensor product verifies all four dimensions without a dense 8D array.
for m in (2,3,4):
    N=3*m
    for u in ([1]+[0]*(N-1), [1,-1]+[0]*(N-2), [2,-3,1]+[0]*(N-3), list(range(N))):
        coarse = [sum(u[(m*b+y-x)%N] for x in range(m) for y in range(m)) for b in range(3)]
        ck(sum(coarse)==m*sum(u))
        ck(sum(coarse)**4==m**4*sum(u)**4)
        if sum(u)==0: ck(sum(coarse)==0)

# Exact energy-source derivative in a finite positive family with weights
# p_i*(1-t E_i) at t=0. Derivative of normalized moments equals -covariance.
for p in product((1,2),repeat=3):
    for E in product(range(3),repeat=3):
        for f in product(range(-1,2),repeat=3):
            Z=sum(p); Zp=-sum(x*y for x,y in zip(p,E))
            N=sum(x*y for x,y in zip(p,f)); Np=-sum(x*y*z for x,y,z in zip(p,E,f))
            derivative=F(Np*Z-N*Zp,Z*Z)
            cov=F(sum(x*y*z for x,y,z in zip(p,E,f)),Z)-F(N,Z)*F(-Zp,Z)
            ck(derivative == -cov)
            if E == f: ck(derivative <= 0)

print(f'{checks} exact finite assertions PASS')
