#!/usr/bin/env python3
"""Exact radial normalization/conditional energy checks and literal SU(2) quadrature.
The quadrature is for one conditional link or thin pair, not the full Wilson law.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, factorial
import numpy as np
from scipy.integrate import quad
from scipy.special import gamma


def rising(a, n):
    out = Q(1)
    for k in range(n):
        out *= a+k
    return out


@lru_cache(None)
def gaussian_radial(d, n):
    # Sum of d independent squares divided by two.
    if not d:
        return Q(int(n == 0))
    return sum(comb(n,k)*gaussian_radial(d-1,n-k)*rising(Q(1,2),k)
               for k in range(n+1))


checks = 0
for d in range(1, 33):
    for n in range(21):
        assert gaussian_radial(d,n) == rising(Q(d,2),n)
        checks += 1
        assert rising(Q(d,2),n+1) == (Q(d,2)+n)*gaussian_radial(d,n)
        checks += 1
    assert gaussian_radial(d,2)-gaussian_radial(d,1)**2 == Q(d,2)
    checks += 1

# Exact conditional exterior law: independent radial coordinates only
# after conditioning. Nonconstant conditional minima are retained.
for a,b,c in product(range(1,5),repeat=3):
    ext = [Q(a,a+b+c),Q(b,a+b+c),Q(c,a+b+c)]
    rows = []
    for e,w in enumerate(ext):
        q1,q2 = Q(e+1,5),Q(4-e,7)
        D1,D2 = Q(e,2),Q(2-e,3)
        for i,j in product((0,1),repeat=2):
            p = w*(q1 if i else 1-q1)*(q2 if j else 1-q2)
            rows.append((p,D1+i,D2+j))
    mx = sum(p*x for p,x,y in rows)
    my = sum(p*y for p,x,y in rows)
    cov = sum(p*x*y for p,x,y in rows)-mx*my
    m1 = [Q(e,2)+Q(e+1,5) for e in range(3)]
    m2 = [Q(2-e,3)+Q(4-e,7) for e in range(3)]
    assert mx == sum(w*x for w,x in zip(ext,m1))
    assert my == sum(w*y for w,y in zip(ext,m2))
    assert cov == sum(w*x*y for w,x,y in zip(ext,m1,m2))-mx*my
    checks += 3

print(f'{checks} exact rational assertions PASS')

# Literal SU2 S3 radial tilt: T=kappa(1-u0), density proportional to
# Gamma(3/2,1) times sqrt(1-T/(2*kappa)) on [0,2*kappa].
# Numerical quadrature only; exact proof of the bound is in source.
a = 1.5
def gd(t):
    return t**(a-1)*np.exp(-t)/gamma(a)

num = 0
for kappa in (.05,.2,.5,1,2,5,10,50,100,500,1000):
    end = 2*kappa
    def w(t):
        return np.sqrt(max(0.,1-t/end))
    # Split near zero for large kappa, avoiding a long interval with
    # exponentially tiny tail hiding the dominant integrand.
    split = min(end,50.)
    def integ(fn):
        return quad(fn,0,split,epsabs=1e-12,epsrel=1e-10,limit=250)[0] + (quad(fn,split,end,epsabs=1e-12,limit=250)[0] if end>split else 0.)
    z = integ(lambda t: gd(t)*w(t))
    # Densities cross at w(t)=z. Integrate the positive part of nu-gamma.
    cross = end*(1-z*z)
    tv = quad(lambda t: gd(t)*(w(t)/z-1),0,cross,epsabs=1e-12,epsrel=1e-10,limit=250)[0]
    mean = integ(lambda t: t*gd(t)*w(t))/z
    var = integ(lambda t: t*t*gd(t)*w(t))/z-mean*mean
    assert tv <= min(1.,3/(4*kappa))+1e-10
    assert tv <= 1-z+1e-10
    assert 0 <= mean <= a+1e-10
    assert var >= -1e-10
    num += 4
    print(f'kappa={kappa:7g} TV={tv:.9f} bound={min(1.,3/(4*kappa)):.9f} mean={mean:.9f} variance={var:.9f}')
print(f'{num} numerical quadrature checks PASS (not exact)')
