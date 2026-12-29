#!/usr/bin/env python3
"""SU2 character-score estimates: exact base/tail checks and numerical stress.
Not a continuous interacting Wilson or physical-gap certificate.
"""
from fractions import Fraction as F
from math import factorial
from random import Random
import numpy as np
import sympy as sp
from scipy.special import ive


def series_bounds(n):
    s = sum((F(2)**(2*k+n)/factorial(k)/factorial(k+n) for k in range(6)), F(0))
    t = F(2)**(12+n)/factorial(6)/factorial(6+n)
    return s, s+t/(1-F(4,7*(7+n)))


def main():
    l1,u1=series_bounds(1); l2,u2=series_bounds(2)
    assert l2/u1>F(13,20)
    assert 4*(1-F(7,10)**2)-3*F(7,10)<0
    assert 4*(F(20,13)-F(13,20))-3<2*(1-F(7,10))
    # sinh(1/2)<5/8: geometric upper bound after the cubic term.
    assert F(1,2)+F(1,48)/(1-F(1,80))<F(5,8)
    # e<3 from its factorial series; hence e/6<1/2.
    assert sum(F(1,factorial(k)) for k in range(5))+F(1,120)/(1-F(1,6))<3
    n,k,x=sp.symbols('n k x', positive=True)
    pol=sp.Poly((n+k)*(n+k+1)**2,k)
    got=sum(c*m for c,m in zip(pol.all_coeffs(),[26,6,2,2]))/2
    assert sp.expand(got-(n**3+5*n**2+14*n+20))==0
    exact=6
    rng=Random(408)
    for _ in range(100):
        # Arbitrary positive original finite law, signed bounded marks and
        # a pointwise bounded signed score tail (no independence assumed).
        w=[rng.randint(1,30) for i in range(9)]; p=[F(a,sum(w)) for a in w]
        f=[F(rng.randint(-5,5)) for i in w]; r=[F(rng.randint(-7,7),7) for i in w]
        mean=lambda v:sum(a*b for a,b in zip(p,v))
        cov=mean([a*b for a,b in zip(f,r)])-mean(f)*mean(r)
        assert abs(cov)<=2*max(map(abs,f)); exact+=1
    tested=0; max_ratio=0.
    for beta in np.geomspace(4,4096,81):
        orders=np.arange(1,402); b=ive(orders,beta)
        m=np.divide(b[1:],b[:-1],out=np.zeros_like(b[1:]),where=b[:-1]>1e-270)
        ok=(m>1e-250)&(b[1:]>1e-250)
        mm=m[ok]; nu=orders[:-1][ok]
        z=-np.log(mm); d=beta*(1/mm-mm)-(2*nu+1)
        assert np.all(d>=-2e-7) and np.all(d<=1+2e-7)
        assert np.all(d<=(1+4/beta)*z+2e-7)
        max_ratio=max(max_ratio,float(np.max(d/z/(1+4/beta))))
        tested+=len(mm)
    print('PASS',exact,'exact scalar/marked controls;',tested,'numerical ratio controls; max normalized ratio',max_ratio)

if __name__=='__main__':
    main()
