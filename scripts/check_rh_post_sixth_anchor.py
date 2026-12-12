"""Exact scalar tail and endpoint-gauge checks for the original RH post-sixth cut.
Synthetic polynomial and sine controls are not actual zeta discrepancy data.
"""
from fractions import Fraction as F
from math import factorial
from itertools import product
import sympy as s

def mul(z,w):
    return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]

def check():
    a,b=s.symbols('a b',real=True)
    p=[1,(a*a-b*b)/2,(a**4+b**4-6*a*a*b*b)/24,
       (a**6-15*a**4*b*b+15*a*a*b**4-b**6)/720,
       (a**8-28*a**6*b*b+70*a**4*b**4-28*a*a*b**6+b**8)/40320]
    for n in range(5):
        assert s.expand(s.re((a+s.I*b)**(2*n))/factorial(2*n)-p[n])==0
    ratios=0
    for x,n in product([F(i,32) for i in range(65)],range(32)):
        assert x**(n+6)/factorial(2*(n+6)) <= x**(n+5)/factorial(2*(n+5))/66
        ratios+=1
    clouds=0
    for a,b in product([F(i,16) for i in range(-16,17)],repeat=2):
        x=a*a+b*b; z2=(a*a-b*b,2*a*b); power=(F(1),F(0)); tail=F(0)
        for n in range(13):
            if n>=5: tail+=power[0]/factorial(2*n)
            power=mul(power,z2)
        # Exact bound for ALL omitted terms by a geometric majorant.
        rest=x**13/factorial(26)*F(66,65)
        assert abs(tail)+rest <= F(66,65*factorial(10))*x**5
        clouds+=1
    q,alpha,Q=s.symbols('q alpha Q',real=True)
    c1,c2,c3,c4=s.symbols('c1 c2 c3 c4',real=True)
    J=[c1,c2+c1*(q-alpha),c3+c2*(q-alpha)+c1*(q-alpha)**2/2,
       c4+c3*(q-alpha)+c2*(q-alpha)**2/2+c1*(q-alpha)**3/6]
    for k in range(4):
        assert s.expand(s.diff(J[k],q)-(J[k-1] if k else 0))==0
    # Original fourfold integration-by-parts boundary sign, symbolic polynomials.
    P=(q-alpha)**7-2*(q-alpha)**5+3*(q-alpha)**2+1
    boundary=sum((-1)**k*s.diff(P,q,k+1)*J[k] for k in range(4))
    assert s.expand(s.diff(boundary,q)+s.diff(P,q,5)*J[3])==0
    assert s.expand(boundary.subs(q,alpha)-(s.diff(P,q).subs(q,alpha)*c1-s.diff(P,q,2).subs(q,alpha)*c2+s.diff(P,q,3).subs(q,alpha)*c3-s.diff(P,q,4).subs(q,alpha)*c4))==0
    # A genuine fourth primitive of sin(q) is sin(q), but zero-anchor
    # subtraction produces sin(q)-q+q^3/6. All its jets at zero vanish.
    A=s.sin(q)-q+q**3/6
    assert s.diff(A,q,4)==s.sin(q)
    assert all(s.diff(A,q,k).subs(q,0)==0 for k in range(4))
    # At 2*pi*m, anchored value >= 30*m^3 for m>=1 by pi>3:
    # (2*pi*m)^3/6-2*pi*m = x(x^2/6-1) >= 6m*(6m^2-1)>=30m^3.
    for m in range(1,65): assert 6*m*(6*m*m-1)>=30*m**3
    print(f'PASS: 5 mixed coefficients; {ratios} exact tail ratios; {clouds} exact full-tail certificates; 4 gauge jets; 2 signed boundary identities; 5 sine anchor identities; 64 cubic lower checks')
if __name__=='__main__':check()
