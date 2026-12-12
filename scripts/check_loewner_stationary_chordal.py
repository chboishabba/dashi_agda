#!/usr/bin/env python3
"""Exact finite controls for stationary history quotient and chordal germs.
JMD/DASHI; classical Lagrange inversion and Theodosiadis prior art.
Finite checks are not analytic or Agda kernel certificates.
"""
from fractions import Fraction as Q
from itertools import product
import sympy as S


def mul(x,y):
    a,b=x; c,d=y
    return a*c-b*d,a*d+b*c-b*d


def power(x,n):
    r=(1,0)
    for _ in range(n): r=mul(r,x)
    return r


def rot(x,k): return mul(x,power((0,1),k))


def conj(x): return x[0]-x[1],-x[1]


def coarse(x):
    a,b=x
    return ((a+abs(a-b)-abs(b))/2,(b+abs(a-b)-abs(a))/2)


def fold(x):
    for k in range(3):
        y=rot(x,-k%3)
        if y[0]>y[1]>=0: return k,y
        y=conj(y)
        if y[0]>y[1]>=0: return k,y
    assert coarse(x)==(0,0)
    return None


def signature(x,m):
    f=fold(x)
    if f is None: return None
    k,w=f
    return k,tuple((lambda z:z[0]-z[1])(power(w,1+j*m)) for j in range(4))


def choose(x,n):
    r=Q(1)
    for j in range(n): r*= (x-j)/Q(j+1)
    return r


def main():
    points=list(product(range(-20,21),repeat=2))
    count=0
    for m in [3,6,9,12]:
        seen={}
        for x in points:
            sig=signature(x,m); canonical=fold(x)
            assert seen.setdefault(sig,canonical)==canonical
            if canonical is not None:
                k,w=canonical
                y=rot(conj(w),k)
                assert signature(y,m)==sig
            count+=1
        assert sum(fold(x) is None for x in points)==61
        # Explicit inverse coefficients by Lagrange: g(w)=w sum a_j w^(mj).
        # g/(1+g^m)^(2/m)=w iff g/w=(1+w^m*(g/w)^m)^(2/m).
        u=S.symbols('u'); a=[choose(Q(2*(1+m*j),m),j)/Q(1+m*j) for j in range(5)]
        assert all(c>0 for c in a)
        v=sum(S.Rational(c.numerator,c.denominator)*u**j for j,c in enumerate(a))
        # Raise both sides to integer power m, avoids fractional series.
        assert S.series(v**m-(1+u*v**m)**2,u,0,5).removeO().expand()==0
    print(f'PASS {count} stationary four-moment controls; all 4 inverse-series fixtures')
    fixtures=[([(3,1)],'complex'), ([(4,1)],'double'), ([(5,1)],'simple'), ([(-2,Q(1,2)),(2,Q(1,2))],'triple')]
    z,u=S.symbols('z u')
    checks=0
    for drivers,kind in fixtures:
        W=-z-sum(4*S.Rational(b)/(z-k) for k,b in drivers)
        for k,b in drivers:
            b=S.Rational(b); c=S.I*S.sqrt(8*b)
            w0=-k-sum(4*S.Rational(bb)/(k-kk) for kk,bb in drivers if kk!=k)
            d=S.Rational(2,3)*w0
            # derivative wrt s=u^2 of k+c*u+d*u^2.
            # Leading pole and constant match exactly; remaining term O(u).
            germ=k+c*u+d*u*u
            assert S.simplify(S.limit(u*(W.subs(z,germ)-c/(2*u)-d),u,0))==0
            assert S.simplify(S.limit(W.subs(z,germ)-c/(2*u)-d,u,0))==0
            checks+=1
    print(f'PASS {checks} chordal driver germ controls across all 4 polynomial regimes')


if __name__=='__main__': main()
