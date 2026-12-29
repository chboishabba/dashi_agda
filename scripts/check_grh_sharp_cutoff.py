"""Exact rational controls for the C2 cutoff and dyadic tail; not an analytic proof."""
from fractions import Fraction as F
from math import isqrt
import sympy as sp


def smooth(t):
    return t**3*(10-15*t+6*t*t)


def cutoff(x,h,n):
    if n <= x:
        return F(1)
    if n >= x+h:
        return F(0)
    return smooth(F(x+h-n,h))


def main():
    t=sp.symbols('t')
    S=t**3*(10-15*t+6*t*t)
    assert sp.expand(S+S.subs(t,1-t)-1)==0
    assert sp.expand(sp.diff(S,t)-30*t*t*(1-t)**2)==0
    for a in (0,1):
        assert sp.diff(S,t).subs(t,a)==0
        assert sp.diff(S,t,2).subs(t,a)==0
    assert sp.integrate(sp.diff(S,t,2),(t,0,sp.Rational(1,2))) - sp.integrate(sp.diff(S,t,2),(t,sp.Rational(1,2),1)) == sp.Rational(15,4)
    boundary=0
    for x in range(2,513):
        h=isqrt(x-1)+1
        assert h*h>=x and (h-1)**2<x and h<=x
        for n in range(x+h+2):
            w=cutoff(x,h,n)
            assert 0<=w<=1
            assert (n<=x and w==1) or (x<n<x+h) or (n>=x+h and w==0)
            boundary+=1
        assert sum(cutoff(x,h,n) for n in range(x+1,x+h+1))==F(h-1,2)
    tails=0
    for B in range(1,65):
        v=F(0)
        for m in range(129):
            assert v==2*B+2-F(2*B+2*m+2,2**m)
            assert v<=2*B+2
            v+=F(B+m,2**m)
            tails+=1
    print(f'PASS boundary={boundary} dyadic_tail={tails} symbolic_cutoff=7')


if __name__=='__main__':
    main()
