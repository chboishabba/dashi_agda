"""Exact polynomial and scale checks; not Lean or analytic acceptance."""
from fractions import Fraction as F
from math import isqrt
import sympy as sp


def main():
    t = sp.symbols('t')
    p = 10*t**3-15*t**4+6*t**5
    d = 30*t**2*(1-t)**2
    e = 60*t*(1-t)*(1-2*t)
    assert sp.expand(sp.diff(p,t)-d)==0
    assert sp.expand(sp.diff(d,t)-e)==0
    assert sp.integrate(d,(t,0,1))==1
    assert sp.integrate(e,(t,0,sp.Rational(1,2)))-sp.integrate(e,(t,sp.Rational(1,2),1))==sp.Rational(15,4)
    assert sp.integrate(t*e,(t,0,sp.Rational(1,2)))-sp.integrate(t*e,(t,sp.Rational(1,2),1))==sp.Rational(15,8)
    assert sp.integrate(t*d,(t,0,1))==sp.Rational(1,2)
    # Compare the direct difference and product, including both transition endpoints.
    def S(z):
        z=max(F(0),min(F(1),z))
        return z**3*(10-15*z+6*z*z)
    cuts=0
    for x in range(2,257):
        h=isqrt(x-1)+1
        for n in range(-4,2*(x+h)+5):
            v=F(n,2)
            assert S(v-1)*S(F(x+h-v,h))==S(v-1)-S(F(v-x,h))
            cuts+=1
    # All scale comparisons are squared, hence exact (both sides nonnegative).
    scales=0
    for x in range(2,100002):
        h=isqrt(x-1)+1
        M2=x+h
        assert 4*M2<=9*x and 9*M2<=25*x
        # improved curvature variation: (15/4)*(a/h + 1/2)
        # two disjoint transitions; 1/4 ||k||_1 + 2M TV(W) + M weighted TV(W')
        C=F(9,2)+F(15,4)*(2+F(x,h))
        assert M2*C*C<=900*x*x
        scales+=1
    print(f'PASS polynomial=6 difference={cuts} scale={scales}')


if __name__=='__main__':
    main()
