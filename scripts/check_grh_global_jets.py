"""Exact symbolic and rational checks of the literal cutoff jets.
Not a Lean proof or analytic acceptance receipt.
"""
from fractions import Fraction as F
from itertools import product
import sympy as sp

def rp(m,t): return max(t,0)**m

def jets(t):
    s=10*rp(3,t)-15*rp(4,t)+6*rp(5,t)-10*rp(3,t-1)-15*rp(4,t-1)-6*rp(5,t-1)
    d=30*rp(2,t)-60*rp(3,t)+30*rp(4,t)-30*rp(2,t-1)-60*rp(3,t-1)-30*rp(4,t-1)
    dd=60*rp(1,t)-180*rp(2,t)+120*rp(3,t)-60*rp(1,t-1)-180*rp(2,t-1)-120*rp(3,t-1)
    return s,d,dd

def main():
    t=sp.symbols('t', real=True)
    s=t**3*(10-15*t+6*t*t)
    assert sp.expand(sp.diff(s,t)-30*t*t*(1-t)**2)==0
    assert sp.expand(sp.diff(s,t,2)-60*t*(1-t)*(1-2*t))==0
    for endpoint in [0,1]:
        assert sp.diff(s,t).subs(t,endpoint)==0 and sp.diff(s,t,2).subs(t,endpoint)==0
    n=0
    for den in range(1,65):
        for i in range(-2*den,3*den+1):
            u=F(i,den)
            expected=(0,0,0) if u<=0 else (1,0,0) if u>=1 else (u**3*(10-15*u+6*u*u),30*u*u*(1-u)**2,60*u*(1-u)*(1-2*u))
            assert jets(u)==expected
            n+=1
    transition=0
    for x,h,v in product(range(2,23),range(1,13),[F(i,4) for i in range(1,145)]):
        t0=v-1; t1=(v-x)/h
        _,d0,dd0=jets(t0); _,d1,dd1=jets(t1)
        # u=log v, d/du=v d/dv. Verify the two transition supports and
        # the derivative majorant for the same difference of transitions.
        a=d0*v; b=d1*v/h
        c=dd0*v*v+d0*v; d=dd1*(v/h)**2+d1*v/h
        assert a>=0 and b>=0 and a*b==0
        assert abs(a-b)==a+b
        assert abs(c-d)<=abs(dd0)*v*v+a+abs(dd1)*(v/h)**2+b
        transition+=1
    print(f'PASS jets={n} transitions={transition} symbolic=4')
if __name__=='__main__': main()
