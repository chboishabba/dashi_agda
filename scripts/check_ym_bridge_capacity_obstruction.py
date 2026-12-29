#!/usr/bin/env python3
"""Exact algebraic bridge-capacity and centre-staple checks; not physical gap."""
from itertools import product
from fractions import Fraction as F
import sympy as S

def run():
    count=0
    # Six physical plaquette staples can be three z and three conjugate z.
    # Work in Q[z]/(z²+z+1), representing a+bz by (a,b).
    z=(0,1); zb=(-1,-1)
    for signs in product((0,1),repeat=6):
        a=sum((z,zb)[s][0] for s in signs); b=sum((z,zb)[s][1] for s in signs)
        assert ((a,b)==(-3,0)) == (sum(signs)==3); count+=1
    # Algebraic proof: 2(c-1/2)^2-3/2 = 2c²-2c-1.
    c=S.symbols('c',real=True)
    assert S.expand(2*(c-S.Rational(1,2))**2-S.Rational(3,2)-(2*c*c-2*c-1))==0; count+=1
    # SU(5) cos(2pi/5)=(sqrt(5)-1)/4 lies strictly between 0 and 1.
    k=(S.sqrt(5)-1)/4
    assert S.simplify(S.cos(2*S.pi/5)-k)==0 and 0<k<1; count+=1
    # Exact cap for full refresh: minimize e(1-t)^2+c*t² over constants.
    e,c,t=S.symbols('e c t',positive=True)
    assert S.factor(e*(1-t)**2+c*t*t-e*c/(e+c)-(e+c)*(t-e/(e+c))**2)==0; count+=1
    # Arbitrary finite conditional partitions: capacity minimizer is e/(e+c)
    # on the unprescribed states; verify direct full-refresh form and variance.
    for n in range(3,8):
        weights=list(range(1,n+1)); zsum=sum(weights); p=[F(x,zsum) for x in weights]
        for labels in product((0,1,2),repeat=n):
            if 0 not in labels or 1 not in labels: continue
            e=sum(p[i] for i in range(n) if labels[i]==0)
            c=sum(p[i] for i in range(n) if labels[i]==1)
            f=[F(1) if l==0 else F(0) if l==1 else e/(e+c) for l in labels]
            mean=sum(x*y for x,y in zip(p,f))
            var=sum(x*(y-mean)**2 for x,y in zip(p,f))
            assert var==e*c/(e+c); count+=1
            assert sum(p[i]*p[j]*(f[i]-f[j])**2 for i in range(n) for j in range(n))/2==var; count+=1
            assert var>=e*c; count+=1
            if c>=F(1,2): assert var>=e/2; count+=1
    print('PASS',count,'exact algebraic assertions; no continuous-group gap claim')
if __name__=='__main__': run()
