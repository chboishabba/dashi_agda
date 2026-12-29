from fractions import Fraction as F
from math import isqrt
import mpmath as mp
import sympy as sp
mp.mp.dps=45
counts=dict(partition=0, pointwise=0, harmonic=0, central=0, budget=0, residue=0)
for x in list(range(2,160))+[256,511,1024,4096]:
    X=mp.mpf(x); L=mp.log(X); S=mp.sqrt(X); c=1+1/L; T=mp.mpf(13)
    reg=[[],[],[],[],[]]
    # Exact squared integer comparisons replace both irrational boundaries.
    for n in range(0,2*x+1):
        far=5*n<=4*x or 4*n>=5*x
        diag=n==x
        up=not far and n>x and 16*(n-x)**2>=x
        lo=not far and n<x and 25*(x-n)**2>=x
        mid=not far and not diag and not up and not lo
        flags=[far,diag,mid,up,lo]
        assert sum(flags)==1
        k=flags.index(True); reg[k].append(n); counts['partition']+=1
        if k in (2,3,4):
            v=mp.log(n)*(X/n)**c*min(1,1/(T*abs(mp.log(X/n))))
            cap=[0,0,mp.log(X+S/4)*(X/(X-S/5))**c,X*mp.log(5*X/4)/(T*abs(n-x)),(mp.mpf(5)/4)**c*X*L/(T*abs(n-x))][k]
            assert v<=cap+mp.mpf('1e-39'); counts['pointwise']+=1
    assert len(reg[2])<=mp.mpf(9)/20*S+1; counts['central']+=1
    for k,u in [(3,S/4),(4,S/5)]:
        ds=[abs(n-x) for n in reg[k]]
        actual=sum((F(1,d) for d in ds),F(0))
        assert mp.mpf(actual.numerator)/actual.denominator<=1/u+L/2
        counts['harmonic']+=1
    A=(mp.mpf(5)/4)**c; d=mp.log(mp.mpf(5)/4)
    C=mp.log(X+S/4)/L*(mp.mpf(9)/20+1/S)*(1-1/(5*S))**(-c)
    assert C<mp.mpf('2.074') and (1+A)/2<mp.mpf('1.363') and mp.e/d+d/2<mp.mpf('12.294') and 4+5*A<mp.mpf('12.624') and 4*d<mp.mpf('.893')
    counts['budget']+=1
s,b,a=sp.symbols('s b a')
for m in [0,1]:
    g=-(m/s+b+a*s)*sp.exp(sp.Symbol('L')*s)/s+m/s**2
    assert sp.residue(g,s,0)==-b-m*sp.Symbol('L'); counts['residue']+=1
assert sp.diff(-1/s,s)==1/s**2; counts['residue']+=1
print(counts, 'total',sum(counts.values()))
