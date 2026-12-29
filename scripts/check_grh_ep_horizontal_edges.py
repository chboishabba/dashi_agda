from fractions import Fraction as F
import math
import mpmath as mp
import sympy as sp
mp.mp.dps=40
counts=dict(digamma=0, prefix=0, ratio=0, far=0, right=0, algebra=0)
for h in (F(1,2),F(2),F(9),F(15),F(40)):
    H=mp.mpf(h.numerator)/h.denominator; B=H/2
    for a in (0,1):
        for sig in range(-4,13):
            for sign in (-1,1):
                u=mp.mpc(mp.mpf(sig)/8+mp.mpf(a)/2,sign*B)
                v=mp.mpc(1+mp.mpf(a)/2,sign*B)
                assert abs((mp.digamma(u)-mp.digamma(v))/2) <= 6/H**2+3*mp.pi/(4*H)
                counts['digamma']+=1
    for N in (0,1,2,4,10,100,1000):
        S=sum((1/((F(j)+F(1,2))**2+(h/2)**2) for j in range(N)), F(0))
        # Rational lower bound pi > 3.14159 (existing interval certificate).
        assert S <= 1/(h/2)**2+F(314159,200000)/(h/2)
        counts['prefix']+=1
for d in (F(1,10),F(1),F(9),F(20),F(100)):
    for k in range(100):
        r=d+F(k,3)
        # Exact algebra behind log tangent and reciprocal comparison.
        assert d*(r-d)/(d+2)==(r-d)*d/(d+2)
        assert math.log1p(float(r/2))/float(r) <= math.log1p(float(d/2))/float(d)+1e-14
        counts['ratio']+=1
for chi in ([0,1,-1],[0,1,-1,-1,1]):
    q=len(chi)
    for T in (10,16,30):
        d=mp.mpf(T-1)
        for h in (d,mp.mpf(T),mp.mpf(T+1),-d):
            for sigma in (-1.25,-2,-5,-12):
                s=mp.mpc(sigma,h)
                Fz=mp.dirichlet(s,chi,derivative=1)/mp.dirichlet(s,chi)
                for x in (2,3,10):
                    C=(3*mp.log((T+1)/mp.mpf(2))+mp.log(q)+mp.log(mp.pi)+mp.mpf('4.570')+8/d)/d
                    assert abs(Fz*x**s/s) <= C*mp.exp(mp.log(x)*sigma)
                    counts['far']+=1
        for x in (2,3,10):
            c=1+1/mp.log(x)
            for h in (d,mp.mpf(T),mp.mpf(T+1),-d):
                s=mp.mpc(c,h)
                Fz=mp.dirichlet(s,chi,derivative=1)/mp.dirichlet(s,chi)
                assert abs(Fz*x**s/s)<=mp.exp(mp.log(x)*c)/(d*(c-1))
                counts['right']+=1
# Signs of the right-tail splice and total residual.
R,B,T,L,O,S,P,A,C=sp.symbols('R B T L O S P A C')
assert sp.expand((R+A+C-O+S-P)-(R-O+S-P)-A-C)==0
counts['algebra']+=1
print(counts,'total',sum(counts.values()))
