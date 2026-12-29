from fractions import Fraction as F
import math
import mpmath as mp
import sympy as sp

mp.mp.dps = 55
s,p,m,b,L,R,E = sp.symbols('s p m b L R E')
counts = dict(gamma=0, parity=0, quarter=0, algebra=0, local=0, edge=0, decay=0)
# Reciprocal Gamma factor at -n: the nonzero polynomial part is (-1)^n n!.
for n in range(41):
    z = -n
    assert math.prod(z+j for j in range(n)) == (-1)**n*math.factorial(n)
    counts['gamma'] += 1
for k in (0,1):
    for n in range(1,101):
        assert k-2*n == -k-2*(n-k) < 0
        counts['parity'] += 1
    for n in range(2,102):
        w = F(2*k-2*n-1,4)
        assert w.denominator == 4 and (2*w).denominator == 2
        counts['quarter'] += 1
P=1+L*s+s*s*E
G=-(m/s+b+s*R)*P/s+m/s**2
assert sp.cancel(G+(b+m*L)/s-(-m*E-b*(L+s*E)-R*P)) == 0
counts['algebra'] += 1
W,Wp,Q=sp.symbols('W Wp Q')
assert sp.cancel(W*(m/(s-p)+b+(s-p)*R)+Q-m*Wp/(s-p)-(m*(W-Wp)/(s-p)+W*(b+(s-p)*R)+Q))==0
counts['algebra'] += 1
# Actual primitive real characters, not synthetic zero functions.
for chi,k in [([0,1,-1],1),([0,1,-1,-1,1],0)]:
    q=len(chi)
    for n in range(0,7):
        a=-k-2*n
        h=mp.mpf('1e-18')
        v=mp.dirichlet(a+h,chi)
        d=mp.dirichlet(a+h,chi,derivative=1)
        assert abs(h*d/v-1)<mp.mpf('1e-14')
        counts['local'] += 1
    if k==1:
        assert abs(mp.dirichlet(0,chi))>mp.mpf('0.1')
        counts['local'] += 1
    for n in (2,3,5,10,20):
        U=mp.mpf(n)+mp.mpf('0.5')
        for t in (0,mp.mpf('0.25'),-mp.mpf('0.25'),2,-2,11,-11):
            z=-U+mp.j*t
            v=mp.dirichlet(z,chi); d=mp.dirichlet(z,chi,derivative=1)
            K=U+abs(t)+abs(mp.log(q)-mp.log(mp.pi))+mp.pi+4
            assert abs(d/v)<=K
            counts['edge'] += 1
            for x in (2,3,10):
                assert abs(-d/v*x**z/z)<=K/U*mp.exp(-U*mp.log(x))
                counts['decay'] += 1
print(counts, 'total',sum(counts.values()))
