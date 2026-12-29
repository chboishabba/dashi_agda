from fractions import Fraction as F
import itertools
import sympy as sp

counts = dict(prefix=0, tail=0, signs=0, strip=0, limit=0)
for a in (0, 1):
    for N in range(0, 100):
        U = F(2*N+1,2)
        k = (N+a)//2
        actual = [j for j in range(1, 102) if -U < a-2*j < 0]
        assert actual == list(range(1,k+1))
        counts['prefix'] += 1
        for x in (2,3,5,10):
            r=F(1,x*x); C=F(x)**(a-2)
            for j in (0,1,2,7):
                t=F(x)**(a-2*(j+1))/(2*(j+1)-a)
                assert 0<=t<=C*r**j
                counts['tail']+=1
            tail=sum((F(x)**(a-2*(j+1))/(2*(j+1)-a) for j in range(k,k+15)),F(0))
            assert tail <= C*r**k/(1-r)
            counts['tail']+=1
for lo,hi,T in [(-10,10,10),(-11,9,10),(-9,11,10),(-19,21,20)]:
    for g in (F(j,4) for j in range(-4*(T+2),4*(T+2)+1)):
        if abs(g)<=T+1 and not lo<=g<=hi:
            assert T-1<=abs(g)<=T+1
        counts['strip']+=1
# A finite contour with orientation R+bottom-top-left = origin-N+P.
R,B,T,L,O,N,P=sp.symbols('R B T L O N P')
assert sp.expand((R+B-T-L)-(O-N+P)-(R-O+N-P+B-T-L))==0
counts['signs']+=1
# Reverse solve: the residual is left-bottom+top. No improper edge limit needed.
assert sp.expand((R-O+N-P).subs(R,O-N+P-B+T+L)-(L-B+T))==0
counts['signs']+=1
for x in (2,3,5,10):
    for a in (0,1):
        C=F(x)**(a-2); r=F(1,x*x)
        prev=C/(1-r)
        for n in range(2,100):
            bound=C*r**((n+a)//2)/(1-r)
            assert 0<bound<=prev
            prev=bound
            counts['limit']+=1
print(counts,'total',sum(counts.values()))
