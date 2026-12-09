from fractions import Fraction as F
from itertools import product
from math import factorial
from random import Random

checks=0
# Four quarter-slices of a positive symmetric two-state transfer.
# r is the transfer eigenvalue at the chosen physical quarter spacing.
for r in [F(k,32) for k in range(1,32)]+[1-F(1,2**k) for k in range(6,20)]:
    xs=list(product((-1,1),repeat=4))
    w=[(1+r*x[0]*x[1])*(1+r*x[1]*x[2])*(1+r*x[2]*x[3])*(1+r*x[3]*x[0]) for x in xs]
    z=sum(w)
    def E(f): return sum(t*f(x) for t,x in zip(w,xs))/z
    a=(r+r**3)/(1+r**4); c=2*r*r/(1+r**4)
    assert E(lambda x:x[0]*x[1])==a; checks+=1
    assert E(lambda x:x[0]*x[2])==c; checks+=1
    assert E(lambda x:x[0]*x[1]*x[2]*x[3])==c; checks+=1
    ja=lambda x:x[0]*x[2]-c
    jb=lambda x:x[1]*x[3]-c
    for i in range(4):
        for s in (-1,1):
            assert E(lambda x: (ja(x) if i%2==0 else jb(x))*(x[i]==s))==0; checks+=1
    assert E(lambda x:ja(x)*jb(x))/E(lambda x:ja(x)**2)==c/(1+c)==2*r*r/(1+r*r)**2; checks+=1
    assert c/(1+c)<F(1,2); checks+=1
    assert E(lambda x:(x[0]+x[2])*(x[1]+x[3]))/E(lambda x:(x[0]+x[2])**2)==2*r/(1+r*r); checks+=1
    assert 1-2*r/(1+r*r)==(1-r)**2/(1+r*r); checks+=1
    assert E(lambda x:(x[0]-x[2])*(x[1]-x[3]))==0; checks+=1
# Halmos two-projection quaternion relations in real rational blocks.
def mul(a,b): return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2)) for i in range(2))
def scale(c,a): return tuple(tuple(c*x for x in row) for row in a)
def add(a,b): return tuple(tuple(x+y for x,y in zip(u,v)) for u,v in zip(a,b))
I=((1,0),(0,1)); S=((1,0),(0,-1)); J=((0,1),(-1,0))
for n in range(1,50):
    t=F(n,51); a=(1-t*t)/(1+t*t); b=2*t/(1+t*t)
    B=((a,b),(b,-a))
    assert mul(B,B)==I; checks+=1
    assert scale(F(1,2),add(mul(S,B),mul(B,S)))==scale(a,I); checks+=1
    assert scale(1/(2*b),add(mul(S,B),scale(-1,mul(B,S))))==J; checks+=1
    assert mul(J,J)==scale(-1,I) and mul(S,J)==scale(-1,mul(J,S)); checks+=1
# Exact heat-kernel radial inverse-power integrals after y=r^2/(4t).
for r in range(1,33):
    for m in range(2,8):
        val=F(4,r*r)**(m-1)*factorial(m-2)
        if m>2: assert val==F(4*(m-2),r*r)*F(4,r*r)**(m-2)*factorial(m-3); checks+=1
# Max-norm shell count and discrete tail integral budget.
for n in range(1,20):
    assert (2*n+1)**3-(2*n-1)**3==24*n*n+2; checks+=1
for R in range(1,31):
    assert sum(F(24*n*n+2,n**8) for n in range(R+1,4*R+1))<=F(26,5*R**5); checks+=1
# Riesz disjoint-support angle and block innovation on exact positive Gram.
rng=Random(369)
for _ in range(240):
    u=[F(rng.randint(-4,4),5) for _ in range(6)]
    a=[F(rng.randint(-3,3),4) if j<3 else F(0) for j in range(6)]
    b=[F(rng.randint(-3,3),4) if j>=3 else F(0) for j in range(6)]
    def dot(x,y): return sum(p*q for p,q in zip(x,y))
    def ip(x,y): return dot(x,y)+dot(x,u)*dot(y,u)
    C=1+dot(u,u); aa=ip(a,a); bb=ip(b,b); ab=ip(a,b)
    assert dot(a,a)<=aa<=C*dot(a,a); checks+=1
    assert dot(b,b)<=bb<=C*dot(b,b); checks+=1
    assert ab*ab<=(1-1/C)**2*aa*bb; checks+=1
    if bb: assert aa-ab*ab/bb>=dot(a,a); checks+=1
print(f'PASS {checks} exact rational/integer controls')
