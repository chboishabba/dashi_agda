#!/usr/bin/env python3
"""P.46 exact quaternion, formal Haar moment and original incidence controls."""
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial
from random import Random
rng=Random(369)
checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

def mul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def conj(a):return (a[0],-a[1],-a[2],-a[3])
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def unit():
    v=[F(rng.randrange(-4,5),3) for _ in range(3)]; s=dot(v,v)
    return ((1-s)/(1+s),*(2*x/(1+s) for x in v))
# Actual pointwise one-link action, score-square and Casimir identity.
for m in (4,6,8):
    for _ in range(240):
        beta=F(rng.randrange(1,40),3); u=unit(); V=[unit() for _ in range(m)]
        P=[mul(u,v) for v in V]; A=tuple(map(sum,zip(*P)))
        X=beta*(m-A[0]); K=beta/m*sum(1-mul(v,conj(w))[0] for v,w in combinations(V,2))
        check(K==X-beta/(2*m)*((A[0]-m)**2+dot(A[1:],A[1:])))
        score2=beta*dot(A[1:],A[1:]); lap=3*A[0]; h=score2-lap
        check(K==(1+F(3,2*m)/beta)*X-X*X/(2*m*beta)-F(3,2)-h/(2*m))
        check(score2==2*m*(X-K)-X*X/beta)
# Exact formal coefficients of the tilted S^3 Haar Ward identities.
def moment(n):
    if n<0 or n%2:return F(0)
    k=n//2;return F(factorial(2*k),4**k*factorial(k)*factorial(k+1))
def coef(n,k):return moment(n+k)/factorial(k) if k>=0 else F(0)
for n in range(0,18):
    for k in range(0,26):
        # beta h = kappa^2(1-t^2)-3 kappa t; <h f>=<Delta f>=<grad S grad f>.
        lhs=coef(n,k-2)-coef(n+2,k-2)-3*coef(n+1,k-1)
        check(lhs==n*(n-1)*(coef(n-2,k)-coef(n,k))-3*n*coef(n,k))
        check(lhs==-n*(coef(n-1,k-1)-coef(n+1,k-1)))
# Nonaliased actual original star paths.  Opposite-link probe occurs in exactly
# one staple; the deterministic root-to-probe translation is injective.
for dim,L in ((3,3),(3,4),(4,3),(4,4),(4,5)):
    xs=list(product(range(L),repeat=dim))
    def step(x,i,s=1):return tuple((a+s*(j==i))%L for j,a in enumerate(x))
    probes=set()
    for x in xs:
        for i in range(dim):
            rows=[]
            for j in range(dim):
                if j==i:continue
                y=step(x,j,-1); z=step(x,i)
                # staples from head x+i to tail x, original unoriented labels
                rows += [((z,j),(step(x,j),i),(x,j)),((step(z,j,-1),j),(y,i),(y,j))]
            l=(step(x,(i+1)%dim),i)
            check(l not in probes);probes.add(l)
            check(sum(l in row for row in rows)==1)
            check(sum((l in a)+(l in b)==1 for a,b in combinations(rows,2))==len(rows)-1)
            check(all((x,i) not in row for row in rows))
            check(len(set(rows))==2*(dim-1))
    check(len(probes)==dim*len(xs))
# Bounded-incidence second-Ward dual frame: finite rational surrogate.
# Nonnegative coefficients survive small bounded sparse signed perturbations.
for n in (5,11,25):
    for _ in range(60):
        a=[F(rng.randrange(0,20),5) for _ in range(n)]
        B=[[F(0) for j in range(n)] for i in range(n)]
        eps=F(1,100)
        for i in range(n):
            for j in {(i-1)%n,i,(i+1)%n}:
                B[i][j]=F(rng.randrange(0,12),4)-eps
            B[i][i]+=2
        b=[sum(x*y for x,y in zip(row,a)) for row in B]
        r=[eps*(a[(i-1)%n]+a[i]+a[(i+1)%n]) for i in range(n)]
        check(all(x+y>=2*z for x,y,z in zip(b,r,a)))
        check(dot(r,r)<=9*eps*eps*dot(a,a))
        check(dot(b,b)>=(2-3*eps)**2*dot(a,a))
print(f'{checks} exact assertions PASS')
