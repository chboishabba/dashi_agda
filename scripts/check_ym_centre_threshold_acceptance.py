#!/usr/bin/env python3
"""GB14 exact centre acceptance and optimized threshold; finite algebra only."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb
N=0
def ck(v):
    global N
    assert v
    N+=1
for theta,J,margin in product((F(1,192),F(1,8),F(1)),(F(0),F(1,2),F(3)),(F(1,100),F(1),F(5))):
    s0=J/theta+margin
    alpha=(1-J/(theta*s0))/2
    ck(0<alpha<1)
    ck(theta*s0*(1-alpha)-J==(theta*s0-J)/2)
    ck(2*alpha*s0==margin)
    for s in (s0,s0+1,2*s0):
        ck(theta*s*(1-alpha)-J>=(theta*s0-J)/2)
        ck(2*alpha*s>=margin)
for n in range(1,33):
    for x in (F(1,32),F(1,128),F(1,512)):
        if n*x<=F(1,2):ck((1+x)**n-1<=2*n*x)
rng=Random(369)
# Equal-preimage finite flux orbit; include ties and nontrivial lift multiplicity.
for trial in range(96):
    nf=8; no=5; nl=3; R=F(2+trial%3)
    A=[[rng.randrange(-5,6) for _ in range(nf)] for _ in range(no)]
    A[0]=[5]*nf # maximizer ties
    A[1]=[5]+[-5]*(nf-1) # unique maximizing flux
    tops=[max(a) for a in A]; ks=[a.count(t) for a,t in zip(A,tops)]
    prior=[F(rng.randrange(1,8)) for _ in A]
    rows=list(product(range(no),range(nf),range(nl)))
    raw=[prior[i]*R**A[i][f] for i,f,l in rows]; Z=sum(raw); p=[w/Z for w in raw]
    accept=[F(int(A[i][f]==tops[i]),ks[i]) for i,f,l in rows]
    z=sum(w*a for w,a in zip(p,accept)); q=[w*a/z for w,a in zip(p,accept)]
    expected=[prior[i]*R**tops[i]*F(int(A[i][f]==tops[i]),ks[i]) for i,f,l in rows]
    ck(q==[w/sum(expected) for w in expected]); ck(sum(q)==1)
    tv=sum(abs(w-v) for w,v in zip(p,q))/2
    ck(tv<=1-z)
    S=[sum(R**(x-t) for x in a) for a,t in zip(A,tops)]
    pm=[sum(w for w,(j,f,l) in zip(p,rows) if j==i) for i in range(no)]
    ck(z==sum(w/s for w,s in zip(pm,S)))
    if z<1:
        residual=[w*(1-a)/(1-z) for w,a in zip(p,accept)]
        ck(sum(residual)==1); ck(all(w==z*v+(1-z)*u for w,v,u in zip(p,q,residual)))
    vals=[F(rng.randrange(-10,11),3) for _ in rows]; score=[A[i][f] for i,f,l in rows]
    def mean(p,x):return sum(w*v for w,v in zip(p,x))
    def cov(p,x,y):return mean(p,[a*b for a,b in zip(x,y)])-mean(p,x)*mean(p,y)
    B=max(map(abs,vals)); C=max(map(abs,score))
    ck(abs(mean(p,vals)-mean(q,vals))<=2*B*(1-z))
    ck(abs(cov(p,vals,score)-cov(q,vals,score))<=6*B*C*(1-z))
print(N,'exact rational assertions PASS')
