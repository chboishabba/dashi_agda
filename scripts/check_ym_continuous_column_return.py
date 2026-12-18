#!/usr/bin/env python3
"""GB15: temporal-gauge centralizer columns, exact finite incidence and Bessel diagnostics."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import numpy as np
from scipy.special import ive
exact=numeric=0
def ck(v):
    global exact
    assert v
    exact+=1
def nc(v):
    global numeric
    assert v
    numeric+=1
def mul(p,q):
    a,b,c,d=p; e,f,g,h=q
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(p):return (p[0],-p[1],-p[2],-p[3])
def re(*v):
    p=(F(1),F(0),F(0),F(0))
    for q in v:p=mul(p,q)
    return p[0]
Q=[tuple(F(s*int(i==j)) for i in range(4)) for j in range(4) for s in (-1,1)]
Q += [tuple(F(s,2) for s in v) for v in product((-1,1),repeat=4)]
rng=Random(369); L=3; M=3
sites=list(product(range(L),repeat=3)); edges=list(product(sites,range(3)))
def step(x,i):return tuple((a+int(j==i))%L for j,a in enumerate(x))
faces=[((x,i),(step(x,i),j),(step(x,j),i),(x,j)) for x in sites for i,j in combinations(range(3),2)]
inc={e:[f for f in faces if e in f] for e in edges}
ck(all(len(inc[e])==4 for e in edges)); ck(all(len(set().union(*(set(f) for f in inc[e]))-{e})==12 for e in edges))
for trial in range(16):
    axes={x:rng.randrange(1,4) for x in sites}
    def rot(x,c,s):return tuple(c if i==0 else s if i==axes[x] else F(0) for i in range(4))
    P={x:rot(x,F(3,5),F(4,5)) for x in sites}
    U={(e,t):rng.choice(Q) for e in edges for t in range(M)}
    def temporal(V,e,t):
        x,i=e; y=step(x,i)
        if t<M-1:return re(V[e,t],inv(V[e,t+1]))
        return re(V[e,t],P[y],inv(V[e,0]),inv(P[x]))
    def spatial(V,f,t):
        a,b,c,d=[V[e,t] for e in f];return re(a,b,inv(c),inv(d))
    def rotate(V,e,c,s):
        W=V.copy(); g=rot(e[0],c,s)
        for t in range(M):W[e,t]=mul(g,V[e,t])
        return W
    e=rng.choice(edges); f=rng.choice([f for f in edges if f!=e and all(f not in a for a in inc[e])])
    def score(V,e):return sum(spatial(V,a,t) for a in inc[e] for t in range(M))
    a=score(U,e); b=score(rotate(U,e,0,1),e)
    aa=score(U,f); bb=score(rotate(U,f,0,1),f)
    base=sum(spatial(U,h,t) for h in faces for t in range(M))-a-aa
    for c,s in ((F(3,5),F(4,5)),(F(-5,13),F(12,13)),(F(0),F(1))):
        V=rotate(rotate(U,e,c,s),f,-s,c)
        ck(all(temporal(V,j,t)==temporal(U,j,t) for j in edges for t in range(M)))
        ck(score(V,e)==c*a+s*b);ck(score(V,f)==-s*aa+c*bb)
        ck(sum(spatial(V,h,t) for h in faces for t in range(M))==base+c*a+s*b-s*aa+c*bb)
        ck(a*a+b*b>=score(V,e)**2)
# Actual Bessel derivatives against numerical quadrature, not enclosures.
for k in (1.,2.,5.,10.,30.,100.,1000.):
    theta=np.linspace(-np.pi,np.pi,32768,endpoint=False)
    c=np.cos(theta); p=np.exp(k*(c-1)); p/=p.sum()
    for n in range(1,13):
        b=ive(n,k)/ive(0,k); d=(ive(n-1,k)+ive(n+1,k))/(2*ive(0,k))-b*ive(1,k)/ive(0,k)
        f=np.cos(n*theta)
        nc(abs(b-np.dot(p,f))<2e-12)
        nc(abs(d-(np.dot(p,f*c)-np.dot(p,f)*np.dot(p,c)))<2e-12)
        nc(abs(d)<=32*n*n/k**2)
# Correct optimal equal-exponent threshold, not merely a sufficient choice.
for theta,J,gap in product((F(1,192),F(1,8),F(1)),(F(0),F(1),F(3)),(F(1,100),F(1),F(10))):
    s=J/theta+gap; alpha=(theta*s-J)/(s*(theta+2))
    ck(0<alpha<1); ck(theta*s*(1-alpha)-J==2*alpha*s)
print(exact,'exact assertions;',numeric,'numerical diagnostics PASS')
