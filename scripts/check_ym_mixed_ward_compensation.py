"""TG78: mixed SU2 Ward probe, conditional force moments, spectral compensation."""
from fractions import Fraction as Q
from itertools import product, combinations
import numpy as np
from scipy.special import roots_jacobi
n=0

def ck(ok):
    global n
    assert ok
    n+=1

def mul(a,b):
    w,x,y,z=a; t,i,j,k=b
    return (w*t-x*i-y*j-z*k,w*i+x*t+y*k-z*j,w*j-x*k+y*t+z*i,w*k+x*j-y*i+z*t)

def inv(a): return (a[0],-a[1],-a[2],-a[3])

def word(*args):
    a=(Q(1),Q(0),Q(0),Q(0))
    for b in args: a=mul(a,b)
    return a

def q(v):
    d=sum(x*x for x in v)
    return ((1-d)/(1+d),*(2*x/(1+d) for x in v))

basis=[tuple(Q(i==j) for i in range(4)) for j in (1,2,3)]
qs=[q(tuple(Q(i,3) for i in v)) for v in product(range(-1,2),repeat=3)]
for k in range(729):
    u=qs[k%27]; t=qs[(k//27)%27]; v=qs[(7*k+3)%27]; r=qs[(11*k+5)%27]
    w=word(inv(u),t,v,inv(r)); m=[-word(inv(u),a,t,b,v,inv(r))[0] for a,b in product(basis,repeat=2)]
    ck(sum(x*x for x in m)==2+w[0]**2)
# Original opposite edges share exactly one plaquette. Count local star overlap.
L=4
for dim in (3,4):
    def shift(x,i): return tuple((z+(j==i))%L for j,z in enumerate(x))
    fs=[]; by={}
    for x in product(range(L),repeat=dim):
        for i,j in combinations(range(dim),2):
            a=((x,i),(shift(x,j),i),(x,j),(shift(x,i),j));fs.append(a)
            for e in a: by.setdefault(e,set()).add(len(fs)-1)
    for a in fs:
        ck(len(by[a[0]]&by[a[1]])==1);ck(len(by[a[2]]&by[a[3]])==1)
# Continuous one-link Haar conditional: t has weight sqrt(1-t^2) exp(R t).
t,w=roots_jacobi(512,.5,.5)
for R in (0,.01,.1,1,2,4,8,16,32,64,128,256,512,1024):
    p=w*np.exp(R*(t-1));p/=p.sum(); v=1-t*t
    ck(abs(R*np.dot(p,v)-3*np.dot(p,t))<1e-8)
    ck(abs(R*np.dot(p,v*v)-5*np.dot(p,t*v))<1e-8)
    ck(R*R*np.dot(p,v*v)<=15+1e-8)
# Exact mixed-sector coefficient and uniform near-pure compensation.
for a,b,c in product(range(1,13),repeat=3):
    r=[Q(1),Q(a,13),Q(b,13),Q(c,13)]
    for T in (2,4,8):
        p=[x**T/sum(y**T for y in r) for x in r];P=sum(x*x for x in p);e=1-p[0]
        for j in (1,2,3):
            z=(1+r[j])/(1-r[j]);d=(p[0]-p[j])*z-(p[0]**2-p[j]**2)*z/P
            ck(P*d==-(p[0]-p[j])*(p[0]+p[j]-P)*z)
            ck(d<=0)
            if e<=Q(1,2): ck(-P*d>=e*(1-2*e)**2*z)
        for i,j in combinations(range(4),2):
            g=(r[i]+r[j])*sum(r[i]**(T-1-k)*r[j]**k for k in range(T))/sum(y**T for y in r)
            h=(r[i]+r[j])*sum(r[i]**(2*T-1-k)*r[j]**k for k in range(2*T))/sum(y**(2*T) for y in r)
            ck(h==g*(p[i]+p[j])/P)
print(n,'checks PASS (including 42 numerical one-link checks)')
