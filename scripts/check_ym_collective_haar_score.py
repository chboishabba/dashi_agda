#!/usr/bin/env python3
"""P.31 exact rational noncommuting Wilson jets and projection controls."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random

rng = Random(369)
checks = 0

def check(b):
    global checks
    assert b
    checks += 1

zero = (F(0),)*4
one = (F(1),F(0),F(0),F(0))

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def scale(c,x): return tuple(c*a for a in x)
def conj(x): return (x[0],-x[1],-x[2],-x[3])
def mul(x,y):
    a,b,c,d=x; e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def n2(x): return sum(a*a for a in x)

def unit():
    v=[F(rng.randint(-3,3),3) for _ in range(3)]; z=sum(x*x for x in v)
    return ((1-z)/(1+z),*(2*x/(1+z) for x in v))
def tangent(): return (F(0),*(F(rng.randint(-3,3),3) for _ in range(3)))

def jets(u,k,l,sign):
    # exp(t*k) exp(s*l) U; for inverse legs reverse the full ordered product.
    a=(u,mul(k,u),mul(l,u),mul(mul(k,k),u),mul(mul(k,l),u))
    return a if sign==1 else tuple(conj(x) for x in a)

def compose(a,b):
    u,x,y,xx,xy=a; v,z,w,zz,zw=b
    return (mul(u,v),add(mul(x,v),mul(u,z)),add(mul(y,v),mul(u,w)),
            add(add(mul(xx,v),scale(2,mul(x,z))),mul(u,zz)),
            add(add(mul(xy,v),mul(x,w)),add(mul(y,z),mul(u,zw))))

for _ in range(600):
    us=[unit() for _ in range(4)]; ks=[tangent() for _ in us]; ls=[tangent() for _ in us]
    for signs in [(1,1,-1,-1),(1,-1,1,-1)]:
        a=(one,zero,zero,zero,zero)
        for u,k,l,s in zip(us,ks,ls,signs): a=compose(a,jets(u,k,l,s))
        check(n2(a[0])==1)
        check(abs(a[3][0])<=4*sum(map(n2,ks)))
        check(a[4][0]**2<=16*sum(map(n2,ks))*sum(map(n2,ls)))
        # Exact covariant-curl second derivative of the squared plaquette chord.
        check(-a[3][0]==n2(a[1])+sum(x*y for x,y in zip(add(a[0],scale(-1,one)),a[3])))

# Actual 4D periodic incidence, including seams, nonaliased side lengths.
for L in (3,4,5):
    sites=list(product(range(L),repeat=4)); count={(x,i):0 for x in sites for i in range(4)}
    def step(x,i): return tuple((a+(j==i))%L for j,a in enumerate(x))
    for x in sites:
        for i,j in combinations(range(4),2):
            p=((x,i),(step(x,i),j),(step(x,j),i),(x,j))
            check(len(set(p))==4)
            for e in p: count[e]+=1
    check(all(v==6 for v in count.values()))

# Exact quadratic/linear likelihood comparison at real t, both p>=1 and p<=0.
for A,B,C,t,p in product(range(-2,3),range(-2,3),range(-1,2),[F(-2),F(1,3),F(2)],range(-4,6)):
    if 0<p<1: continue
    f=lambda u:A*u*u+B*u+C
    residual=f(p*t)-p*f(t)+(p-1)*f(0)
    check(residual==A*p*(p-1)*t*t)
    check(residual<=abs(A)*p*(p-1)*t*t)

# Exact signed tower and directional Schur minimum on finite probability carriers.
xs=list(product(range(2),repeat=4)); w=[F(i+1,sum(range(1,17))) for i in range(16)]
def mean(s): return sum(a*b for a,b in zip(w,s))
def ip(s,t): return mean([a*b for a,b in zip(s,t)])
def ce(s,n):
    groups={}
    for x,a,b in zip(xs,w,s):
        z=x[:n]; q,r=groups.get(z,(F(0),F(0))); groups[z]=(q+a,r+a*b)
    return [groups[x[:n]][1]/groups[x[:n]][0] for x in xs]
for _ in range(300):
    s=[F(rng.randint(-9,9),4) for x in xs]; s=[x-mean(s) for x in s]
    m=[ce(s,n) for n in range(5)]
    check(ip(s,s)==sum(ip([a-b for a,b in zip(m[n],m[n-1])],[a-b for a,b in zip(m[n],m[n-1])]) for n in range(1,5)))
    for n in range(5):
        check(ip(m[n],m[n])<=ip(s,s))
        v=[F(rng.randint(-9,9),4) for x in xs]; v=[a-b for a,b in zip(v,ce(v,n))]
        check(all(x==0 for x in ce(v,n)))
        q=[a+b for a,b in zip(s,v)]
        check(ip(m[n],m[n])<=ip(q,q))
        if ip(v,v):
            a=-ip(s,v)/ip(v,v); z=[x+a*y for x,y in zip(s,v)]
            check(ip(z,z)==ip(s,s)-ip(s,v)**2/ip(v,v))
            check(ip(m[n],m[n])<=ip(z,z))
# Central lift acts on every noncentral jet by the total central plaquette factor.
for _ in range(60):
    us=[unit() for _ in range(4)]; ks=[tangent() for _ in us]; ls=[tangent() for _ in us]
    def word(us):
        a=(one,zero,zero,zero,zero)
        for u,k,l,d in zip(us,ks,ls,(1,1,-1,-1)):
            a=compose(a,jets(u,k,l,d))
        return a
    a=word(us)
    for cs in product((-1,1),repeat=4):
        c=cs[0]*cs[1]*cs[2]*cs[3]
        b=word([scale(z,u) for z,u in zip(cs,us)])
        check(b==tuple(scale(c,x) for x in a))
# Symmetric absolute row bound yields collective quadratic bound without volume factor.
for n,g in product((4,8,12),(F(1,5),F(1,2),F(3,4))):
    K=[[g**min(abs(i-j),n-abs(i-j)) for j in range(n)] for i in range(n)]
    R=max(map(sum,K))
    for _ in range(30):
        v=[F(rng.randrange(8),3) for i in range(n)]
        check(sum(v[i]*K[i][j]*v[j] for i,j in product(range(n),repeat=2))<=R*sum(x*x for x in v))
print(f'{checks} exact assertions PASS')
