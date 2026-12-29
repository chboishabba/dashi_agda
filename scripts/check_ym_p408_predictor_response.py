#!/usr/bin/env python3
"""Exact finite fixtures for common-carrier conditional predictor response."""
from fractions import Fraction as F
from itertools import product

checks = 0
def ck(x):
    global checks
    assert x
    checks += 1

def mean(p, f):
    return sum(a*b for a,b in zip(p,f))

def pred(p, f, s):
    return [sum(p[j]*f[j] for j in range(len(p)) if s[j]==x)/sum(p[j] for j in range(len(p)) if s[j]==x) for x in s]

def gram(p, f, g, s):
    m,n=pred(p,f,s),pred(p,g,s)
    return mean(p,[a*b for a,b in zip(m,n)])

def fixture(p, w, u, v, s, a):
    z=mean(p,w); t=[x*y/z for x,y in zip(p,w)]
    b=pred(p,w,s)
    q=F(2,3); alpha=(1-q)**2
    data=[]
    for f in (u,v):
        m=pred(p,f,s); n=pred(t,f,s)
        r=[x-y for x,y in zip(f,m)]
        d=mean(p,[(1-x)*y*y for x,y in zip(w,f)])
        B=mean(p,[(1-x)*y*y for x,y in zip(b,m)])
        R=mean(p,[(1-x)*y*y for x,y in zip(w,r)])
        T=mean(p,[(1-x)*y*y for x,y in zip(b,r)])
        J=z*mean(t,[(x-y)**2 for x,y in zip(n,m)])
        h=[2*x*y-x*x for x,y in zip(m,f)]
        G=gram(p,f,f,s); Gt=gram(t,f,f,s)
        ck(G-z*Gt==mean(p,[(1-x)*y for x,y in zip(w,h)])-J)
        ck(0<=J<=T)
        ck(G-z*Gt<=d)
        cross=mean(p,[(1-x)*y*zz for x,y,zz in zip(w,m,r)])
        ck(cross*cross<=B*R)
        ck(G-z*Gt==B+2*cross-J)
        # Derivative of sum_s N_s^2/B_s under an unnormalized score tilt.
        deriv=F(0)
        for x in set(s):
            ids=[i for i,y in enumerate(s) if y==x]
            mass=sum(p[i] for i in ids); num=sum(p[i]*f[i] for i in ids)
            dm=sum(p[i]*a[i] for i in ids); dn=sum(p[i]*a[i]*f[i] for i in ids)
            deriv+=2*num*dn/mass-num*num*dm/(mass*mass)
        deriv-=G*mean(p,a)
        ck(deriv==mean(p,[x*y for x,y in zip(a,h)])-mean(p,a)*mean(p,h))
        data.append((G,Gt,d,B,R,T,cross,J,h,deriv))
    gu,gv=data
    M=q*gv[0]-alpha*gu[0]; Mt=q*gv[1]-alpha*gu[1]
    h=[q*x-alpha*y for x,y in zip(gv[8],gu[8])]
    ck(M-z*Mt==mean(p,[(1-x)*y for x,y in zip(w,h)])-q*gv[7]+alpha*gu[7])
    ck(M>=z*Mt+mean(p,[(1-x)*y for x,y in zip(w,h)])-q*gv[5])
    ck(q*gv[9]-alpha*gu[9]==mean(p,[x*y for x,y in zip(a,h)])-mean(p,a)*mean(p,h))

for w in product((F(1,4),F(1,2),F(1)),repeat=4):
    for s in ([0,0,1,1],[0,1,0,1],[0,0,0,0],[0,1,2,3]):
        for u,v in (([1,-2,3,0],[0,2,-1,4]),([1,1,-1,-1],[3,-3,1,-1])):
            fixture([F(1,10),F(2,10),F(3,10),F(4,10)],w,u,v,s,[2,-1,4,-3])
# Actual shared-chord weak-chart finite factor from SG5, all 27 states.
states=list(product(range(3),repeat=3))
for r,t in product((F(1,8),F(1,2),F(1)),repeat=2):
    weights=[r**(x==0)*t**((y==0)+(y==x)+(z==0)+(z==x)) for x,y,z in states]
    p=[x/sum(weights) for x in weights]
    w=[r**(y==z) for x,y,z in states]
    fixture(p,w,[F(3*(x==0)-1,2) for x,y,z in states],[F(y==z) for x,y,z in states],[x for x,y,z in states],[F(y==z) for x,y,z in states])
# Positive and negative Gram defect; no general PSD order for predictors.
p=[F(1,2)]*2; w=[F(1),F(1,2)]; z=mean(p,w); t=[x*y/z for x,y in zip(p,w)]
ck(gram(p,[1,-1],[1,-1],[0,0])<z*gram(t,[1,-1],[1,-1],[0,0]))
ck(gram(p,[1,-1],[1,-1],[0,1])>z*gram(t,[1,-1],[1,-1],[0,1]))
print(f'PASS {checks} exact rational assertions')
