#!/usr/bin/env python3
"""Exact finite marked-fold and quaternion-orientation controls; no Wilson gap claim."""
from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

def tr(A): return list(zip(*A))
for lam in [(Q(1),Q(1,2),Q(1,3)),(Q(1),Q(1),Q(1,4)),(Q(1),Q(2,3),Q(0))]:
    for seed in range(5):
        H=[[Q(rng.randrange(-9,10),3) for j in lam] for i in lam]
        for f,M in product((1,2),(8,11,15)):
            Z=sum(x**(M+2*f) for x in lam)
            def w(A,r,i,j): return A[i][j]**2*lam[i]**(M-r)*lam[j]**r/Z
            def split(A,r,k):
                F=R=Q(0)
                for i,j in product(range(len(lam)),repeat=2):
                    if not lam[i] or not lam[j]: continue
                    x=lam[j]/lam[i]; t=w(A,r,i,j)*(1-x**k)**2
                    if x<1: F+=t
                    if x>1: R+=t
                return F,R
            for k in range(1,M//2):
                for r in range(1,M-2*k):
                    F,R=split(H,r,k)
                    rr=M-r-2*k
                    ck(R==split(tr(H),rr,k)[0])
                    def C(r): return sum(w(H,r,i,j) for i,j in product(range(len(lam)),repeat=2))
                    ck(F+R==C(r)-2*C(r+k)+C(r+2*k))
                    if r<=rr: ck(F<=F+R<=F+split(tr(H),r,k)[0])
                    for q in (Q(1,3),Q(1,2),Q(3,4)):
                        Fhard=sum(w(H,r,i,j)*(1-(lam[j]/lam[i])**k)**2 for i,j in product(range(len(lam)),repeat=2) if lam[i] and lam[j] and lam[j]/lam[i]<=q)
                        ck(Fhard<=q**(r-1)*C(1))

def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def scale(s,a):return tuple(s*x for x in a)
def mul(a,b):
    x,u=a[0],a[1:]; y,v=b[0],b[1:]; c=cross(u,v)
    return (x*y-dot(u,v),)+tuple(x*vi+y*ui+ci for ui,vi,ci in zip(u,v,c))
def quat(v):
    s=dot(v,v);return ((1-s)/(1+s),)+scale(2/(1+s),v)
axes=[tuple(Q(s if i==j else 0) for i in range(3)) for j in range(3) for s in (-1,1)]
for _ in range(1000):
    A,B,C,D=[quat(tuple(Q(rng.randrange(-5,6),5) for j in range(3))) for i in range(4)]
    u,v,w,z=A[1:],B[1:],C[1:],D[1:]
    ck(dot(cross(u,v),cross(u,v))==dot(u,u)*dot(v,v)-dot(u,v)**2)
    ck(mul(mul(A,B),C)[0]-mul(mul(C,B),A)[0]==-2*dot(cross(u,v),w))
    def pt(n,u,v):return dot(sub(u,scale(dot(n,u),n)),cross(n,v))
    # Six axes integrate these degree-two polynomials exactly, not arbitrary Haar functions.
    ck(sum(pt(n,u,v) for n in axes)==0)
    ck(sum(pt(n,u,v)*pt(n,w,z) for n in axes)/6==dot(cross(v,u),cross(z,w))/3)
print(f'{checks} exact assertions PASS')
