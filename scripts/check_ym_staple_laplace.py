#!/usr/bin/env python3
"""Exact Gaussian coefficient and ambient-normal controls; not Wilson integration."""
from fractions import Fraction as F
from itertools import product
from math import prod

checks=0
def check(ok):
    global checks
    assert ok
    checks+=1

def add(*ps):
    out={}
    for p in ps:
        for k,v in p.items():out[k]=out.get(k,F(0))+v
    return out

def scale(p,c):return {k:v*c for k,v in p.items()}
def mul(p,q):
    out={}
    for a,x in p.items():
        for b,y in q.items():
            k=tuple(i+j for i,j in zip(a,b));out[k]=out.get(k,F(0))+x*y
    return out
def moment(n):return 0 if n%2 else prod(range(1,n,2))
def avg(p):return sum((v*prod(moment(i) for i in k) for k,v in p.items()),F(0))
def mono(d,n):return [k for k in product(range(n+1),repeat=d) if sum(k)==n]

# Taylor expansion of Z and of the numerator E[beta(Phi-min Phi)]
# through the t² coefficient, t=beta^-1/2. Gaussian homogeneity fixes
# the first correction of the normalized thermal mean.
for d in (1,2,3):
    zero=(0,)*d
    Q={k:F(1,2) for k in mono(d,2) if 2 in k}
    for a,b,c,e in product((-2,-1,0,1,2),repeat=4):
        w0={zero:F(2)}
        w1={k:F(a*(i+1)) for i,k in enumerate(mono(d,1))}
        w2={k:F(b*(i%3-1)) for i,k in enumerate(mono(d,2))}
        P3={k:F(c*(i%3-1)) for i,k in enumerate(mono(d,3))}
        P4={k:F(e*(i%2+1)) for i,k in enumerate(mono(d,4))}
        z1=add(w1,scale(mul(w0,P3),-1))
        z2=add(w2,scale(mul(w1,P3),-1),scale(mul(w0,P4),-1),scale(mul(w0,mul(P3,P3)),F(1,2)))
        n0=mul(Q,w0)
        n1=add(mul(Q,z1),mul(P3,w0))
        n2=add(mul(Q,z2),mul(P3,z1),mul(P4,w0))
        check(avg(z1)==avg(n1)==0)
        check(avg(n0)==F(d,2)*avg(w0))
        check(avg(n2)==(F(d,2)+1)*avg(z2))

# SU2 fundamental exact ambient normal residual in terms of u=|M|.
# beta m/2(1-u)^2, leading correction K²/(2 beta m).
for den in range(1,51):
    for num in range(den+1):
        u=F(num,den)
        for beta,m in product((1,2,7,19),(2,6,12)):
            K=F(beta*m,2)*(1-u*u)
            residual=F(beta*m,2)*(1-u)**2
            leading=K*K/(2*beta*m)
            check(0<=residual-leading<=4*K**3/(beta*beta*m*m))
            check(residual-leading==F(beta*m,8)*(1-u)**3*(3+u))

# Hermitian normal and skew tangent parts are orthogonal in the real
# Frobenius metric. Real 3x3 skew/symmetric subcase.
for x,y,z,a,b,c in product((-1,0,1),repeat=6):
    T=((0,x,y),(-x,0,z),(-y,-z,0));N=((a,b,c),(b,c,a),(c,a,b))
    inn=lambda X,Y:sum(i*j for r,s in zip(X,Y) for i,j in zip(r,s))
    M=tuple(tuple(i+j for i,j in zip(r,s)) for r,s in zip(T,N))
    check(inn(T,N)==0 and inn(M,M)==inn(T,T)+inn(N,N))
print('exact staple Laplace controls:',checks,'PASS')
