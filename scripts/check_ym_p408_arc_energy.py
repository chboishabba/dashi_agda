#!/usr/bin/env python3
"""Exact finite controls of positive Markov arc energy, not Wilson sampling."""
import sympy as s
from random import Random
from itertools import product
rng=Random(408)
checks=0

def ck(v):
    global checks
    assert v
    checks+=1

def inner(w,A):
    return sum(w[i,j]*A[i,j] for i,j in product(range(w.rows),repeat=2))

for _ in range(24):
    n=3; one=s.ones(n,1)
    pi=s.Matrix([s.Rational(a,6) for a in (1,2,3)])
    W=s.diag(*pi)
    for i,j in ((0,1),(0,2),(1,2)):
        t=s.Rational(rng.randrange(1,5),60)
        W[i,j]=W[j,i]=t; W[i,i]-=t; W[j,j]-=t
    R=s.diag(*[1/a for a in pi])*W; Q=R**2
    W=s.diag(*pi)*Q; D=s.eye(n)-Q
    ck(Q*one==one);ck(W==W.T);ck(W.is_positive_semidefinite)
    H=s.Matrix(n,n,lambda i,j:rng.randrange(-4,5));H=H+H.T
    H=H-inner(W,H)*s.ones(n)
    u=(s.eye(n)+Q).inv()*s.Matrix([sum(Q[i,j]*H[i,j] for j in range(n)) for i in range(n)])
    r=H-u*one.T-one*u.T; J=Q.multiply_elementwise(r)
    ck(J*one==s.zeros(n,1));ck(s.diag(*pi)*J==J.T*s.diag(*pi))
    rho=max(abs(a) for a in r);rho2=inner(W,r.multiply_elementwise(r))
    f=s.Matrix([rng.randrange(-4,5) for j in range(n)])
    g=s.Matrix([rng.randrange(-4,5) for j in range(n)])
    m=rng.randrange(2,8); S=D*sum((Q**(2*j) for j in range(m)),s.zeros(n))
    ck(S==(s.eye(n)-Q**(2*m))*(s.eye(n)+Q).inv())
    def ip(a,b):return (a.T*s.diag(*pi)*b)[0]
    def edge(a,b,p):return inner(W,s.Matrix(n,n,lambda i,j:abs(a[i]-b[j])**p))
    def moment(a,p):return sum(pi[i]*abs(a[i])**p for i in range(n))
    total=0; ef=0;eg=0
    for j in range(m):
        a=Q**j*f;b=Q**(m-1-j)*g
        t=ip(a,J*b)
        ck(t==-inner(W,s.Matrix(n,n,lambda i,k:r[i,k]*(a[i]-a[k])*(b[i]-b[k])))/2)
        ck(t*t<=rho*rho*ip(a,D*a)*ip(b,D*b))
        total+=abs(t);ef+=edge(a,a,4);eg+=edge(b,b,4)
        for h in (a,b):
            h1=Q*h; gap=moment(h,4)-moment(h1,4)
            ck(edge(h,h1,4)<=8*gap)
            ck(moment(h-h1,4)<=16*edge(h,h1,4))
            ck(edge(h,h,4)<=648*gap)
    ck(total*total<=rho*rho*ip(f,S*f)*ip(g,S*g))
    ck(ef<=648*(moment(f,4)-moment(Q**m*f,4)))
    ck(eg<=648*(moment(g,4)-moment(Q**m*g,4)))
    ck(16*total**4<=rho2*rho2*m*m*ef*eg)
    # Closed reflected trace: B and its weighted adjoint, including both arcs.
    P=s.diag(*pi);B=s.Matrix(n,n,lambda i,j:rng.randrange(-2,3));C=P.inv()*B.T*P
    k=rng.randrange(1,4); Z=s.trace(Q**(m+k+2))
    raw=sum(abs(s.trace(B*Q**j*J*Q**(m-1-j)*C*Q**k)) for j in range(m))
    bound=rho*s.trace(B*S*C*Q**k)
    ck(raw<=bound);ck(bound<=rho*s.trace(B*(s.eye(n)-Q**(2*m))*C*Q**k));ck(Z>0)
    # Pure endpoint mode is not controlled by the link telescope.
    ck((s.eye(n)+Q)*u==s.Matrix([sum(Q[i,j]*H[i,j] for j in range(n)) for i in range(n)]))
# A scalar local moment comparison in the actual minimizing-frame algebra:
# 0<=alpha-Re A<=1-Re A for norm alpha<=1, independent of the direction.
for _ in range(200):
    x=s.Rational(rng.randrange(-30,31),30);a=s.Rational(rng.randrange(0,31),30)
    re=a*x;ck(0<=a-re<=1-re)
print(f'{checks} exact rational assertions PASS')
