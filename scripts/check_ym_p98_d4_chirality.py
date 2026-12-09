#!/usr/bin/env python3
"""Exact D4 star chirality coefficient; finite geometry, not a gap test."""
from itertools import combinations, permutations
from random import Random
import sympy as s
rng=Random(408)
checks=0

def ck(x):
    global checks
    assert x
    checks+=1

V=range(8)
E=[(i,j) for i,j in combinations(V,2) if i//2!=j//2]
idx={e:i for i,e in enumerate(E)}
D=s.zeros(24,8)
for k,(i,j) in enumerate(E):D[k,i]=1;D[k,j]=-1
L=D.T*D; J=s.ones(8)/8; Q=s.zeros(8)
for a in range(4):Q[2*a:2*a+2,2*a:2*a+2]=s.Matrix([[1,-1],[-1,1]])/2
Lp=Q/6+(s.eye(8)-J-Q)/8
ck(L*Lp==s.eye(8)-J)
axes=[(0,1),(2,3),(0,2),(1,3),(0,3),(1,2)]
C=s.zeros(24,6)
for c,(a,b) in enumerate(axes):
    p=[2*a,2*b,2*a+1,2*b+1,2*a]
    for i,j in zip(p,p[1:]):C[idx[tuple(sorted((i,j)))],c]+=1 if i<j else -1
ck(D.T*C==s.zeros(8,6));ck(C.T*C==4*s.eye(6))
K=[]; As=[]
for c in range(6):
    A=s.zeros(8)
    for e,(i,j) in enumerate(E):A[i,j]=-C[e,c];A[j,i]=C[e,c]
    ck(A.T==-A);ck(A*s.ones(8,1)==s.zeros(8,1))
    As.append(A);K.append(Lp*A)
# All 20 possible distinct family triples; only four axis triangles survive.
expected={(0,2,5):-s.Rational(1,27),(0,3,4):s.Rational(1,27),
          (1,2,4):-s.Rational(1,27),(1,3,5):s.Rational(1,27)}
for i,j,k in combinations(range(6),3):
    a=s.trace(K[i]*K[j]*K[k]);ck(a==expected.get((i,j,k),0))
    for p in permutations([i,j,k]):
        sign=(-1)**sum(p[m]>p[n] for m in range(3) for n in range(m+1,3))
        ck(s.trace(K[p[0]]*K[p[1]]*K[p[2]])==sign*a)

def cross(u):
    a,b,c=u
    return s.Matrix([[0,-c,b],[c,0,-a],[-b,a,0]])
def tau(a,b,c):return s.Matrix.hstack(a,b,c).det()
def gettri(u):return tau(u[0],u[2],u[5])-tau(u[0],u[3],u[4])+tau(u[1],u[2],u[4])-tau(u[1],u[3],u[5])
for _ in range(24):
    u=[s.Matrix([rng.randrange(-3,4) for i in range(3)]) for j in range(6)]
    Z=sum((s.kronecker_product(K[i],cross(u[i])) for i in range(6)),s.zeros(24))
    ck(s.trace(Z)==0)
    ck(s.trace(Z**3)/6==gettri(u)/27)
    # Mixed linear-quadratic Hessian term trace vanishes by color trace.
    L2=s.zeros(8)
    for e in range(24):
        z=sum((C[e,i]*u[i] for i in range(6)),s.zeros(3,1))
        L2-=z.dot(z)*D[e,:].T*D[e,:]/2
    ck(s.trace(Z*s.kronecker_product(Lp*L2,s.eye(3)))==0)
    # Actual axis permutations preserve the oriented trilinear sum.
    for p in permutations(range(4)):
        w=[None]*6
        for i,(a,b) in enumerate(axes):
            aa,bb=p[a],p[b];w[axes.index(tuple(sorted((aa,bb))))]=(1 if aa<bb else -1)*u[i]
        ck(gettri(w)==gettri(u))
    # Swapping either antipodal vertex pair negates all its incident square cycles.
    for a in range(4):ck(gettri([(-1 if a in ab else 1)*x for ab,x in zip(axes,u)])==gettri(u))
    ck(gettri([-x for x in u])==-gettri(u))
# Direct quaternion second-order multiplication, with rational unit edge values.
def qm(q,r):
    a,x=q[0],s.Matrix(q[1:]); b,y=r[0],s.Matrix(r[1:]);
    return [a*b-x.dot(y),*(a*y+b*x+x.cross(y))]
for _ in range(40):
    v=s.Matrix([s.Rational(rng.randrange(-4,5),5) for i in range(3)]);d=1+v.dot(v)
    q=[(1-v.dot(v))/d,*((2/d)*v)]
    y=s.Matrix([rng.randrange(-4,5) for i in range(3)]); z=s.Matrix([rng.randrange(-4,5) for i in range(3)])
    x=s.symbols('x');qi=[1-x*x*y.dot(y)/2,*(x*y)];qj=[1-x*x*z.dot(z)/2,*(-x*z)]
    f=s.expand(1-qm(qm(qi,q),qj)[0]);u=s.Matrix(q[1:])
    ck(f.coeff(x,1)==(y-z).dot(u))
    ck(f.coeff(x,2)==q[0]*(y-z).dot(y-z)/2-y.dot(cross(u)*z))
print(f'{checks} exact rational/symbolic assertions PASS')
