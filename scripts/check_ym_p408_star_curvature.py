#!/usr/bin/env python3
"""Exact local root-star curvature coefficients; not a physical gap test."""
from itertools import combinations, product
import sympy as s
count=0
def ck(x,y):
    global count
    assert x==y,(x,y)
    count+=1
edges=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
B=s.zeros(24,8)
for e,(i,j) in enumerate(edges): B[e,i]=1; B[e,j]=-1
L=B.T*B; J=s.ones(8)/8; K=(L+J).inv()-J
C=s.Matrix.hstack(*B.T.nullspace()); P=C*(C.T*C).inv()*C.T
W=s.Matrix(24,24,lambda e,f: K[edges[e][0],edges[f][0]]*K[edges[e][1],edges[f][1]]-K[edges[e][0],edges[f][1]]*K[edges[e][1],edges[f][0]])
Q=(C.T*C).inv()*C.T*W*C
x=s.Symbol('lambda')
ck(L.charpoly(x).as_expr().expand(),(x*(x-6)**4*(x-8)**3).expand())
ck(Q.charpoly(x).as_expr().expand(),((x-s.Rational(1,36))**6*(x-s.Rational(1,48))**8*(x-s.Rational(1,64))**3).expand())
ck(P*P,P); ck(B.T*C,s.zeros(8,17)); ck(W*C,C*Q)
for r in (B*K*B.T).diagonal(): ck(r,s.Rational(7,24))
# Root pinning changes Gaussian coordinates but not divergence-free edge wedges.
Kr=s.zeros(8); Kr[1:,1:]=L[1:,1:].inv()
Wr=s.Matrix(24,24,lambda e,f: Kr[edges[e][0],edges[f][0]]*Kr[edges[e][1],edges[f][1]]-Kr[edges[e][0],edges[f][1]]*Kr[edges[e][1],edges[f][0]])
ck(C.T*Wr*C,C.T*W*C)
# Non-normalized rational anti-Hermitian basis; norm squares retained.
for N in (2,3,4):
    ts=[]
    for i,j in combinations(range(N),2):
        T=s.zeros(N); T[i,j]=T[j,i]=s.I; ts.append((T,2))
        T=s.zeros(N); T[i,j]=1; T[j,i]=-1; ts.append((T,2))
    for k in range(1,N): ts.append((s.I*s.diag(*([1]*k+[-k]+[0]*(N-k-1))),k*(k+1)))
    for A,ga in ts:
        # adjoint Casimir contraction, exactly in the trace metric
        v=sum((-s.trace((A*T-T*A)**2)/g for T,g in ts),s.S(0))
        ck(s.expand(v),2*N*ga)
        # Gaussian quadratic coefficient in ReTr exp(t X)exp(t A)exp(-t Y)
        for ci,cj,cij in [(s.Rational(2,3),s.Rational(3,4),s.Rational(1,4)),(1,1,0)]:
            v=sum((s.trace(T*T*A*A)*ci/4+s.trace(A*A*T*T)*cj/4-s.trace(T*A*A*T)*cij/2)/g for T,g in ts)
            ck(s.expand(v),s.Rational(N*N-1,4*N)*(ci+cj-2*cij)*ga)
    # direct noncommuting cubic coefficient from the trace product
    for X,A,Y in [(ts[0][0],ts[-1][0],ts[1][0]),(ts[-1][0],ts[1][0],ts[0][0])]:
        v=sum(s.re(s.trace(X**i*A**j*(-Y)**k))/(s.factorial(i)*s.factorial(j)*s.factorial(k)) for i,j,k in product(range(4),repeat=3) if i+j+k==3)
        ck(s.expand(v),-s.re(s.trace(X*(A*Y-Y*A)))/2)
print(f'PASS {count} exact assertions; star cycle bands 6/8/3; SU(2)..SU(4)')
