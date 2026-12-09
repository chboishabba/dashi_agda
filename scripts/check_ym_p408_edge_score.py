#!/usr/bin/env python3
"""Exact finite positive-transfer controls for endpoint/link score decomposition."""
import sympy as s
from random import Random
from itertools import product
rng=Random(408); checks=0

def ck(x):
 global checks
 assert x
 checks+=1

def inner(w,A,B): return sum(w[i,j]*A[i,j]*B[i,j] for i,j in product(range(w.rows),repeat=2))

def split(w,S):
 n=w.rows; one=s.ones(n,1); pi=w*one; Q=s.diag(*[1/x for x in pi])*w
 mean=inner(w,S,s.ones(n)); S=S-mean*s.ones(n)
 g=s.diag(*[1/x for x in pi])*s.Matrix([sum(w[i,j]*S[i,j] for j in range(n)) for i in range(n)])
 u=(s.eye(n)+Q).inv()*g; V=u*one.T+one*u.T; R=S-V
 ck((pi.T*u)[0]==0)
 ck(all(sum(w[i,j]*R[i,j] for j in range(n))==0 for i in range(n)))
 ck(inner(w,V,R)==0)
 ck(inner(w,S,S)==inner(w,V,V)+inner(w,R,R))
 ck(inner(w,V,V)>=2*sum(pi[i]*u[i]**2 for i in range(n)))
 ck(sum(pi[i]*u[i]**2 for i in range(n))<=sum(pi[i]*g[i]**2 for i in range(n)))
 ck(inner(w,R,s.ones(n))==0)
 for f in [s.Matrix([rng.randrange(-4,5) for i in range(n)]) for k in range(3)]:
  ck(inner(w,R,f*f.T)==-inner(w,R,s.Matrix(n,n,lambda i,j:(f[i]-f[j])**2))/2)
 return pi,Q,u,R

for _ in range(40):
 n=3; A=s.Matrix(n,n,lambda i,j:rng.randrange(1,6)); K=A*A.T
 S=s.Matrix(n,n,lambda i,j:rng.randrange(-4,5));S=S+S.T
 for L,b in [(4,1),(6,2),(9,3)]:
  W=(K**b).multiply_elementwise(K**(L-b));W=W/s.trace(K**L)
  ck(sum(W)==1);ck(W.is_positive_semidefinite)
  pi,Q,u,R=split(W,S)
  ck(pi==s.Matrix([(K**L)[i,i]/s.trace(K**L) for i in range(n)]))
  V=s.Matrix(n,n,lambda i,j:i+j);_,_,uv,Rv=split(W,V)
  ck(Rv==s.zeros(n))
# Actual stationary finite reversible PSD example, nonuniform pi via a rational
# positive eigenvector of K=h h^T + t(I-h h^T), h rational unit.
h=s.Matrix([s.Rational(1,3),s.Rational(2,3),s.Rational(2,3)]); n=3
for t in [s.Rational(1,k) for k in range(2,9)]:
 K=h*h.T+t*(s.eye(n)-h*h.T);w=s.diag(*h)*K*s.diag(*h)
 for _ in range(8):
  S=s.Matrix(n,n,lambda i,j:rng.randrange(-4,5));S=S+S.T
  pi,P,u,R=split(w,S)
  f=s.Matrix([2,-1,0]);f=f-(pi.T*f)[0]*s.ones(n,1);f=f/s.sqrt((f.T*s.diag(*pi)*f)[0]);ck(P*f==t*f)
  mean=inner(w,S,s.ones(n));drift=inner(w,S,f*f.T)/t-mean
  rhs=2*sum(pi[i]*u[i]*f[i]**2 for i in range(n))-inner(w,R,s.Matrix(n,n,lambda i,j:(f[i]-f[j])**2))/(2*t)
  ck(s.simplify(drift-rhs)==0)
  # Stationary martingale differences on a four-edge path; no periodic assertion.
  for gap in [1,2,3]:
   RK=P.multiply_elementwise(R)
   ck((pi.T*RK*P**(gap-1)*RK*s.ones(n,1))[0]==0)
print(f'{checks} exact rational/symbolic assertions PASS')
# A nonnegative endpoint cost does not fix the sign of relative spectral drift.
h=s.Matrix([s.Rational(3,5),s.Rational(4,5)]); pi=s.Matrix([x*x for x in h]);f=s.Matrix([-s.Rational(4,3),s.Rational(3,4)])
ck((pi.T*f)[0]==0);ck(sum(pi[i]*f[i]**2 for i in range(2))==1)
drifts=[]
for cost in [(1,0),(0,1)]:
 drifts.append(-sum(pi[i]*cost[i]*(f[i]**2-1) for i in range(2)))
ck(drifts[0]<0<drifts[1]);ck(sum(drifts)==0)
print(f'{checks} total exact rational/symbolic assertions PASS')
# The same residual on a periodic trace need not be orthogonal in time.
h=s.Matrix([s.Rational(1,3),s.Rational(2,3),s.Rational(2,3)]);n=3
K=h*h.T+s.Rational(1,2)*(s.eye(n)-h*h.T);w=s.diag(*h)*K*s.diag(*h)
Q0=s.eye(n)-h*h.T
positive_example=False
for _ in range(12):
 S=s.Matrix(n,n,lambda i,j:rng.randrange(-4,5));S=S+S.T
 pi,P,u,R=split(w,S);J=K.multiply_elementwise(R)
 ck(J*h==s.zeros(n,1));ck(J==J.T)
 for L in [3,4,7]:
  for d in range(1,L):
   term=s.trace(J*K**(d-1)*J*K**(L-d-1));ck(term>=0)
   ck(term==s.Rational(1,2)**(L-2)*s.trace(J*J))
   positive_example=positive_example or term>0
ck(positive_example)
print(f'{checks} total exact rational/symbolic assertions PASS including periodic trace')
