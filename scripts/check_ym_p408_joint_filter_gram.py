from fractions import Fraction as F
from itertools import product
import random
rng=random.Random(408)
checks=0
def ck(x):
 global checks
 assert x
 checks+=1

def mm(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def tr(a): return sum(a[i][i] for i in range(len(a)))
def tp(a): return list(map(list,zip(*a)))
def sub(a,b): return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
def inn(a,b): return sum(x*y for r,s in zip(a,b) for x,y in zip(r,s))
def ident(n):return [[int(i==j) for j in range(n)] for i in range(n)]
# Complete marked transfer, including nonsymmetric H and its adjoint.
for _ in range(80):
 n=3;s=12;k=2;d=4;f=1;M=2*s
 G=[[rng.randint(1,5) for _ in range(n)] for _ in range(n)]
 K=mm(G,tp(G));P=[ident(n)]
 for i in range(M):P.append(mm(P[-1],K))
 Z=tr(P[M]);H=[[K[i][j]*rng.randint(-3,4) for j in range(n)] for i in range(n)]
 q=F(rng.randint(1,8),9)
 for H0 in (H,tp(H)):
  def mark(t):return mm(mm(P[t],H0),P[s-t-f])
  def c(r):return F(tr(mm(mm(mm(tp(H0),P[r]),H0),P[M-2*f-r])),Z)
  def D(r):return c(r)-2*c(r+k)+c(r+2*k)
  def U(t):return sub(mark(t),mark(t+k))
  l,u,r=U(d-k//2),U(d),U(d+k//2)
  V=sub(l,r);dj=D(2*d);qj=(1+q*q)*dj-q*(D(2*d-k)+D(2*d+k))
  ck(F(inn(u,u),Z)==dj)
  ck(F(inn(l,r),Z)==dj)
  ck(F(inn(l,l),Z)==D(2*d-k))
  ck(F(inn(r,r),Z)==D(2*d+k))
  ck(F(inn(V,V),Z)==D(2*d-k)-2*dj+D(2*d+k))
  ck(qj==(1-q)**2*F(inn(u,u),Z)-q*F(inn(V,V),Z))
  ck(qj==(1+q*q)*F(inn(l,r),Z)-q*F(inn(l,l)+inn(r,r),Z))
# Exact positive joint covariance defect, including arbitrary signed cross terms.
for _ in range(150):
 n=7;p=[F(rng.randint(1,9)) for i in range(n)];p=[x/sum(p) for x in p]
 W=[F(rng.randint(1,10),10) for i in range(n)];z=sum(a*b for a,b in zip(p,W))
 X=[[F(rng.randint(-8,8)) for i in range(n)] for _ in range(3)]
 E=lambda a:sum(pi*ai for pi,ai in zip(p,a))
 Y=[[a-E(x) for a in x] for x in X]
 R=[[E([(1-W[i])*a[i]*b[i] for i in range(n)])+E([(1-W[i])*a[i] for i in range(n)])*E([(1-W[i])*b[i] for i in range(n)])/z for b in Y] for a in Y]
 for a,b in product(range(3),repeat=2):
  orig=E([Y[a][i]*Y[b][i] for i in range(n)])
  tilt=E([W[i]*Y[a][i]*Y[b][i] for i in range(n)])-E([W[i]*Y[a][i] for i in range(n)])*E([W[i]*Y[b][i] for i in range(n)])/z
  ck(orig-tilt==R[a][b]);ck(R[a][b]**2<=R[a][a]*R[b][b])
  da=E([(1-W[i])*Y[a][i]**2 for i in range(n)]);db=E([(1-W[i])*Y[b][i]**2 for i in range(n)])
  ck(R[a][b]**2*z*z<=da*db)
# Reflection-compatible factorized deletion on a finite two-boundary bridge.
for _ in range(100):
 n=4;m=5
 ps=[F(rng.randint(1,7)) for _ in range(n)];ps=[x/sum(ps) for x in ps]
 rows=[]
 for j in range(n):
  a=[F(rng.randint(1,9)) for i in range(m)];rows.append([x/sum(a) for x in a])
 # W_B chosen as a square so square-root is exact rational
 B=[F(rng.randint(1,10),10) for j in range(n)]
 W=[[F(rng.randint(1,10),10) for i in range(m)] for j in range(n)]
 Fm=[[[F(rng.randint(-5,5)) for i in range(m)] for j in range(n)] for u in range(2)]
 w=[sum(p*x for p,x in zip(row,ww)) for row,ww in zip(rows,W)]
 z=sum(ps[j]*B[j]**2*w[j]**2 for j in range(n))
 for A in Fm:
  u=[sum(p*x for p,x in zip(rows[j],A[j])) for j in range(n)]
  ut=[B[j]*sum(p*x*v for p,x,v in zip(rows[j],A[j],W[j])) for j in range(n)]
  m0=[sum(p*x*v for p,x,v in zip(rows[j],A[j],W[j]))/w[j] for j in range(n)]
  norm=sum(ps[j]*ut[j]**2 for j in range(n))
  ck(norm==sum(ps[j]*B[j]**2*w[j]**2*m0[j]**2 for j in range(n)))
  ck(norm==sum(ps[j]*rows[j][i]*rows[j][l]*B[j]**2*W[j][i]*W[j][l]*A[j][i]*A[j][l] for j,i,l in product(range(n),range(m),range(m))))
  loss=sum(ps[j]*rows[j][i]*(1-B[j]*W[j][i])*A[j][i]**2 for j,i in product(range(n),range(m)))
  err=sum(ps[j]*(u[j]-ut[j])**2 for j in range(n))
  ck(err<=loss)
  n0=sum(ps[j]*u[j]**2 for j in range(n))
  # |norm0-norm| <= 2 sqrt(norm0*loss)+loss, verified without irrational arithmetic
  ck(max(F(0),abs(n0-norm)-loss)**2<=4*n0*loss)
print(f'PASS {checks} exact rational assertions')
