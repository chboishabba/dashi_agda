"""TG75 exact cyclic endpoint phase and purity identities; not a gap test."""
import sympy as S
from fractions import Fraction as Q
from itertools import product
import numpy as np
n=0
def check(v):
 global n
 assert v
 n+=1
# Sharp lower bound on the nonnegative square-root amplitudes.
a,b,z=S.symbols('a b z', nonnegative=True); x=z+a+b;y=z+b
v=[x,y,z];N=sum(t*t for t in v)
h=sum((v[i]-v[j])**2 for i,j in ((0,1),(0,2),(1,2)))/2
r=sum((v[i]**2-v[j]**2)**2 for i,j in ((0,1),(0,2),(1,2)))/2
check(all(k>=0 for k in S.Poly(2*r-h*N,a,b,z).coeffs()))
# Upper bound 3/2: difference of squares from the Fourier Parseval proof.
for i,j,k in product(range(9),repeat=3):
 if not i+j+k:continue
 v=[Q(i),Q(j),Q(k)];N=sum(t*t for t in v);p=[t*t/N for t in v]
 h=1-sum(v[t]*v[(t+1)%3] for t in range(3))/N
 r=(3*sum(t*t for t in p)-1)/2
 check(h/2<=r<=3*h/2)
 # Real Eisenstein representation of the phase on sqrt weight and on weight.
 # |a+b zeta|²=a²-ab+b².
 A,B=v[0]-v[2],v[1]-v[2]
 check((A*A-A*B+B*B)/N==h)
 A,B=p[0]-p[2],p[1]-p[2]
 check(A*A-A*B+B*B==r)
# Exact finite positive kernels: cycle affinity, full orbit average, signed derivative.
for seed in range(1,9):
 L=S.Matrix([[Q(1+(i+2*j+seed)%5) for j in range(3)] for i in range(2)])
 Z=sum(t*t for t in L); A=L*L.T/Z
 tr2=S.trace(A**2); tr3=S.trace(A**3)
 check(tr2**2<=tr3<=tr2)
 sums=[Q(0)]*4
 for xx in product(range(2),repeat=3):
  for yy in product(range(3),repeat=3):
   amps=[S.prod(L[xx[i],yy[(i+b)%3]] for i in range(3)) for b in range(3)]
   W=[t*t/Z**3 for t in amps]; total=sum(W)
   p=[t/total for t in W];h=1-sum(amps[i]*amps[(i+1)%3] for i in range(3))/sum(t*t for t in amps)
   rho=(3*sum(t*t for t in p)-1)/2
   sums[0]+=W[0];sums[1]+=amps[0]*amps[1]/Z**3;sums[2]+=W[0]*h;sums[3]+=W[0]*rho
 check(sums[0]==1);check(sums[1]==tr3);check(sums[2]==1-tr3);check(sums[2]/2<=sums[3]<=3*sums[2]/2)
 # Pair affinity directly on the same kernel.
 check(sum(L[i,j]*L[k,l]*L[i,l]*L[k,j] for i,k in product(range(2),repeat=2) for j,l in product(range(3),repeat=2))/Z**2==tr2)
# Exact normalized spectral response comparison, signed scores arbitrary.
for vals in product(range(1,5),repeat=3):
 p=[Q(v,sum(vals)) for v in vals];eps=1-max(p)
 for b in product(range(-2,3),repeat=3):
  m=sum(x*y for x,y in zip(p,b));spread=max(b)-min(b)
  d2=-2*sum(x*x*(y-m) for x,y in zip(p,b));d3=-3*sum(x**3*(y-m) for x,y in zip(p,b))
  j=p.index(max(p));A=sum(p[i]*abs(b[i]-b[j]) for i in range(3) if i!=j)
  check(abs(d3-Q(3,2)*d2)<=3*eps*A<=3*eps**2*spread)
# C3 projector differentiation exact rational vectors with normalized tangent.
U=S.Matrix([[0,1,0],[0,0,1],[1,0,0]]);P=S.eye(3)-(S.eye(3)+U+U**2)/3
for v in product(range(1,5),repeat=3):
 f=S.Matrix(v);N=f.dot(f)
 for b in product(range(-1,2),repeat=3):
  B=S.diag(*b);B=B-f.dot(B*f)/N*S.eye(3);fd=B*f/2
  check(3*fd.dot(P*f)==S.Rational(3,2)*(B*f).dot(P*f))
print(n,'controls PASS')
