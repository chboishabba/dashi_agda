from itertools import combinations, product
from fractions import Fraction as F
import sympy as s
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
# Exact noncommuting stationary models: weighted L2 order.
for masses in [(1,2,3,4),(2,5,1,3),(3,3,2,1)]:
 W=s.diag(*masses); I=s.eye(4)
 def proj(parts):
  return s.Matrix(4,4,lambda i,j: next((s.Rational(masses[j],sum(masses[k] for k in p)) for p in parts if i in p and j in p),0))
 E=proj(((0,1),(2,3))); D=proj(((0,2),(1,3))); K=(E+D)/2; P=(I+2*K+E)/4
 def psd(A):
  ck(W*A==(W*A).T)
  for k in range(1,5):
   for ix in combinations(range(4),k): ck((W*A).extract(ix,ix).det()>=0)
 ck(P*K!=K*P); psd(P); psd(2*(I-P)-(I-K))
 for n,j in product((1,2,4,8),(1,2,3,5)):
  B=I-K**j; T=P**n; C=T*K**j-K**j*T
  psd(s.Rational(2*j,2*n+1)*I-T*B**2*T)
  psd(s.Rational(8*j,2*n+1)*I+C*C) # C adjoint=-C
  psd(s.Rational(2*j,2*n+1)*I-T*B*T)
# Exact finite path, positive nonuniform symmetric transfer, original shared partition.
# For six slices use separator (0,3); halves contain (1,2) and (5,4).
for entries in [(2,1,3),(4,2,1),(5,3,7)]:
 a,b,d=entries; T=[[a,b],[b,d]]
 rows=[]
 for x in product(range(2),repeat=6):
  w=1
  for i in range(6): w*=T[x[i]][x[(i+1)%6]]
  rows.append((x,F(w)))
 Z=sum(w for x,w in rows); rows=[(x,w/Z) for x,w in rows]
 xs=[x for x,w in rows]; ws=[w for x,w in rows]
 def E(f,keep):
  mass={}; val={}
  for x,w,z in zip(xs,ws,f):
   k=tuple(x[i] for i in keep); mass[k]=mass.get(k,0)+w; val[k]=val.get(k,0)+w*z
  return [val[tuple(x[i] for i in keep)]/mass[tuple(x[i] for i in keep)] for x in xs]
 def pair(f,g):return sum(w*u*v for w,u,v in zip(ws,f,g))
 S=(0,3); L=(0,2,3,4,5); R=(0,1,2,3,4)
 for u,v in [(1,2),(-2,1),(3,-4)]:
  f=[F(u*x[1]+v*x[2]) for x in xs]; g=[F(u*x[5]+v*x[4]) for x in xs]
  # Any sweep of internal colour/readout projections retains S.
  ef=E(f,L); eg=E(g,R)
  ck(E(ef,S)==E(f,S)); ck(E(eg,S)==E(g,S))
  ck(E(E(f,L),S)==E(E(f,S),L))
  ck(pair(f,g)==pair(ef,eg)==pair(E(f,S),E(g,S)))
  ck(pair([x-y for x,y in zip(f,ef)],g)==0)
  for q in [F(1,4),F(1,2),F(3,4)]:
   # Signed two-channel Gram retains exactly common normalization.
   f2=[F(x[1]-x[2]) for x in xs]; g2=[F(x[5]-x[4]) for x in xs]
   ck((1-q)**2*pair(f,g)-q*pair(f2,g2)==(1-q)**2*pair(ef,eg)-q*pair(E(f2,L),E(g2,R)))
   # Nested separator Gram split on the same common path law (not necessarily a physical reflection separator at every level).
   R0=(0,); m=E(f,S); l=E(f,R0); m2=E(f2,S); l2=E(f2,R0)
   diff=lambda a,b:[x-y for x,y in zip(a,b)]
   ck(pair(m,m)-pair(l,l)==pair(diff(m,l),diff(m,l)))
   ck((1-q)**2*(pair(m,m)-pair(l,l))-q*(pair(m2,m2)-pair(l2,l2))==(1-q)**2*pair(diff(m,l),diff(m,l))-q*pair(diff(m2,l2),diff(m2,l2)))
print('PASS',checks,'exact assertions')
