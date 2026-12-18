#!/usr/bin/env python3
"""Literal original 4D periodic SU2 Wilson polynomial -> rational moment.

At side L, enumerates 4L^4 independent positive-link unit-quaternion
variables and 6L^4 original positive-plane plaquette words, with
quaternion inverses represented by conjugates on the unit sphere.
Integrates arbitrary coordinate polynomials by Pochhammer moments,
linkwise. No numerical quadrature or invented Haar authority. High
Taylor orders may be exponentially expensive; use incidence/sparse
certificates for those. Does not claim Agda kernel acceptance.
Attribution: Wilson/Balaban, Pizzetti/Folland, original DASHI bonds.
"""
from fractions import Fraction as Q
from itertools import product,combinations
from functools import lru_cache
from math import prod
import argparse

@lru_cache(None)
def poch(a,n):
 p=Q(1)
 for j in range(n):p*=a+j
 return p

def moment(e):
 if any(n%2 for n in e):return Q(0)
 a=[n//2 for n in e]
 return prod(poch(Q(1,2),z) for z in a)/poch(Q(2),sum(a))

class PolynomialRing:
 def __init__(self,n):
  self.n=n;self.zero=(0,)*(4*n)
 def constant(self,c):return {self.zero:Q(c)} if c else {}
 def variable(self,link,component):
  e=list(self.zero);e[4*link+component]=1
  return {tuple(e):Q(1)}
 def add(self,A,B):
  out=A.copy()
  for e,c in B.items():out[e]=out.get(e,Q(0))+c
  return {e:c for e,c in out.items() if c}
 def neg(self,A):return {e:-c for e,c in A.items()}
 def sub(self,A,B):return self.add(A,self.neg(B))
 def mul(self,A,B):
  if len(A)>len(B):A,B=B,A
  out={}
  for e,c in A.items():
   for f,d in B.items():
    g=tuple(x+y for x,y in zip(e,f))
    out[g]=out.get(g,Q(0))+c*d
  return {e:c for e,c in out.items() if c}
 def integral(self,A):
  result=Q(0)
  for e,c in A.items():
   v=c
   for j in range(self.n):
    v*=moment(e[4*j:4*j+4])
    if not v:break
   result+=v
  return result
 def quat(self,a,b):
  m=self.mul;add=self.add;sub=self.sub
  p,q,r,s=a;t,u,v,w=b
  return (sub(sub(sub(m(p,t),m(q,u)),m(r,v)),m(s,w)),
          sub(add(add(m(p,u),m(q,t)),m(r,w)),m(s,v)),
          add(sub(add(m(p,v),m(r,t)),m(q,w)),m(s,u)),
          add(sub(add(m(p,w),m(s,t)),m(r,u)),m(q,v)))
 def conj(self,q):return (q[0],self.neg(q[1]),self.neg(q[2]),self.neg(q[3]))

def original_chart(shape):
 assert len(shape)==4 and min(shape)>=1
 sites=list(product(*(range(L) for L in shape)))
 ids={(x,a):i for i,(x,a) in enumerate(
      (x,a) for x in sites for a in range(4))}
 ring=PolynomialRing(len(ids))
 def step(x,a):
  y=list(x);y[a]=(y[a]+1)%shape[a]
  return tuple(y)
 def link(x,a):
  k=ids[(x,a)]
  return tuple(ring.variable(k,c) for c in range(4))
 def trace(x,a,b):
  # Native positive-oriented plaquette U_a(x) U_b(x+ea)
  # U_a(x+eb)^-1 U_b(x)^-1; conjugate = inverse on S3.
  p=ring.quat(link(x,a),link(step(x,a),b))
  p=ring.quat(p,ring.conj(link(step(x,b),a)))
  p=ring.quat(p,ring.conj(link(x,b)))
  return p[0]
 return ring,sites,trace

def original_source(L):
 ring,sites,trace=original_chart((L,)*4)
 D=ring.constant(6*L**4)
 for x in sites:
  for a,b in combinations(range(4),2):
   D=ring.sub(D,trace(x,a,b))
 return ring,D

def run(L,order):
 ring,D=original_source(L)
 print(f"side={L}, links={ring.n}, plaquettes={6*L**4}, "
       f"deficit_monomials={len(D)}")
 poly=ring.constant(1)
 for k in range(order+1):
  value=ring.integral(poly)
  print(f"k={k} terms={len(poly)} exact_H[D^k]={value}")
  if L==1 and k<=2:
   assert value==(Q(1),Q(9,2),Q(187,8))[k]
  if L>=2 and k<=1:
   assert value==(Q(1),Q(6*L**4))[k]
  if k<order:poly=ring.mul(poly,D)
 print("ORIGINAL_PERIODIC_WILSON_CYLINDER_COMPILER_PASS")

# Direct original finite P.408 evaluation (SU2 fundamental, rational inputs).
# The positive local polynomial is not a replacement continuum action.

def scaled(A,c):
 return {e:c*v for e,v in A.items() if c*v}

def local_tail(beta,N):
 # e^(-x) sum_{k>N} x^k/k! <= x^(N+1)/(N+1)! for 0<=x<=2 beta.
 from math import factorial
 if beta<0 or N<0:raise ValueError('nonnegative beta and degree required')
 return min(Q(1),(2*beta)**(N+1)/factorial(N+1))

def truncation_radius(beta,N,P,B):
 # Normalized measure error; no lower partition bound in the denominator.
 return 2*B*min(Q(1),P*local_tail(beta,N))

def choose_degree(beta,P,B,tolerance):
 if beta<0 or P<1 or B<=0 or tolerance<=0:raise ValueError('invalid budget')
 N=0
 while truncation_radius(beta,N,P,B)>tolerance:N+=1
 return N

class ContractionLimit(Exception):pass

class Work:
 def __init__(self,pairs,terms):
  if pairs<1 or terms<1:raise ValueError('positive resource limits required')
  self.limit=pairs;self.terms=terms;self.used=0
 def mul(self,ring,A,B):
  count=len(A)*len(B)
  # Conservative BEFORE allocation. No dropping of small/signed terms.
  if count>self.terms or self.used+count>self.limit:
   raise ContractionLimit('exact product exceeds term/work limit')
  self.used+=count
  return ring.mul(A,B)
 def check(self,A):
  if len(A)>self.terms:raise ContractionLimit('exact sum exceeds term limit')
  return A

def local_factor(ring,x,beta,N,work):
 # p_N(beta*(1+x)), x=ReTr(U_p)/2.  Constant e^(-2 beta) cancels.
 A=ring.constant(1);term=A
 y=scaled(ring.add(ring.constant(1),x),beta)
 for j in range(1,N+1):
  term=scaled(work.mul(ring,term,y),Q(1,j))
  A=work.check(ring.add(A,term))
 return A

def support(A):
 return frozenset(i//4 for e in A for i,v in enumerate(e) if v)

def haar_eliminate(A,link):
 # Original all-degree Pochhammer Haar moment, not sampled link values.
 j=4*link;out={}
 for e,c in A.items():
  m=moment(e[j:j+4])
  if m:
   f=e[:j]+(0,0,0,0)+e[j+4:]
   out[f]=out.get(f,Q(0))+c*m
 return {e:c for e,c in out.items() if c}

def contract(ring,polynomials,work):
 # Exact variable elimination: integrate a link only after ALL incident
 # factors (including the signed observable) have entered its bucket.
 factors=[(support(A),A) for A in polynomials]
 scalar=Q(1)
 while factors:
  if any(not A for _,A in factors):return Q(0)
  remaining=[]
  for S,A in factors:
   if S:remaining.append((S,A))
   else:scalar*=A[ring.zero]
  factors=remaining
  if not factors:break
  active=set().union(*(S for S,_ in factors))
  def cost(i):
   bucket=[(S,A) for S,A in factors if i in S]
   return (len(set().union(*(S for S,_ in bucket))),sum(len(A) for _,A in bucket),i)
  i=min(active,key=cost)
  bucket=sorted((A for S,A in factors if i in S),key=len)
  factors=[(S,A) for S,A in factors if i not in S]
  A=bucket[0]
  for C in bucket[1:]:A=work.mul(ring,A,C)
  A=work.check(haar_eliminate(A,i))
  factors.append((support(A),A))
 return scalar

def direct_decrement(shape,beta,gap,shift,n,tolerance,degree,work,link_limit):
 # One actual spatial-plaquette word, with its translated difference.
 # Time is axis 0. No spatial aliasing; both placements before the midpoint.
 if len(shape)!=4 or min(shape)<2 or gap<1 or shift<1 or n<0:
  raise ValueError('nonaliased positive 4D shape/placement required')
 t=gap+n*shift
 if 2*(t+shift)>=shape[0]:raise ValueError('opposite temporal arc too short')
 if beta<0 or tolerance<=0 or (degree is not None and degree<0):
  raise ValueError('invalid coupling or error budget')
 P=6*prod(shape);B=Q(2)
 N=choose_degree(beta,P,B,tolerance) if degree is None else degree
 info={'shape':shape,'beta':str(beta),'n':n,'gap_steps':gap,'shift_steps':shift,
       'plaquettes':P,'degree':N,'per_link_action_degree_bound':6*N,
       'truncation_radius':str(truncation_radius(beta,N,P,B))}
 try:
  if 4*prod(shape)>link_limit:raise ContractionLimit('literal link inventory exceeds limit')
  ring,sites,trace=original_chart(shape)
  F=trace((0,0,0,0),1,2)
  G=trace((t,0,0,0),1,2);G1=trace((t+shift,0,0,0),1,2)
  # Adjacent placements subtracted before any absolute bound or normalization.
  M=work.mul(ring,F,ring.sub(G,G1))
  factors=[]
  if N and beta:
   for x in sites:
    for a,b in combinations(range(4),2):
     factors.append(local_factor(ring,trace(x,a,b),beta,N,work))
  Z=contract(ring,factors,work)
  if Z<=0:raise ArithmeticError('positive polynomial partition violated')
  numerator=contract(ring,factors+[M],work)
  value=numerator/Z;radius=truncation_radius(beta,N,P,B)
  info.update(status='enclosed',polynomial_partition=str(Z),signed_numerator=str(numerator),
              polynomial_decrement=str(value),lower=str(max(-B,value-radius)),
              upper=str(min(B,value+radius)),requested_tolerance_met=radius<=tolerance)
 except ContractionLimit as e:
  info.update(status='resource_limit',reason=str(e))
 info['pair_products']=work.used
 return info

if __name__=="__main__":
 parser=argparse.ArgumentParser()
 parser.add_argument("--side",type=int,default=1)
 parser.add_argument("--order",type=int,default=2)
 parser.add_argument("--p408",action="store_true")
 parser.add_argument("--shape",nargs=4,type=int,default=[6,2,2,2])
 parser.add_argument("--beta",type=Q,default=Q(0))
 parser.add_argument("--gap",type=int,default=1)
 parser.add_argument("--shift",type=int,default=1)
 parser.add_argument("--n",type=int,default=0)
 parser.add_argument("--tolerance",type=Q,default=Q(1,1000))
 parser.add_argument("--degree",type=int)
 parser.add_argument("--work-limit",type=int,default=500000)
 parser.add_argument("--term-limit",type=int,default=20000)
 parser.add_argument("--link-limit",type=int,default=1024)
 args=parser.parse_args()
 if args.p408:
  import json
  result=direct_decrement(args.shape,args.beta,args.gap,args.shift,args.n,
                          args.tolerance,args.degree,Work(args.work_limit,args.term_limit),args.link_limit)
  print(json.dumps(result,sort_keys=True))
  if result["status"]!="enclosed":raise SystemExit(2)
 else:run(args.side,args.order)
