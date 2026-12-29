from itertools import product, combinations, permutations
from collections import Counter
from random import Random
from fractions import Fraction as F
from hashlib import sha1
import sympy as sp

# Literal first-Tits 27 x 45 support, not a dimension-only matrix.
labels=[(b,i,j) for b in range(3) for i in range(3) for j in range(3)]
idx={x:i for i,x in enumerate(labels)}
triples=[[(b,i,p[i]) for i in range(3)] for b in range(3) for p in permutations(range(3))]
triples += [[(0,i,j),(1,j,k),(2,k,i)] for i,j,k in product(range(3),repeat=3)]
H=sp.zeros(27,45)
for j,t in enumerate(triples):
 for v in t:H[idx[v],j]=1
G=H*H.T; J=sp.ones(27)/27; I=sp.eye(27)
P6=(G-15*J)/6; P0=I-J-P6; Q=J/15+P6/6
assert G*Q==I-P0 and Q*G==I-P0 and H.T*P0==sp.zeros(45,27)
for a,b in product([J,P6,P0],repeat=2):assert a*b==(a if a==b else sp.zeros(27))
assert P0.trace()==6 and P6.trace()==20
rng=Random(64)
for _ in range(100):
 x=sp.Matrix([rng.randrange(-5,6) for i in range(27)])
 d=(I-P0)*x; r=H.T*x
 assert 6*d.dot(d)<=r.dot(r)<=15*d.dot(d)
 assert x-Q*H*r==P0*x
print('cubic: 9 projector products, 3 inverse/annihilation identities, 100 residual controls')

# Selected chart D, D^T residue words and exact Fourier exponent recursion.
D=sp.Matrix([[1,1],[-1,2]]); DT=D.T
v=sp.Matrix([1,0]); ds=(-1,0,1)
def words(A,n):
 if not n:return [sp.zeros(2,1)]
 return [d*v+A*z for d in ds for z in words(A,n-1)]
# Sparse integer polynomials in a formal root of unity, no floating arithmetic.
# This checks the entire impulse matrix (so every signal by linearity).
count=0
for n in range(1,6):
 xs=words(D,n); ys=words(DT,n); M=3**n
 L=(D**n).inv()*M; L0=(D**(n-1)).inv()*M
 assert all(a.q==1 for a in L) and all(a.q==1 for a in L0)
 smallx=words(D,n-1); smally=words(DT,n-1)
 assert len(xs)==len(ys)==M
 # character representatives unique via exact dual congruence
 assert len({tuple(int(a)%M for a in L.T*y) for y in ys})==M
 for y0 in smally:
  for t in ds:
   y=y0+(DT**(n-1))*(t*v)
   for d in ds:
    phase=int(y.dot(L*(d*v)))%M
    for z in smallx:
     actual=int(y.dot(L*(d*v+D*z)))%M
     predicted=(phase+int(y0.dot(L0*z)))%M
     assert actual==predicted; count+=1
print('Fourier exact character matrix entries',count)

# F2^k component projection closure, treating actual component sets as oracle only in checker.
def span(g):
 S={0}
 for x in g:S|={y^x for y in S}
 return frozenset(S)
def add(A,B):return {a^b for a in A for b in B}
def project(x,U):return min(x^u for u in U)
counts=Counter()
for _ in range(800):
 k=rng.randrange(2,7); N=1<<k
 sets=[]
 for j in range(rng.randrange(1,8)):
  V=sorted(span(rng.sample(range(1,N),rng.randrange(1,min(k,4)+1))))
  sets.append({0,*rng.sample(V,rng.randrange(1,len(V)+1))})
 exact={0}
 for A in sets:exact=add(exact,A)
 U=frozenset({0}); left=list(sets)
 while True:
  hs=[span(project(x,U) for x in A) for A in left]
  small=next((i for i,h in enumerate(hs) if len(h)<=2),None)
  if small is not None:
   U=span(set(U)|set(hs[small]));left.pop(small);counts['single']+=1;continue
  pair=next(((i,j) for i,j in combinations(range(len(left)),2) if len(hs[i])==4 and hs[i]==hs[j]),None)
  if pair is None:break
  i,j=pair; U=span(set(U)|set(hs[i]));left.pop(j);left.pop(i);counts['pair']+=1
 reduced={0}
 for A in left:reduced=add(reduced,{project(x,U) for x in A})
 assert add(U,reduced)==exact
 counts['cases']+=1;counts['full']+=not left
# Different planes are not enough: 3+3 sets may miss elements of rank 3.
A={0,1,2}; B={0,1,4};assert len(add(A,B))==7 and len(span(A|B))==8
print('component quotient',dict(counts),'different-plane negative control PASS')

# Atomic energy squared telescope for ordered energy losses, exact rational cap.
for _ in range(500):
 es=sorted([F(rng.randrange(101),10) for _ in range(9)],reverse=True)
 caps=[]
 for l,r in zip(es,es[1:]):
  j=l-r; U=r*F(rng.randrange(11),10); M=j/2 # nu=1
  caps.append(4*M*(l+r-2*U)/2)
 assert sum(caps)<=es[0]**2-es[-1]**2
print('energy atomic budget',500)
