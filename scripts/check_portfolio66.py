from itertools import combinations, permutations, product
from fractions import Fraction as F
from random import Random
from math import sqrt
rng=Random(66)
# literal first-Tits incidence: 18 determinants, 27 cyclic traces
cols=[tuple(9*b+3*i+p[i] for i in range(3)) for b in range(3) for p in permutations(range(3))]
cols += [(3*i+j,9+3*j+k,18+3*k+i) for i,j,k in product(range(3),repeat=3)]
H=[[int(i in c) for c in cols] for i in range(27)]
G=[[sum(a*b for a,b in zip(H[i],H[j])) for j in range(27)] for i in range(27)]
# QH=(5 G H - 7)/180, since JH=1/9
R=[[5*sum(G[i][j] for j in c)-7 for c in cols] for i in range(27)]
assert all(sum(x*x for x in row)*135==17*180**2 for row in R)
N=100003
wrap=lambda v:(v+N//2)%N-N//2
for _ in range(500):
 a,b,c=[[rng.randrange(N) for _ in range(3)] for j in range(3)]
 b[2]=sum(a)-b[0]-b[1];c[2]=sum(a)-c[0]-c[1]
 x=[a[i]-b[j] for i,j in product(range(3),repeat=2)]+[b[j]-c[k] for j,k in product(range(3),repeat=2)]+[c[k]-a[i] for k,i in product(range(3),repeat=2)]
 x=[(v+rng.randrange(-3,4))%N for v in x]
 r=[wrap(sum(x[i] for i in c)) for c in cols];eps=max(map(abs,r))
 assert 90*eps<N
 delta=[sum(a*b for a,b in zip(row,r)) for row in R]
 assert all(sum(delta[i] for i in c)==180*v for c,v in zip(cols,r))
 assert 6*sum(d*d for d in delta)<=180**2*sum(v*v for v in r)
 assert all(3*d*d<=17*(180*eps)**2 for d in delta)
 assert all(sum(180*x[i]-delta[i] for i in c)%(180*N)==0 for c in cols)
print('circle projection',500)
# Z[zeta_(3^m)] with basis 1,z,...,z^(L-1) over Z[omega], L=3^(m-1)
# exact monomial phase action, independent reduction using cyclotomic relation X^(2L)+X^L+1

def wmul(a,b,k):
 for _ in range(k%3):a,b=-b,a-b
 return a,b

def shift(v,q):
 L=len(v);out=[(0,0)]*L
 for j,(a,b) in enumerate(v):
  k,t=divmod(j+q,L);out[t]=wmul(a,b,k)
 return out

def direct(v,q):
 L=len(v);out=[0]*(2*L)
 for j,(a,b) in enumerate(v):
  for e,coef in ((j+q,a),(j+L+q,b)):
   e%=3*L
   if e>=2*L:out[e-2*L]-=coef;out[e-L]-=coef
   else:out[e]+=coef
 return list(zip(out[:L],out[L:]))
count=0
for m in range(1,6):
 L=3**(m-1)
 for _ in range(100):
  v=[(rng.randrange(-5,6),rng.randrange(-5,6)) for j in range(L)];p=rng.randrange(-9*L,9*L);q=rng.randrange(-9*L,9*L)
  assert shift(v,q)==direct(v,q)
  assert shift(shift(v,p),q)==shift(v,p+q)
  assert shift(shift(v,q),-q)==v
  count+=3
print('cyclotomic exact phase operations',count)
# independent representative saturation, with sharp identical-simplex countercontrols

def span(xs):
 s={0}
 for x in xs:s|={y^x for y in s}
 return s

def basis(xs):
 b=[];s={0}
 for x in xs:
  if x not in s:b.append(x);s|={y^x for y in s}
 return b

def sumset(sets):
 s={0}
 for T in sets:s={a^b for a in s for b in T}
 return s
cnt=0
for r in range(1,9):
 B=[1<<i for i in range(r)]
 assert (2**r-1) not in sumset([{0,*B}]*(r-1))
 assert len(sumset([{0,*B}]*r))==2**r
 for _ in range(80):
  S=[{0,*basis(rng.sample(range(1,2**r),2**r-1))} for j in range(r)]
  chosen=[]
  for T in S:chosen.append(next(v for v in T if v not in span(chosen)))
  assert len(span(chosen))==2**r and len(sumset(S))==2**r
  cnt+=1
print('common span saturation',cnt,'sharpness',16)
# heterogeneous certificate: choose independent vectors from distinct supplied bases
cnt=admit=0
for _ in range(600):
 k=rng.randrange(1,5);m=rng.randrange(1,6)
 S=[{0,*rng.sample(range(1,2**k),rng.randrange(1,2**k))} for j in range(m)]
 B=[basis(sorted(span(T),reverse=True)) for T in S]
 V=span(v for T in B for v in T);r=len(V).bit_length()-1
 possible=False
 for ids in combinations(range(m),r):
  if any(len(span(vs))==2**r for vs in product(*(B[i] for i in ids))):possible=True;break
 R0=sumset(S)
 assert R0<=V
 if possible:assert R0==V;admit+=1
 cnt+=1
print('heterogeneous span certificates',cnt,'admitted',admit)
# full energy square bookkeeping and signed imbalance conditional Jensen
cnt=0
for _ in range(500):
 e=sorted([F(rng.randrange(1,100),7) for i in range(7)],reverse=True)
 h=[];f=[];mass=[];energy=F(0);actual=F(0)
 for l,r in zip(e,e[1:]):
  m=l-r;v=(l+r)/2;u=r*F(rng.randrange(11),10)
  energy+=m*v;actual+=m*u;mass.append(m);h.append(v-u);f.append(F(rng.randrange(11),10))
 H0=sum(w*x for w,x in zip(mass,h));G0=sum(w*x*(2*y-1) for w,x,y in zip(mass,h,f));J0=sum(w*x*(2*y-1)**2 for w,x,y in zip(mass,h,f))
 assert energy==(e[0]**2-e[-1]**2)/2 and H0==energy-actual
 assert 4*sum(w*x*y*(1-y) for w,x,y in zip(mass,h,f))==H0-J0
 assert G0*G0<=H0*J0
 cnt+=1
print('energy signed budgets',cnt)
