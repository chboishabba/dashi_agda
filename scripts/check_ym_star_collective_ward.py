"""TG81: literal Wilson star incidence, adjacent mixed pairing, collective bridge bounds.
Exact finite controls; product Markov fixtures are not Wilson ensemble simulations.
"""
from fractions import Fraction as F
from itertools import product, combinations
import random

n=0
def ck(ok):
 global n
 assert ok
 n+=1

def mul(a,b):
 w,x,y,z=a; t,i,j,k=b
 return (w*t-x*i-y*j-z*k,w*i+x*t+y*k-z*j,w*j-x*k+y*t+z*i,w*k+x*j-y*i+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def word(*xs):
 q=(F(1),F(0),F(0),F(0))
 for x in xs:q=mul(q,x)
 return q
I=[tuple(F(i==j) for i in range(4)) for j in range(4)]
def q(v):
 d=sum(x*x for x in v);return ((1-d)/(1+d),*(2*x/(1+d) for x in v))
qs=[q(tuple(F(i,3) for i in v)) for v in product(range(-1,2),repeat=3)]
# Adjacent varied spatial links at the root, U V ... with one inverse.
for j in range(729):
 u,t,v,r=(qs[j%27],qs[j//27],qs[(7*j+3)%27],qs[(11*j+5)%27])
 x=word(u,t,inv(r),inv(v))[0]
 M=[-word(a,u,t,inv(r),inv(v),d)[0] for a,d in product(I[1:],repeat=2)]
 ck(sum(m*m for m in M)==2+x*x)
# Literal 4D stars on one common middle time slice. Each face touching an arm
# contains exactly two incident arms; distinct same-colour stars share no face.
for L in (4,5,6):
 N=(4,L,L,L)
 def shift(x,i,a=1):return tuple((v+(a if j==i else 0))%N[j] for j,v in enumerate(x))
 def face(x,i,j):return {(x,i),(shift(x,i),j),(shift(x,j),i),(x,j)}
 def incident(e):
  x,i=e
  return {(z,min(i,j),max(i,j)) for j in range(4) if j!=i for z in (x,shift(x,j,-1))}
 roots=[(1,*x) for x in product(range(L),repeat=3)]
 stars={}; owners={}
 for x in roots:
  arms={(x,i) for i in range(4)}|{(shift(x,i,-1),i) for i in range(4)}
  faces=set().union(*(incident(e) for e in arms))
  ck(len(arms)==8);ck(len(faces)==24);ck(sum(i!=0 for z,i,j in faces)==12)
  ck(all(len(arms&face(z,i,j))==2 for z,i,j in faces))
  stars[x]=faces
  for p in faces:owners.setdefault(p,set()).add(x)
 colors={}
 for x in roots:
  neigh=set().union(*(owners[p] for p in stars[x]))-{x}
  ck(len(neigh)<=72)
  colors[x]=next(c for c in range(73) if c not in {colors[y] for y in neigh if y in colors})
 ck(all(len({colors[x] for x in xs})==len(xs) for xs in owners.values()))
 ck(len({(x,i,j) for x in roots for i,j in combinations(range(1,4),2)})==3*L**3)
 # The assigned positive-positive plaquette belongs to its root's complete star.
 ck(all((x,i,j) in stars[x] for x in roots for i,j in combinations(range(1,4),2)))
 print('side',L,'colors',1+max(colors.values()))
# Exact independent-block conditional Gram estimate and centered cross terms.
rng=random.Random(369)
for rep in range(160):
 k=3; p=[F(rng.randint(1,8),10) for i in range(k)]
 w=[F(rng.randint(-4,4)) for i in range(k)];v=[F(rng.randint(-4,4)) for i in range(k)]
 mean=F(rng.randint(-7,7)); d=sum(a*b for a,b in zip(w,v))
 total=F(0); cross=F(0); single=F(0); hvar=F(0)
 for x in product((0,1),repeat=k):
  prob=F(1)
  for i in range(k):prob*=p[i] if x[i] else 1-p[i]
  H=[w[i]*(x[i]-p[i])/(p[i]*(1-p[i])) for i in range(k)]
  Y=[v[i]*(x[i]-p[i]) for i in range(k)]
  a=sum(H)*(mean+sum(Y))-d
  total+=prob*a*a
  cross+=prob*sum(H[i]*Y[j] for i in range(k) for j in range(k) if i!=j)**2
  single+=prob*(sum(H[i]*Y[i] for i in range(k))-d)**2
  hvar+=prob*sum(H)**2
 hv=[w[i]**2/(p[i]*(1-p[i])) for i in range(k)]
 yv=[v[i]**2*p[i]*(1-p[i]) for i in range(k)]
 ck(hvar==sum(hv))
 ck(cross==sum(hv[i]*yv[j]+w[i]*v[i]*w[j]*v[j] for i in range(k) for j in range(k) if i!=j))
 ck(total<=3*(mean*mean*hvar+single+cross))
# Stationary triple of three independent symmetric binary chains, with exact
# eigenfunctions. Conditional middle bridge is a product; endpoint-dependent
# probes centered against that actual bridge, not against independent marginals.
for rr in product((F(1,5),F(1,2),F(4,5)),repeat=3):
 states=list(product((-1,1),repeat=3)); k=3
 masks=states[1:]
 # mask +1 means character of that coordinate; first state all -1 = vacuum.
 eig=lambda m: __import__('functools').reduce(lambda a,b:a*b,(rr[i] for i in range(k) if m[i]==1),F(1))
 # To test nonconstant density, use nonuniform stationary two-state chains
 # in a separate fixture below. Here all characters squared are 1, but bridge
 # increments and conditional cancellation remain nontrivial.
 def K(x,y):
  out=F(1)
  for i in range(k):out*=(1+rr[i]*x[i]*y[i])/2
  return out
 for m in masks:
  f=lambda x:__import__('functools').reduce(lambda a,b:a*b,(x[i] for i in range(k) if m[i]==1),1)
  ck(all(sum(K(x,y)*f(y) for y in states)==eig(m)*f(x) for x in states))
  ck(sum(F(1,8)*K(x,y)*(f(x)-f(y))**2 for x,y in product(states,repeat=2))==2*(1-eig(m)))
# Nonuniform one-site Markov chains; tensor product of two sites with rational
# orthonormal eigenfunctions (stationary probabilities 1/5,4/5).
pi={0:F(1,5),1:F(4,5)};phi={0:F(2),1:F(-1,2)};states=list(product((0,1),repeat=2))
for r,s in product((F(1,10),F(1,2),F(9,10)),repeat=2):
 masks=list(product((0,1),repeat=2)); ps=[F(1,10),F(2,10),F(3,10),F(4,10)]
 def f(m,x):return (phi[x[0]] if m[0] else 1)*(phi[x[1]] if m[1] else 1)
 def K(x,y):return pi[y[0]]*pi[y[1]]*(1+r*phi[x[0]]*phi[y[0]])*(1+s*phi[x[1]]*phi[y[1]])
 def P(x):return pi[x[0]]*pi[x[1]]
 def rho(x):return sum(p*f(m,x)**2 for p,m in zip(ps,masks))
 B=lambda x:2*x[0]-3*x[1]; mR=sum(P(x)*rho(x)*B(x) for x in states)
 E=F(0); lin=F(0); quad=F(0); loss=F(0); l2=F(0); sup=F(0)
 varR=sum(P(x)*rho(x)*(B(x)-mR)**2 for x in states)
 extY=F(0); A2corr=F(0); crosscorr=F(0); extvar=F(0); Hcap=F(0); l2bound=F(0)
 for y,z in product(states,repeat=2):
  probs=[P(y)*K(y,x)*K(x,z) for x in states]; ext=sum(probs)
  means=[sum(p*x[i] for p,x in zip(probs,states))/ext for i in range(2)]
  mE=2*means[0]-3*means[1]; vE=4*means[0]*(1-means[0])+9*means[1]*(1-means[1])
  gamma=max(1/(m*(1-m)) for m in means); Hcap=max(Hcap,gamma)
  As=[]
  for x in states:
   h=(x[0]-means[0])/(means[0]*(1-means[0]))-2*(x[1]-means[1])/(means[1]*(1-means[1]))
   As.append(h*(B(x)-mR)-8)
  ck(sum(p*a for p,a in zip(probs,As))==0)
  sup=max(sup,*map(abs,As))
  ck(sum(p*a*a for p,a in zip(probs,As))/ext<=3*gamma*5*((mE-mR)**2+3*13))
  ck(sum(p*((B(x)-mE)**2-vE) for p,x in zip(probs,states))==0)
  ck(sum(p*((B(x)-mE)**2-vE)**2 for p,x in zip(probs,states))/ext<=3*13**2)
  for x,p,a in zip(states,probs,As):
   for m,w in zip(masks,ps):
    g=f(m,x)-f(m,y); k0=p*w
    E+=k0*f(m,x)**2*a;lin+=k0*2*f(m,y)*g*a;quad+=k0*g*g*a;loss+=k0*g*g;l2+=k0*f(m,y)**2*a*a
    extY+=k0*f(m,y)**2*(mE-mR)**2
    A2corr+=k0*f(m,x)**2*((B(x)-mE)**2-vE)
    crosscorr+=k0*f(m,x)**2*2*(mE-mR)*(B(x)-mE)
    extvar+=k0*f(m,x)**2*((mE-mR)**2+vE)
 ck(extY<=2*varR+2*100*loss)
 ck(l2<=3*Hcap*5*(extY+3*13))
 ck(varR==extvar+A2corr+crosscorr)
 ck(E==lin+quad);ck(lin*lin<=4*loss*l2);ck(abs(quad)<=sup*loss)
 ck(loss==2*sum(p*(1-(r if m[0] else 1)*(s if m[1] else 1)) for m,p in zip(masks,ps)))
# Short loss never requires inverse powers; long loss has a dimension-free bound.
for a,b,c in product(range(1,13),repeat=3):
 r=[F(1),F(a,13),F(b,13),F(c,13)]
 for T in (2,4,8):
  Z=sum(x**T for x in r);p=[x**T/Z for x in r];Q=sum(x*x for x in p);eps=1-p[0]
  eta=sum(p[i]*(1-r[i]) for i in range(1,4));L=sum(p[i]**2*(1-r[i]) for i in range(1,4))
  ck(0<=eta<=eps);ck(0<=L<=eps*(1-eps)/T);ck(L<=eps**2)
print(n,'exact checks PASS')
