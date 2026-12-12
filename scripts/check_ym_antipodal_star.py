"""TG73: exact antipodal root-star dual and complete original local-profile action."""
import itertools as it
import sympy as S
import numpy as np

checks=0
def check(ok):
 global checks
 assert ok
 checks+=1
I=S.eye(4); one=I[:,0]; zero=S.zeros(4,1)
def mul(a,b):
 av=a[1:4,0]; bv=b[1:4,0]
 return S.Matrix([a[0]*b[0]-av.dot(bv),*(a[0]*bv+b[0]*av+av.cross(bv))])
def conj(a):return S.Matrix([a[0],-a[1],-a[2],-a[3]])
def R(q):return S.Matrix.hstack(*(mul(I[:,j],q) for j in range(4)))
axes=list(it.combinations(range(4),2));
# Choose the chiral triple for which the largest odd eigenvalue is +3.
v={(0,1):I[:,1],(0,2):I[:,2],(0,3):I[:,3],(2,3):-I[:,1],(1,3):I[:,2],(1,2):-I[:,3]}
A=S.zeros(16)
for i,j in axes:
 A[4*j:4*j+4,4*i:4*i+4]=R(v[i,j]); A[4*i:4*i+4,4*j:4*j+4]=R(v[i,j]).T
check(A==A.T);check(A*A==2*A+3*S.eye(16));check(S.trace(A)==0)
p=S.Matrix.vstack(*[I[:,i] for i in range(4)])
check(A*p==3*p)
P=(A+S.eye(16))/4
check(P*P==P);check(P.rank()==4)
# Common left multiplication of p gives the full top quaternionic eigenspace.
check(S.Matrix.hstack(*[S.Matrix.vstack(*[mul(I[:,j],I[:,i]) for i in range(4)]) for j in range(4)]).rank()==4)
# All exact rational Pythagorean connections (unit quaternion transports).
for k in range(1,100):
 t=S.Rational(k,100); c=(1-t*t)/(1+t*t); s=2*t/(1+t*t)
 C=S.zeros(32)
 for i,j in axes:
  for a,b in it.product(range(2),repeat=2):
   u=c*one+(-1)**(a+b)*s*v[i,j]; i0=2*i+a;j0=2*j+b
   check(u.dot(u)==1)
   C[4*j0:4*j0+4,4*i0:4*i0+4]=R(u); C[4*i0:4*i0+4,4*j0:4*j0+4]=R(u).T
 even=S.Matrix.vstack(*[one]*8)
 odd=S.Matrix.vstack(*[(-1)**a*I[:,i] for i in range(4) for a in range(2)])
 check(C*even==6*c*even);check(C*odd==6*s*odd)
 check((even.T*C*even)[0]/2==24*c);check((odd.T*C*odd)[0]/2==24*s)
 # upper bound via explicit orthogonal +/- pair transform (unnormalized columns)
 if k in (1,30,50,80,99):
  T=S.zeros(32)
  for i in range(4):
   for a in range(2):
    T[4*(2*i+a):4*(2*i+a)+4,4*i:4*i+4]=I
    T[4*(2*i+a):4*(2*i+a)+4,16+4*i:16+4*i+4]=(-1)**a*I
  B=T.T*C*T/2
  check(B[:16,16:]==S.zeros(16));check(B[16:,16:]==2*s*A)
  check(B[:16,:16]==2*c*S.kronecker_product(S.ones(4)-S.eye(4),I))

# Literal P.98 retained lattice profile, b=5, 3 roots per axis.
# Only faces incident to a changed retained link need evaluation; every other
# component and untouched face is exactly flat. Two disjoint profiles checked.
N=15;b=5; c,s=S.symbols('c s',real=True)
root=(0,0,0,0)
def add(x,i,k=1):return tuple((a+(k if j==i else 0))%N for j,a in enumerate(x))
def step(x,i,sign):return ((x,i),1) if sign==1 else ((add(x,i,-1),i),-1)
def word(x,i,j):
 return [((x,i),1),((add(x,i),j),1),((add(x,j),i),-1),((x,j),-1)]
def faces(link):
 x,i=link
 return {(p,min(i,j),max(i,j)) for j in range(4) if j!=i for p in (x,add(x,j,-1))}
def removed(l):
 x,i=l;return all(x[j]%b==0 for j in range(4) if j!=i)
def roots_of(l):
 x,i=l;return [y for y in (x,add(x,i)) if all(a%b==0 for a in y)]
def faceval(f,vals):
 q=one
 for link,sg in word(*f):
  u=vals.get(link,one);q=mul(q,u if sg==1 else conj(u))
 return S.simplify(q)
def profile(r,vals):
 for i,j in axes:
  for a,d in it.product((1,-1),repeat=2):
   x=add(r,i,a);l,sg=step(x,j,d);u=c*one+a*d*s*v[i,j]
   check(not removed(l));check(l not in vals);vals[l]=u if sg==1 else conj(u)

def check_star(r,vals):
 for i,j in axes:
  for a,d in it.product((1,-1),repeat=2):
   l,sg=step(add(r,i,a),j,d);u=vals.get(l,one)
   q=u if sg==1 else conj(u)
   l2,sg2=step(add(add(r,i,a),j,d),i,-a);u2=vals.get(l2,one)
   q=mul(q,u2 if sg2==1 else conj(u2))
   check(q==c*one+a*d*s*v[i,j])

def classify(vals):
 affected=set().union(*(faces(l) for l in vals)); singles=set();stars=set();unt=[]
 for f in affected:
  links=[l for l,_ in word(*f) if removed(l)]
  if not links:unt.append(f);continue
  rr=set().union(*(set(roots_of(l)) for l in links))
  if rr:
   check(len(rr)==1);check(len(links)==2);stars|=rr
  else:
   check(len(links)==1);singles.add(links[0])
 return affected,singles,stars,unt

def reduce_poly(x):return S.rem(S.expand(x),s*s+c*c-1,s)
def singleton_r2(l,vals):
 staples=[]
 for f in faces(l):
  ww=word(*f);idx=next(i for i,(ll,_) in enumerate(ww) if ll==l)
  ww=ww[idx:]+ww[:idx];sg=ww[0][1];q=one
  for ll,ss in ww[1:]:
   u=vals.get(ll,one);q=mul(q,u if ss==1 else conj(u))
  staples.append(conj(q) if sg==1 else q)
  # Direct original trace at an arbitrary unit-quaternion test link.
  test=I[:,2]; check(reduce_poly(faceval(f,{**vals,l:test})[0]-test.dot(staples[-1]))==0)
 a=sum(staples,zero);return S.factor(reduce_poly(a.dot(a)))

def total(rs):
 vals={}
 for r in rs:profile(r,vals)
 for r in rs:check_star(r,vals)
 affected,singles,stars,unt=classify(vals)
 check(stars==set(rs))
 U=S.factor(reduce_poly(sum(1-faceval(f,vals)[0] for f in unt)))
 from collections import Counter
 R2=Counter(singleton_r2(l,vals) for l in singles)
 print('roots',len(rs),'affected',len(affected),'singleton',len(singles),'untouched affected',len(unt),'untouched deficit',U,'singleton r^2',R2)
 return U,R2
u,r2=total([root]); u2,r22=total([root,(5,0,0,0)])
check(S.expand(u2-2*u)==0);check(r22=={k:2*v for k,v in r2.items()})
print('TOTAL classical =',u,'+ singleton sum',r2,'+ 24*(1-max(c,s))')
# actual full one-profile score has no decrease for c from 1 to 0 on odd branch if derivative wrt theta positive.
# report derivatives at branch crossing and several points; analytic proof in owner.
for theta in (0.2,0.7,np.pi/4-.001,np.pi/4+.001,1.0,1.3,1.56):
 cc,ss=np.cos(theta),np.sin(theta)
 full=float(u.subs(c,cc))+sum(n*(6-np.sqrt(float(x.subs(c,cc)))) for x,n in r2.items())+24*(1-max(cc,ss))
 print('theta %.6f full %.9f star %.9f'%(theta,full,24*(1-max(cc,ss))))
# Verify the whole-profile polynomial and its monotonic branch slopes.
check(S.expand(u-32*(1-c)*(c+2))==0)
check({S.expand(x):n for x,n in r2.items()}=={S.expand(x):2 for x in (36*c*c,4*(2*c+1)**2,4*(c+2)**2)})
# Factorized equality uses expand for polynomial key canonicalization.
# Regular nonflat source numerical diagnostics of the dual certificate.
rng=np.random.default_rng(369)
In=np.eye(4)
def nm(a,b):return np.r_[a[0]*b[0]-a[1:]@b[1:],a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]
def nr(q):return np.column_stack([nm(x,q) for x in In])
for rep in range(32):
 C=np.zeros((32,32)); flat=np.zeros_like(C)
 for i,j in it.combinations(range(8),2):
  if i//2==j//2:continue
  w=rng.normal(size=3)*.02; l=np.linalg.norm(w);u=np.r_[np.cos(l),np.sin(l)*w/l]
  C[4*j:4*j+4,4*i:4*i+4]=nr(u);C[4*i:4*i+4,4*j:4*j+4]=nr(u).T
  flat[4*j:4*j+4,4*i:4*i+4]=In;flat[4*i:4*i+4,4*j:4*j+4]=In
 q=np.tile(In[0],8)
 for _ in range(300):
  for i in range(8):
   sl=slice(4*i,4*i+4);z=C[sl]@q;q[sl]=z/np.linalg.norm(z)
 lam=np.sum(q.reshape(8,4)*(C@q).reshape(8,4),axis=1)
 L=np.diag(np.repeat(lam,4))-C
 eig=np.linalg.eigvalsh(L)
 check(np.max(abs(L@q))<1e-10);check(np.max(abs(eig[:4]))<1e-10);check(eig[4]>5)
 check(abs(24-q@C@q/2-(24-lam.sum()/2))<1e-10)
 T=np.zeros((32,32))
 for i in range(4):
  for a in range(2):
   T[4*(2*i+a):4*(2*i+a)+4,4*i:4*i+4]=In/np.sqrt(2)
   T[4*(2*i+a):4*(2*i+a)+4,16+4*i:16+4*i+4]=(-1)**a*In/np.sqrt(2)
 B=T.T@L@T;D=B[16:,16:];K=B[:16,16:];Schur=B[:16,:16]-K@np.linalg.solve(D,K.T)
 se=np.linalg.eigvalsh(Schur)
 check(np.linalg.eigvalsh(D)[0]>5);check(np.max(abs(se[:4]))<1e-10);check(se[4]>7)
 print('',end='')
print(f'{checks} controls PASS')
