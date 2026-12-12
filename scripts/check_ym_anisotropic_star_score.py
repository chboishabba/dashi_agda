"""TG76: actual weighted P.98 antipodal source and anisotropic saddle score.
Finite exact checks, not a Wilson continuum or thermal sign test.
"""
import itertools as it
import sympy as S
from fractions import Fraction as Q
n=0
def check(v):
 global n
 assert v
 n+=1
I=S.eye(4); one=I[:,0]; zero=S.zeros(4,1)
def mul(a,b):
 av=a[1:4,0];bv=b[1:4,0]
 return S.Matrix([a[0]*b[0]-av.dot(bv),*(a[0]*bv+b[0]*av+av.cross(bv))])
def conj(a):return S.Matrix([a[0],-a[1],-a[2],-a[3]])
def R(q):return S.Matrix.hstack(*(mul(I[:,j],q) for j in range(4)))
axes=list(it.combinations(range(4),2));v={(0,1):I[:,1],(0,2):I[:,2],(0,3):I[:,3],(2,3):-I[:,1],(1,3):I[:,2],(1,2):-I[:,3]}
x,u,y=S.symbols('x u y',real=True);c,t=S.symbols('c t',real=True)
D=S.diag(*([3]*3+[1+2*x]*9));A=S.zeros(12);W=S.zeros(4)
for i,j in axes:
 w=1 if i==0 else x;W[i,j]=W[j,i]=w
 check(mul(I[:,i],v[i,j])==I[:,j])
 A[3*j:3*j+3,3*i:3*i+3]=w*R(v[i,j])[1:,1:];A[3*i:3*i+3,3*j:3*j+3]=w*R(v[i,j])[1:,1:].T
check(A==A.T)
expected=(u*x+2*x+1)**5*(2*u*x-2*x-1)*(2*u*u+3*u*x-6*x-3)**3
check(S.expand((D-u*A).det(method='domain-ge')-expected)==0)
f=(1+u*y)**5*(1-2*u*y)*(1-S.Rational(2,3)*u*u+y*(S.Rational(4,3)*u*u-u))**3
check(S.factor(expected/D.det()-f.subs(y,x/(1+2*x)))==0)
L=6*u*u*(3*y-1)*(4*u*u*y-3*u*y-u+2)/((u*y+1)*(2*u*y-1)*(4*u*u*y-2*u*u-3*u*y+3))
check(S.factor(S.diff(f,y)/f-L)==0)
check(S.factor(L.subs(y,S.Rational(1,3)))==0)
# Full tangent Hessian in original eight-arm coordinates, not independent arms.
B=S.zeros(24)
T=S.zeros(24)
for i in range(4):
 for a in range(2):
  j=2*i+a;B[3*j:3*j+3,3*j:3*j+3]=2*c*sum(W[i,k] for k in range(4))*S.eye(3)
  T[3*j:3*j+3,3*i:3*i+3]=S.eye(3)
  T[3*j:3*j+3,12+3*i:12+3*i+3]=(-1)**a*S.eye(3)
for i,j in axes:
 for a,b in it.product(range(2),repeat=2):
  k=2*i+a;l=2*j+b;M=W[i,j]*R(c*one+(-1)**(a+b)*t*v[i,j])[1:,1:]
  B[3*l:3*l+3,3*k:3*k+3]=-M;B[3*k:3*k+3,3*l:3*l+3]=-M.T
P=T.T*B*T/2
check(P[:12,12:]==S.zeros(12));check(P[12:,12:]==2*c*D-2*t*A)
check(P[:12,:12]==2*c*S.kronecker_product(S.diag(*[sum(W[i,k] for k in range(4)) for i in range(4)])-W,S.eye(3)))
# Original retained Wilson exterior from TG73, with physical face weights.
N=15;spacing=5;root=(0,0,0,0)
def add(p,i,k=1):return tuple((a+(k if j==i else 0))%N for j,a in enumerate(p))
def step(p,i,sg):return ((p,i),1) if sg==1 else ((add(p,i,-1),i),-1)
def word(p,i,j):return [((p,i),1),((add(p,i),j),1),((add(p,j),i),-1),((p,j),-1)]
def faces(l):
 p,i=l;return {(z,min(i,j),max(i,j)) for j in range(4) if j!=i for z in (p,add(p,j,-1))}
def removed(l):
 p,i=l;return all(p[j]%spacing==0 for j in range(4) if j!=i)
def roots_of(l):
 p,i=l;return [z for z in (p,add(p,i)) if all(a%spacing==0 for a in z)]
def red(f):return S.rem(S.expand(f),t*t+c*c-1,t)
def trace(f,vals):
 q=one
 for l,sg in word(*f):
  z=vals.get(l,one);q=mul(q,z if sg==1 else conj(z))
 return red(q[0])
vals={}
for i,j in axes:
 for a,b in it.product((1,-1),repeat=2):
  l,sg=step(add(root,i,a),j,b);z=c*one+a*b*t*v[i,j]
  check(not removed(l) and l not in vals);vals[l]=z if sg==1 else conj(z)
affected=set().union(*(faces(l) for l in vals));singles=set();unt=[];stars=[]
for f0 in affected:
 ls=[l for l,_ in word(*f0) if removed(l)]
 if not ls:unt.append(f0);continue
 rr=set().union(*(set(roots_of(l)) for l in ls))
 if rr:check(rr=={root} and len(ls)==2);stars.append(f0)
 else:check(len(ls)==1);singles.add(ls[0])
check(len(affected)==112 and len(stars)==24 and len(singles)==6 and len(unt)==64)
check(sum(1 for f0 in stars if f0[1]==0)==12)
U0=red(sum(1-trace(f0,vals) for f0 in unt if f0[1]==0));U1=red(sum(1-trace(f0,vals) for f0 in unt if f0[1]!=0))
check(S.expand(U0-24*(1-c))==0);check(S.expand(U1-8*(1-c)*(4*c+5))==0)
from collections import Counter
rs=Counter()
for l in singles:
 a=zero;total=0
 for f0 in faces(l):
  ww=word(*f0);j=next(i for i,(ll,_) in enumerate(ww) if ll==l);ww=ww[j:]+ww[:j];sg=ww[0][1];q=one
  for ll,ss in ww[1:]:
   z=vals.get(ll,one);q=mul(q,z if ss==1 else conj(z))
  q=conj(q) if sg==1 else q;w=1 if f0[1]==0 else x;a+=w*q;total+=w
  check(red(trace(f0,{**vals,l:I[:,2]})-I[:,2].dot(q))==0)
 check(all(red(z)==0 for z in a[1:4,0]));rs[(S.expand(total),S.expand(a[0]))]+=1
check(rs==Counter({(S.Integer(6),6*c):2,(2+4*x,2+4*c*x):2,(2+4*x,2+2*x+2*c*x):2}))
# Entropy derivative of the complete regular profile: exact leading small-u coefficient.
rootdot=L.subs(y,x/(1+2*x))/(2*(1+2*x)**2)
qdot=3*(c-1)*(1/(1+x*(1+c))+2/(1+2*c*x))/(1+2*x)
check(S.factor(S.limit(rootdot/u**2,u,0)-2*(1-x)/(1+2*x)**3)==0)
check(S.factor(S.diff(qdot,c).subs(c,1)/(-2)+S.Rational(9,2)/(1+2*x)**2)==0)
# Use exact rational unit transports, positive spatial ratios and signed rational derivatives.
def scores(z,x):
 c=(1-z*z)/(1+z*z);u=2*z/(1-z*z);y=x/(1+2*x)
 r=3*u*u*(3*y-1)*(4*u*u*y-3*u*y-u+2)/((u*y+1)*(2*u*y-1)*(4*u*u*y-2*u*u-3*u*y+3)*(1+2*x)**2)
 q=3*(c-1)*(1/(1+x*(1+c))+2/(1+2*c*x))/(1+2*x)
 return r,q
for j in range(1,42):
 z=Q(j,100)
 for k in range(101):
  xx=Q(k,100);r,q=scores(z,xx)
  check(r>=0);check(q<0);check((r==0)==(xx==1))
  if j<=10:check(r+q<0)
r,q=scores(Q(41,100),Q(1,100));check(r+q>0)
r,q=scores(Q(41,100),Q(1,20));check(r+q<0)
# True W8 thermal weighted score chain rule (finite exact spectrum comparator).
for a,b,d in it.product(range(1,8),repeat=3):
 p=[Q(a,a+b+d),Q(b,a+b+d),Q(d,a+b+d)];z=[Q(2),Q(-1),Q(4)];eps=1-p[0]
 check(sum(p[i]*(z[i]-z[0]) for i in (1,2))==eps*(sum(p[i]*z[i] for i in (1,2))/eps-z[0]))
print(n,'controls PASS')
