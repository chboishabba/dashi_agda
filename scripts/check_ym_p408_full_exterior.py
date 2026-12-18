# Johl Brown / DASHI, ChatGPT-assisted.
# Extends check_ym_p408_two_exterior.py, selected D4/SU2 star, not physical gap.
import numpy as np, sympy as S
from itertools import combinations,product
from math import comb
E=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
B=S.zeros(24,8)
for n,(i,j) in enumerate(E): B[n,i],B[n,j]=1,-1
R=B[:,1:]; L=(R.T*R).inv();Y=-L*R.T
assert all(v.q==1 for v in 48*Y) and all(v.q==1 for v in 48*L)
Y=np.array(48*Y,dtype=np.int64); L=np.array(48*L,dtype=np.int64)
# All sampled directions have at most two additional nonzero edge coordinates.
assert max(sum(abs(int(x)) for x in row[:4])+sum(sorted(map(abs,map(int,row[4:])),reverse=True)[:2]) for row in Y)<=49
assert max(sum(abs(int(x)) for x in row) for row in L)<=64
# With <=6 active edges and <=6 incident edges per vertex, int64 is safe inside
# the batched saddle and raw sums. Promote before determinant products.
ymax=49; aa=3*ymax*ymax; ff=36*ymax**3; qq=24*81*aa*aa; gg=12*ymax*ymax
kk=2*(48*qq+12*21*64*gg*gg)
assert 27*max(12*kk,(6*ff)**2)<2**63
I=np.array([i for i,j in E]); J=np.array([j for i,j in E]); axes=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])
ext=list(range(4,24)); n=60; pairs=list(combinations(range(n),2)); coords=[(E[e],j) for e in ext for j in range(3)]
D=np.zeros((n+len(pairs),24,3),dtype=np.int64)
for i in range(n):D[i,ext[i//3],i%3]=1
for k,(i,j) in enumerate(pairs,n):D[k]=D[i]+D[j]
def dot(u,v):return np.sum(u*v,axis=-1)
def saddle(A):
 y=np.concatenate([np.zeros((len(A),1,3),dtype=np.int64),np.einsum('ij,bjk->bik',Y,A)],axis=1)
 u,v,w=y[:,I],48*A,-y[:,J]
 a,b,c=dot(u,u),dot(v,v),dot(w,w);uv,uw,vw=dot(u,v),dot(u,w),dot(v,w)
 f=dot(np.cross(u,v),w).sum(axis=1)
 q=(a*a+b*b+c*c+6*(a*b+a*c+b*c)+uv*(4*(a+b)+12*c)+uw*(4*(a+c)+12*b)+vw*(4*(b+c)+12*a)).sum(axis=1)
 grad=np.zeros_like(y); gi=-np.cross(v,y[:,J]);gj=-np.cross(y[:,I],v)
 for e,(i,j) in enumerate(E):grad[:,i]+=gi[:,e];grad[:,j]+=gj[:,e]
 g=grad[:,1:];rel=dot(g,np.einsum('ij,bjk->bik',L,g)).sum(axis=1)
 # f denominator 48^3, K denominator 24*48^5. Use K numerator on 48^6 denominator.
 return f,2*(48*q+12*rel)
# For total cubic F(h)=L(h)+3F_ext(h), get L via subtraction. K even mixed via pure subtraction.
fext,kext=saddle(D); fm,km=saddle(-D); assert np.array_equal(fext,-fm) and np.array_equal(kext,km)
Z=np.zeros((2,41),dtype=np.int64); K=np.zeros((2,41,len(D)),dtype=np.int64); V=K.copy(); X=K.copy(); p=(1,-1,0)
for a,b,c in product(range(3),repeat=3):
 g=(0,a,b,c);j=int((b+c-a)%3!=0);ex=6*(int(a==0)+int(b==c))+7*sum(i==j for i in g[:2] for j in g[2:]);Z[j,ex]+=1
 F=np.zeros(len(D),dtype=np.int64);Km=F.copy();Fm=F.copy();Kp=F.copy();base=0
 for rr in range(3):
  A=np.zeros((1,24,3),dtype=np.int64); A[0,:4]=axes*np.array([p[(rr+i)%3] for i in g])[:,None]
  f0,k0=saddle(A);assert f0[0]==0;base+=k0[0]
  ff,kk=saddle(A+D);F+=ff;Kp+=kk
  ff,kk=saddle(A-D);Fm+=ff;Km+=kk
 assert np.array_equal(F,-Fm)
 assert np.all((Kp+Km)%2==0)
 fl=F-3*fext
 K[j,ex]+=(Kp+Km)//2-base-3*kext
 V[j,ex]+=fl*fl
 X[j,ex]+=6*fext*fl
# signed det from raw Z columns, at x=1 and slope
Z=Z.astype(object); K=K.astype(object); V=V.astype(object); X=X.astype(object)
z=Z.sum(axis=1);zp=Z@np.arange(41,dtype=object)
def det0(A):return A[0].sum(axis=0)*z[1]-A[1].sum(axis=0)*z[0]
def detprime(A):
 ap=(A*np.arange(41,dtype=object)[None,:,None]).sum(axis=1); av=A.sum(axis=1)
 return ap[0]*z[1]+av[0]*zp[1]-ap[1]*z[0]-av[1]*zp[0]
assert np.all(det0(K)==0)
# actual leading small-amplitude matrix C/(1-x)=-DK'+8DV, common denominator
v=-detprime(K)+8*det0(V)
def matrix(vals):
 # twice the matrix, so off-diagonal = f(e_i+e_j)-f(e_i)-f(e_j)
 M=np.diag(2*vals[:n]);
 for k,(i,j) in enumerate(pairs,n):M[i,j]=M[j,i]=vals[k]-vals[i]-vals[j]
 return M
M=matrix(v); den=2*48**6
from fractions import Fraction
q=lambda x:Fraction(int(x),den)
idx=lambda e,j:coords.index((e,j))
a,b=idx((2,4),0),idx((3,5),0)
assert q(M[a,a])==Fraction(-6671,512)
assert q(2*M[a,b])==Fraction(36545,256)
assert q(M[b,b])==Fraction(-6671,512)
print("max K,V,X,derivative",np.max(np.abs(K)),np.max(np.abs(V)),np.max(np.abs(X)),np.max(np.abs(detprime(K))),np.max(np.abs(v)))
print('Z',z,'den',den,'two-exterior recovered',q(M[a,a]),q(2*M[a,b]))
print('trace',q(np.trace(M)), 'diagonal range',q(np.diag(M).min()),q(np.diag(M).max()))
# Exact inertia follows by congruence, no floating eigenvalue classification.
# exact counts via congruence symmetric pivoting, including 2x2 pivot if all diagonals zero
A=S.Matrix(M.tolist()); pos=neg=zer=0
while A.rows:
 d=next((i for i in range(A.rows) if A[i,i]),None)
 if d is None:
  off=next(((i,j) for i in range(A.rows) for j in range(i+1,A.rows) if A[i,j]),None)
  if off is None:zer+=A.rows;break
  i,j=off; order=[i,j]+[k for k in range(A.rows) if k not in (i,j)];A=A.extract(order,order);P=A[:2,:2];U=A[:2,2:];A=A[2:,2:]-U.T*P.inv()*U;pos+=1;neg+=1
 else:
  order=[d]+[k for k in range(A.rows) if k!=d];A=A.extract(order,order);piv=A[0,0];pos+=int(bool(piv>0));neg+=int(bool(piv<0));u=A[1:,0];A=A[1:,1:]-u*u.T/piv
print('exact inertia',pos,neg,zer)
assert (pos,neg,zer)==(27,30,3)
assert q(np.trace(M))==Fraction(-19971,512)
assert q(np.diag(M).min())==Fraction(-74893,2048) and q(np.diag(M).max())==Fraction(88361,2048)
# Raw sums proved int64-safe above; object determinant products deliberately retained.
# Return raw data to the joint covariance stage below.

n=60;pairs=list(combinations(range(n),2));den=48**6
E=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2];B=S.zeros(24,8)
for n0,(i,j) in enumerate(E):B[n0,i],B[n0,j]=1,-1
R=B[:,1:];P=S.eye(24)-R*(R.T*R).inv()*R.T
keep=[e for e in E[4:] if e not in [(0,6),(0,7),(1,2)]]; ix=[E.index(e) for e in keep]; C=P.extract(ix,ix).inv();
print('cov diag range',min(C.diagonal()),max(C.diagonal())); print('cov shape',C.shape)
# signed determinant of expected quadratic (unit t² covariance); include all off-diagonal via polarization
weights=[S.Rational(0)]*(60+len(pairs));lookup={v:i+60 for i,v in enumerate(pairs)}
for i,e in enumerate(keep):
 for j,ee in enumerate(keep):
  if i==j:
   for c in range(3):weights[(E.index(e)-4)*3+c]+=C[i,i]
  elif i<j:
   for c in range(3):
    a=(E.index(e)-4)*3+c;b=(E.index(ee)-4)*3+c;v=C[i,j];weights[lookup[a,b]]+=v;weights[a]-=v;weights[b]-=v
W=np.array([int(v) for v in weights],dtype=object);assert all(S.Integer(int(w))==v for w,v in zip(W,weights))
x=S.symbols('x'); z=[sum(int(c)*x**i for i,c in enumerate(row)) for row in Z]
def det(A):
 vals=A@W; p=[sum(S.Rational(int(c),den)*x**i for i,c in enumerate(row)) for row in vals];return S.factor(p[0]*z[1]-p[1]*z[0]);
dk,dv=det(K),det(V);print('DK',dk);print('DV',dv);assert S.limit(dk/(1-x),x,1)+8*dv.subs(x,1)==-S.Rational(18207,16);print('small slope',S.limit(dk/(1-x),x,1)+8*dv.subs(x,1));
for q,sgn in [(S.Rational(4,5),-1),(S.Rational(9,10),1),(S.Rational(99,100),-1)]:
 u=1-q;lo=sum(u**j/S.Integer(j) for j in range(1,9));hi=lo+u**9/(9*q);a,b=dk.subs(x,q),dv.subs(x,q);ends=[a+8*lo*b,a+8*hi*b];assert all(sgn*v>0 for v in ends);print('certified',q,sgn,[float(v) for v in ends])

print("PASS: full exterior inertia, joint Gaussian reference signed polynomials, three rational sign enclosures")
# Include the actual zero-exterior baseline CCV3/CCV4 rather than inferring
# the total correction from the exterior increment alone.
r,s=x**6,x**7
c0=(943*r*r*s**4+2985*r+3155*s*s)/576
cn=(1567*r*r+6608*r*s*s+5991*s)/576
k0=(522044*r*r*s**4+1600831*r+2089239*s*s)/2985984
kn=(964116*r*r+4136854*r*s*s+3362669*s)/2985984
bc=S.factor(c0*z[1]-cn*z[0]);bk=S.factor(k0*z[1]-kn*z[0])
# Total coefficient, with common positive factor t²/(6 beta Z²),
# for the untruncated formal Gaussian coefficient, or with the exterior
# contribution multiplied by the covariance ratio of a radial truncation.
total_a=9*bc+dk;total_b=432*bk+8*dv
for q in (S.Rational(4,5),S.Rational(9,10),S.Rational(99,100)):
 u=1-q;lo=sum(u**j/S.Integer(j) for j in range(1,9));hi=lo+u**9/(9*q)
 a,b=total_a.subs(x,q),total_b.subs(x,q);ends=[a+lo*b,a+hi*b];assert all(v<0 for v in ends);print('complete Gaussian coefficient negative at',q,[float(v) for v in ends])
print('total A:',S.factor(total_a));print('total B:',S.factor(total_b))
# Rational interval certificates by Bernstein subdivision. A and B below
# remove the common x^13 factor; A has an additional (1-x) factor.
def bern(expr):
 p=S.Poly(S.cancel(expr),x);n=p.degree();return [sum(p.nth(i)*S.Rational(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)]
def split(bs):
 l=[bs[0]];r=[bs[-1]]
 while len(bs)>1:
  bs=[(u+v)/2 for u,v in zip(bs,bs[1:])];l.append(bs[0]);r.append(bs[-1])
 return l,r[::-1]
def cert(bs,depth=0):
 if min(bs)>0:return (1,depth)
 if max(bs)<=0 or depth==14:return None
 a,b=split(bs);p,q=cert(a,depth+1),cert(b,depth+1)
 return (p[0]+q[0],max(p[1],q[1])) if p and q else None
for name,expr in [('A',-total_a/(x**13*(1-x))),('B',-total_b/x**13)]:
 bs=bern(expr);print('Bernstein sign',name,min(bs),cert(bs))
N=4
lo=sum((1-x)**j/S.Integer(j) for j in range(1,N+1));hi=lo+(1-x)**(N+1)/((N+1)*x)
bl=bern(-(total_a+lo*total_b)/(x**13*(1-x)))
bh=bern(-(total_a+hi*total_b)/(x**12*(1-x)))
assert min(bl)>0 and min(bh)>0
print('global total positivity certificates: degrees',len(bl)-1,len(bh)-1,'minima',min(bl),min(bh))
print('PASS: complete selected joint Gaussian reference coefficient strictly negative for all 0<x<1')
