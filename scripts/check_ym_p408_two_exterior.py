from fractions import Fraction as Q
from itertools import combinations,product
import sympy as S
from math import comb
E=[(i,j) for i,j in combinations(range(8),2) if i//2!=j//2]
B=S.zeros(24,8)
for k,(i,j) in enumerate(E): B[k,i],B[k,j]=1,-1
R=B[:,1:]; L=(R.T*R).inv(); Y=-L*R.T
L=[[Q(v) for v in row] for row in L.tolist()]; Y=[[Q(v) for v in row] for row in Y.tolist()]
zero=(Q(0),)*3; axes=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(k,a):return tuple(k*x for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def mul(M,A):return [tuple(sum(k*v[j] for k,v in zip(row,A)) for j in range(3)) for row in M]
def saddle(z,h,k):
 A=[zero]*24
 for i,v in enumerate(range(2,6)):A[E.index((0,v))]=scale(Q(z[i]),axes[i])
 A[E.index((2,4))]=(Q(h),Q(0),Q(0)); A[E.index((3,5))]=(Q(k),Q(0),Q(0))
 y=[zero]+mul(Y,A); grad=[zero]*8; f=q=en=Q(0)
 for l,(i,j) in enumerate(E):
  u,v,w=y[i],A[l],scale(-1,y[j]); a,b,c=dot(u,u),dot(v,v),dot(w,w); uv,uw,vw=dot(u,v),dot(u,w),dot(v,w)
  f+=dot(cross(u,v),w); q+=(a*a+b*b+c*c)/24+(a*b+a*c+b*c)/4+uv*((a+b)/6+c/2)+uw*((a+c)/6+b/2)+vw*((b+c)/6+a/2)
  d=add(add(u,v),w); en+=dot(d,d)/2
  grad[i]=add(grad[i],scale(-1,cross(v,y[j])));grad[j]=add(grad[j],scale(-1,cross(y[i],v)))
 return en,f,q+sum(dot(a,b) for a,b in zip(grad[1:],mul(L,grad[1:])))/2
x=S.symbols('x'); p=(1,-1,0); Z=[0,0]; V=[[0,0] for _ in range(3)]; K=[[0,0] for _ in range(3)]; checks=0
pairs=[(1,0),(0,1),(1,1),(1,-1),(2,1)]
pure={v:3*saddle((0,0,0,0),*v)[2] for v in pairs}
for a,b,c in product(range(3),repeat=3):
 g=(0,a,b,c); j=int((b+c-a)%3!=0); w=x**(6*(int(a==0)+int(b==c))+7*sum(i==j for i in g[:2] for j in g[2:])); Z[j]+=w
 rows=[tuple(p[(rr+i)%3] for i in g) for rr in range(3)]
 def summed(h,k):return tuple(sum(v) for v in zip(*(saddle(z,h,k) for z in rows)))
 base=summed(0,0); assert base[1]==0; checks+=1
 F=[]; T=[]
 for h,k in pairs:
  u,v=summed(h,k),summed(-h,-k); assert u[1]==-v[1]; assert u[0]-base[0]==v[0]-base[0]==3*saddle((0,0,0,0),h,k)[0]; checks+=2
  F.append(u[1]);T.append((u[2]+v[2])/2-base[2]-pure[h,k])
 assert F[2]==F[0]+F[1] and F[3]==F[0]-F[1] and F[4]==2*F[0]+F[1]; checks+=3
 crossk=T[2]-T[0]-T[1]; assert T[3]==T[0]+T[1]-crossk and T[4]==4*T[0]+T[1]+2*crossk;checks+=2
 for n,t in enumerate([T[0],T[1],crossk]):K[n][j]+=w*t
 for n,t in enumerate([F[0]**2,F[1]**2,2*F[0]*F[1]]):V[n][j]+=w*t
D=lambda c:S.factor(c[0]*Z[1]-c[1]*Z[0]); dk=list(map(D,K));dv=list(map(D,V))
print('Z',Z);print('DK',dk);print('DV',dv)
for h,k in [(1,0),(0,1),(1,1),(1,-1),(2,1)]:
 a=S.factor(h*h*dk[0]+k*k*dk[1]+h*k*dk[2]);b=S.factor(h*h*dv[0]+k*k*dv[1]+h*k*dv[2])
 print('dir',h,k,'V',float(b.subs(x,.8)),'total',float((a-8*S.log(x)*b).subs(x,.8)))
 for label,pol in [('V',-b/x**13),('full',-(a+8*(1-x)*b)/(x**13*(1-x)))]:
  pol=S.Poly(S.cancel(pol),x); n=pol.degree(); bern=[sum(pol.nth(i)*S.Rational(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)];print(label, min(bern),max(bern));
print('PASS',checks)
assert dk[0]==dk[1] and dv[0]==dv[1];checks+=2
for h,k in [(1,0),(1,1),(1,-1)]:
 a=h*h*dk[0]+k*k*dk[1]+h*k*dk[2];b=h*h*dv[0]+k*k*dv[1]+h*k*dv[2]
 al=S.cancel(a/(1-x)).subs(x,1);bl=b.subs(x,1);print('small-amplitude limit',h,k,al,bl,al+8*bl)
 if h==1 and k==1:
  q=S.Rational(99,100); aa=a.subs(x,q);bb=b.subs(x,q);assert aa+8*(1-q)*bb>0 and aa+8*(1-q)/q*bb>0;checks+=2
  print('positive at x=99/100',float(aa+8*(1-q)*bb),float(aa+8*(1-q)/q*bb))
print('PASS extended',checks)
for h,k,expected in [(1,0,S.Rational(-6671,512)),(1,1,S.Rational(14937,128)),(1,-1,S.Rational(-2701,16))]:
 a=h*h*dk[0]+k*k*dk[1]+h*k*dk[2];b=h*h*dv[0]+k*k*dv[1]+h*k*dv[2]
 assert S.cancel(a/(1-x)).subs(x,1)+8*b.subs(x,1)==expected;checks+=1
for h,k in [(1,0),(1,-1)]:
 a=h*h*dk[0]+k*k*dk[1]+h*k*dk[2];b=h*h*dv[0]+k*k*dv[1]+h*k*dv[2]
 for expr in [-b/x**13,-(a+8*(1-x)*b)/(x**13*(1-x))]:
  pol=S.Poly(S.cancel(expr),x);n=pol.degree();bern=[sum(pol.nth(i)*S.Rational(comb(j,i),comb(n,i)) for i in range(j+1)) for j in range(n+1)];assert all(v>0 for v in bern);checks+=len(bern)
print('FINAL PASS',checks)
