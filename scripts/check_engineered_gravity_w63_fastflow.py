#!/usr/bin/env python3
"""Integer interval flow and exact tuned potential Taylor enclosure."""
from fractions import Fraction as Q
from math import factorial,isqrt
import sys
S=10**30
class I:
    def __init__(self,a,b=None):
        a=Q(a); b=a if b is None else Q(b)
        self.lo=(a*S).__floor__(); self.hi=(b*S).__ceil__(); assert self.lo<=self.hi
    @classmethod
    def raw(cls,l,h):
        x=object.__new__(cls); x.lo=l; x.hi=h; assert l<=h; return x
    def bounds(self):return Q(self.lo,S),Q(self.hi,S)
    def __add__(self,o):
        o=cast(o); return I.raw(self.lo+o.lo,self.hi+o.hi)
    __radd__=__add__
    def __neg__(self):return I.raw(-self.hi,-self.lo)
    def __sub__(self,o):return self+-cast(o)
    def __rsub__(self,o):return cast(o)+-self
    def __mul__(self,o):
        o=cast(o); a=[self.lo*o.lo,self.lo*o.hi,self.hi*o.lo,self.hi*o.hi]; return I.raw(min(a)//S,-((-max(a))//S))
    __rmul__=__mul__
    def __truediv__(self,o):
        o=cast(o); assert o.lo*o.hi>0; return self*I.raw(S*S//o.hi,-((-S*S)//o.lo))
    def __rtruediv__(self,o):return cast(o)/self
    def __pow__(self,n):
        assert n>=0; a=I(1)
        for _ in range(n):a=a*self
        return a
    def __repr__(self):return '['+','.join(str(float(v)) for v in self.bounds())+']'
def cast(x):return x if isinstance(x,I) else I(x)
def sqrt(x):
    assert x.lo>=0
    l=isqrt(x.lo*S); h=isqrt(x.hi*S); return I.raw(l,h+(h*h<x.hi*S))
def hull(a,b):return I.raw(min(a.lo,b.lo),max(a.hi,b.hi))
def contains(a,b):return a.lo<b.lo and b.hi<a.hi
def inflate(a):
    d=(a.hi-a.lo)//10+10000;return I.raw(a.lo-d,a.hi+d)
def pos(x):return I.raw(max(0,x.lo),max(0,x.hi))
def poly(c,x):
    a=I(0)
    for v in reversed(c):a=a*x+v
    return a

def expneg(x):
    l,h=x.bounds(); assert 0<=l<=h<=2
    def t(v,n):return sum((-v)**k/Q(factorial(k)) for k in range(n+1))
    return I(t(h,41),t(l,40))
EX=[I(Q(1,factorial(k))) for k in range(17)]
def ex(x):
    assert max(abs(x.lo),abs(x.hi))<=S//20
    return poly(EX,x)+I.raw(-1,1)
assert Q(2)*Q(1,20)**17/factorial(17)<Q(1,S)
def atan_inv(k):
    a=sum(Q((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(32))
    return I(a,a+Q(1,65*k**65))
pi=16*atan_inv(5)-4*atan_inv(239)
alpha=sqrt(I(Q(2,3))); f=Q('.1'); mu=Q('.2'); qe=Q('.001')
zeta=sum(Q(1,n**5) for n in range(1,257)); ZETA=I(zeta+Q(1,4*257**4),zeta+Q(1,4*256**4))
z=I('1.69752170','1.69752173'); er=expneg(I('1.6'))
assert (I(Q(34,33)**6)*er).hi<S*3//10
def deriv(z,d,k):
    assert 0<=k<=9 and z.lo>=Q('1.6')*S and z.hi<=Q('1.8')*S
    assert d.lo>=0 and d.hi<=Q('.04')*S
    v=I(0); e=expneg(z*(1+d)); en=I(1)
    for n in range(1,33):
        en=en*e; u=z*n; y=u*(1+d)
        ps=[1+y+y*y/3,u*(1+2*y/3),u*u/3]
        c=sum(ps[j]*(-u)**(k-j)/factorial(k-j) for j in range(min(k,2)+1))
        v+=en*c/Q(n**5)
    tail=(I(12*2**k*33**max(k-3,0))*er**33/Q('.7')).bounds()[1]
    return 12*(v+I(-tail,tail))/ZETA-(9 if k==0 else 0)
def tune(z):return deriv(z,I(0),0)-deriv(z,I(0),1)/5
assert tune(I('1.69752170')).lo>0 and tune(I('1.69752173')).hi<0
assert (4*deriv(z,I(0),1)-2*deriv(z,I(0),2)).hi<0
ell=-deriv(z,I(0),0)
k=[I(0),I(0)]+[deriv(z,I(0),j) for j in range(2,9)]
for j,v in enumerate((10,10,5,1),2):k[j]+=ell*v
K9=deriv(z,I(0,'.04'),9); J2=2*k[2]
assert Q('23.6193')<J2.bounds()[0]<J2.bounds()[1]<Q('23.6195')
fac0=mu**2*f*f/(alpha*alpha*J2)
def potential(q):
    d=(ex(alpha*q)-1)/f; assert d.lo>=0 and d.hi<=Q('.04')*S
    b=1+d; bp=alpha*ex(alpha*q)/f
    P=poly(k[2:],d)*d*d+K9*d**9
    Pp=poly([j*k[j] for j in range(2,9)],d)*d+9*K9*d**8
    J=P/b**4; Jp=Pp/b**4-4*J/b
    fac=fac0*ex(-2*alpha*q)
    return fac*J,fac*(Jp*bp-2*alpha*J)
def binom(a,n):
    c=Q(1)
    for k in range(n):c*= (a-k)/(k+1)
    return c
def coeff(j,a,K=16):
    return [I(sum(binom(Q(1,2),k-i)*binom(a,i)/Q(j+2*i+1) for i in range(k+1))-binom(a+Q(1,2),k)/Q(j+2*k+1)) for k in range(1,K+1)]
coef=[coeff(j,a) for j,a in ((2,Q(1,2)),(4,Q(-1,2)),(2,Q(-1,2)))]; T=Q('.1'); err=[T**16*(19/(1-T)+T/(1-T)**2)/(j+1) for j in (2,4,2)]
def mass(q,w):
    E=ex(alpha*q); b=1+(E-1)/f; k=w/b**2; m=ex(-alpha*q/2)*sqrt(1-w+k)
    return m,-m*(alpha/2+alpha*E/(f*b)*k/(1-w+k))
def matter(q,nu,C,w,ec):
    m,mq=mass(q,w); N=ex(nu); t=pos((ec/(N*m))**2-1)
    assert t.hi<=Q('.1')*S,('cutoff',t)
    p=4*pi*C*N*m**5*t**2*sqrt(t); a,b,c=[poly(v,t)+I(-e,e) for v,e in zip(coef,err)]
    return p*a,p*t*b/3,p*mq/m*c

def run(n,steps=400,refine=None):
    q0,nu0,C=([I('.00384972394','.00384972396'),I('-.000177297453','-.000177297451'),I('24.82456764','24.82456767')] if n==3 else [I('.00384976149','.00384976152'),I('-.000176694434','-.000176694430'),I('24.53569579','24.53569583')])
    w=n*n/(n*n+(z/(2*pi))**2); ec=mass(I(qe),w)[0]
    rho,p,Sq=matter(q0,nu0,C,w,ec); V,Vq=potential(q0)
    X=[q0,nu0,(rho+V)/6,ex(nu0)*(Sq+Vq)/3]
    def source(r,X):
        q,nu,u,zflux=X; F=1-2*r*r*u; assert F.lo>0
        N=ex(nu); A=N*sqrt(F); W=N/sqrt(F); v=zflux/A
        rho,p,Sq=matter(q,nu,C,w,ec); V,Vq=potential(q)
        return [v,u/F+(p-V)/(2*F)+r*r*v*v/4,(rho+F*r*r*v*v/2+V)/6,W*(Sq+Vq)/3]
    a=Q(0); Vcum=I(0); alpha2=I(0); beta=I(0); minF=Q(1); minA=Q(1); maxT=Q(0); maxV=Q(-1); minNu=Q(1)
    for j in range(steps):
        b=Q(j+1,steps); rr=I(a,b); dt=(b*b-a*a)/2; lam=(a/b)**3
        def endpoint(Y):
            g=source(rr,Y)
            return [X[0]+dt*g[0],X[1]+dt*g[1],lam*X[2]+(1-lam)*g[2],lam*X[3]+(1-lam)*g[3]]
        Y=[inflate(t) for t in X]
        for it in range(40):
            E=endpoint(Y); tube=[hull(x,e) for x,e in zip(X,E)]
            if all(contains(y,t) for y,t in zip(Y,tube)):break
            Y=[y if contains(y,t) else inflate(hull(y,t)) for y,t in zip(Y,tube)]
        else:raise ValueError(('tube failed inclusion',j,Y,tube))
        q,nu,u,zflux=Y; F=1-2*rr*rr*u; N=ex(nu); W=N/sqrt(F); A=N*sqrt(F)
        massv,_=mass(q,w); t=pos((ec/(N*massv))**2-1); P=massv*sqrt(t)
        rho,pr,Sq=matter(q,nu,C,w,ec); V,Vq=potential(q); vv=zflux/A
        nuint=u/F+(pr-V)/(2*F)+rr*rr*vv*vv/4
        minF=min(minF,F.bounds()[0]); minA=min(minA,A.bounds()[0]); maxT=max(maxT,t.bounds()[1]); maxV=max(maxV,vv.bounds()[1]); minNu=min(minNu,nuint.bounds()[0])
        A0=4*pi*C*(massv**2*P**3/3+P**5/5)
        A1=4*pi*C*(massv**2*P**3/3+P**5/3+P**7/(35*massv**2)); A2=rho/4
        Vcum+=(b**3-a**3)/3*(W**2*sqrt(F)*A0)
        alpha2+=(b-a)*I.raw(0,Vcum.hi)*(A1/(F*sqrt(F)))
        beta+=(b-a)*I.raw(0,Vcum.hi)*(A2/(F**2*W))
        if refine is not None:
            E=refine(a,b,X,Y,E,C,w,ec,source)
        X=E; a=b
        if (j+1)%100==0:print('mode',n,'accepted',j+1,'r',float(a),flush=True)
    al=sqrt(I.raw(0,alpha2.hi)).bounds()[1]; lower=1-al-beta.bounds()[1]
    print('validated flow',n,steps,'endpoint',X,flush=True)
    print('bounds',n,'F',float(minF),'A',float(minA),'t',float(maxT),'max qprime/r',float(maxV),'min nuprime/r',float(minNu),'a0 lower',float(lower),flush=True)
    assert minF>Q('.999') and minA>Q('.999') and maxT<Q('.1') and maxV<0 and minNu>0
    assert lower>Q('.94')
    return lower
if __name__=='__main__':
    print('J2',J2,'K9',K9,flush=True)
    for n in (3,4):run(n,int(sys.argv[1]) if len(sys.argv)>1 else 400)
    print('PASS: conditional kinetic threshold on both parameter boxes, no matched root')
