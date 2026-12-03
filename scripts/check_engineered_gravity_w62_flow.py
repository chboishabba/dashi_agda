#!/usr/bin/env python3
"""Validated cellwise integral tubes for regular interior variables (partial flow)."""
from math import isqrt
from check_engineered_gravity_w59_vacuum import I,Q,S,alpha,z,J,J2,expneg
from check_engineered_gravity_w61_moments import coefficients,remainder

def sqrt(x):
    assert x.lo>=0
    l=isqrt(x.lo*S); h=isqrt(x.hi*S)
    return I(Q(l,S),Q(h+(h*h<x.hi*S),S))
def hull(a,b):return I(Q(min(a.lo,b.lo),S),Q(max(a.hi,b.hi),S))
def contains(a,b):return a.lo<b.lo and b.hi<a.hi
def inflate(a):
    l,h=a.bounds(); d=(h-l)/10+Q('1e-26');return I(l-d,h+d)
def ex(x):
    l,h=x.bounds()
    def val(a):return 1/expneg(I(a)) if a>=0 else expneg(I(-a))
    return I(val(l).bounds()[0],val(h).bounds()[1])
def pos(x):return I(Q(max(0,x.lo),S),Q(max(0,x.hi),S))
def poly(c,x):
    a=I(0)
    for v in reversed(c):a=a*x+v
    return a
# Machin formula with alternating arctangent remainders.
def atan_inv(k):
    a=sum(Q((-1)**j,(2*j+1)*k**(2*j+1)) for j in range(32))
    return I(a,a+Q(1,65*k**65))
pi=16*atan_inv(5)-4*atan_inv(239)
f=Q('.1'); mu=Q('.2'); qe=Q('.001')
coef=[coefficients(j,a) for j,a in ((2,Q(1,2)),(4,Q(-1,2)),(2,Q(-1,2)))]; err=[remainder(j,16,Q('.1')) for j in (2,4,2)]
def mass(q,w):
    b=1+(ex(alpha*q)-1)/f; k=w/b**2; m=ex(-alpha*q/2)*sqrt(1-w+k)
    mq=-m*(alpha/2+alpha*ex(alpha*q)/(f*b)*k/(1-w+k))
    return m,mq

def matter(q,nu,C,w,ec):
    m,mq=mass(q,w); N=ex(nu); t=pos((ec/(N*m))**2-1)
    assert t.hi<=Q('.1')*S,('cutoff',t)
    p=4*pi*C*N*m**5*t**2*sqrt(t); a,b,c=[poly(v,t)+I(-e,e) for v,e in zip(coef,err)]
    return p*a,p*t*b/3,p*mq/m*c

def potential(q):
    b=1+(ex(alpha*q)-1)/f; bp=alpha*ex(alpha*q)/f; j,jp,_=J(b)
    fac=mu**2*f*f/(alpha**2*J2)*ex(-2*alpha*q)
    return fac*j,fac*(jp*bp-2*alpha*j)

def run(n,steps=100):
    # Small fixed central parameter boxes around W61 estimates, not root boxes.
    q0,nu0,C=([I('.00384972394','.00384972396'),I('-.000177297453','-.000177297451'),I('24.82456764','24.82456767')] if n==3 else [I('.00384976149','.00384976152'),I('-.000176694434','-.000176694430'),I('24.53569579','24.53569583')])
    w=n*n/(n*n+(z/(2*pi))**2); ec=mass(I(qe),w)[0]
    rho,p,Sq=matter(q0,nu0,C,w,ec); V,Vq=potential(q0)
    # u=m/r^3, zflux=A*q'/r, A=N sqrt(F). Their center limits.
    X=[q0,nu0,(rho+V)/6,ex(nu0)*(Sq+Vq)/3]
    def source(r,X):
        q,nu,u,zflux=X; F=1-2*r*r*u; assert F.lo>0
        N=ex(nu); A=N*sqrt(F); W=N/sqrt(F); v=zflux/A
        rho,p,Sq=matter(q,nu,C,w,ec); V,Vq=potential(q)
        return [v,u/F+(p-V)/(2*F)+r*r*v*v/4,(rho+F*r*r*v*v/2+V)/6,W*(Sq+Vq)/3]
    a=Q(0); accepted=0; Vcum=Q(0); alpha2=Q(0); beta=Q(0); minF=Q(1); minA=Q(1); maxT=Q(0); maxV=Q(-1); minNu=Q(1)
    for j in range(steps):
        b=Q(j+1,steps); rr=I(a,b); dt=(b*b-a*a)/2; lam=(a/b)**3
        def endpoint(Y):
            g=source(rr,Y)
            return [X[0]+dt*g[0],X[1]+dt*g[1],lam*X[2]+(1-lam)*g[2],lam*X[3]+(1-lam)*g[3]]
        Y=[inflate(t) for t in X]
        try:
            for it in range(40):
                E=endpoint(Y); tube=[hull(x,e) for x,e in zip(X,E)]
                if all(contains(y,t) for y,t in zip(Y,tube)):break
                Y=[y if contains(y,t) else inflate(hull(y,t)) for y,t in zip(Y,tube)]
            else: raise ValueError(('tube failed inclusion',Y,tube))
        except (AssertionError,ValueError) as exc:
            print('STOP',n,'at',float(a),'next cell',float(b),str(exc),flush=True);break
        # Validated endpoint from entire tube. A first-exit argument justifies
        # the tube, with regular center existence supplied by W59.
        # Enclose coefficient bounds on the accepted tube, not just its endpoint.
        q,nu,u,zflux=Y; F=1-2*rr*rr*u; N=ex(nu); W=N/sqrt(F); A=N*sqrt(F)
        massv,_=mass(q,w); t=pos((ec/(N*massv))**2-1); P=massv*sqrt(t)
        rho,pr,Sq=matter(q,nu,C,w,ec); V,Vq=potential(q); vv=zflux/A
        nuint=u/F+(pr-V)/(2*F)+rr*rr*vv*vv/4
        minF=min(minF,F.bounds()[0]); minA=min(minA,A.bounds()[0]); maxT=max(maxT,t.bounds()[1]); maxV=max(maxV,vv.bounds()[1]); minNu=min(minNu,nuint.bounds()[0])
        A0=4*pi*C*(massv**2*P**3/3+P**5/5)
        A1=4*pi*C*(massv**2*P**3/3+P**5/3+P**7/(35*massv**2))
        A2=rho/4
        Vcum+=(b**3-a**3)/3*(W**2*sqrt(F)*A0).bounds()[1]
        alpha2+=(b-a)*Vcum*(A1/(F*sqrt(F))).bounds()[1]
        beta+=(b-a)*Vcum*(A2/(F**2*W)).bounds()[1]
        X=E; a=b; accepted+=1
        if j%10==9 or j==0:print('mode',n,'accepted',accepted,'r',float(a),'q,nu,u,zflux',X,flush=True)
    al=sqrt(I(alpha2)).bounds()[1]; lower=1-al-beta
    print('validated flow',n,accepted,steps,'endpoint',X,flush=True)
    print('coefficient bounds',n,'minF',float(minF),'minA',float(minA),'maxT',float(maxT),'max qprime/r',float(maxV),'min nuprime/r',float(minNu),'alpha upper',float(al),'beta upper',float(beta),'a0 lower',float(lower),flush=True)
    assert minF>Q('.999') and minA>Q('.999') and maxT<Q('.1') and maxV<0 and minNu>0
    return a
if __name__=='__main__':
    for n in (3,4):
        assert run(n)==1
    print('PASS: validated entire finite interior flow and coefficient bounds on selected parameter boxes; global matching NOT certified')
