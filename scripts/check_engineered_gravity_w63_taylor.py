#!/usr/bin/env python3
"""Validated first source-derivative correction to the W63 integral endpoint."""
from check_engineered_gravity_w63_fastflow import *

def intersect(a,b):return I.raw(max(a.lo,b.lo),min(a.hi,b.hi))

def source_derivative(r,X,C,w,ec,source):
    q,nu,u,zf=X; N=ex(nu); F=1-2*r*r*u; A=N*sqrt(F); W=N/sqrt(F); v=zf/A
    g=source(r,X); qp=r*g[0]; np=r*g[1]; up=3*(g[2]-u)/r; zp=3*(g[3]-zf)/r
    Fp=-4*r*u-2*r*r*up; Ap=np+Fp/(2*F); Wp=np-Fp/(2*F); vp=zp/A-v*Ap
    E=ex(alpha*q); b=1+(E-1)/f; bp=alpha*E/f; j=bp/b; kk=w/b**2; frac=kk/(1-w+kk)
    m,mq=mass(q,w); ls=-alpha/2-frac*j; lt=2*frac*(1-frac)*j*j-frac*(alpha*j-j*j); mqq=m*(ls*ls+lt)
    mp=mq*qp; mqp=mqq*qp
    s2=(ec/(N*m))**2; t=pos(s2-1); tp=-2*s2*(np+mp/m)
    if s2.hi<=S:tp=I(0)
    elif s2.lo<S:tp=hull(tp,I(0))
    # Derivative of the moment prefactor t^(5/2) is regular at the cutoff.
    P=4*pi*C*N*m**5; Pp=P*(np+5*mp/m); tt=t*t*sqrt(t); ttp=Q(5,2)*t*sqrt(t)*tp
    a,c,d=[poly(vv,t)+I(-ee,ee) for vv,ee in zip(coef,err)]
    def derr(j):return T**15*(Q(16*19)/(1-T)+35*T/(1-T)**2+T*(1+T)/(1-T)**3)/(j+1)
    ap,cp,dp=[(poly([k*vv[k] for k in range(1,len(vv))],t)+I(-derr(j),derr(j)))*tp for j,vv in zip((2,4,2),coef)]
    H=P*tt; Hp=Pp*tt+P*ttp
    rho=H*a; rhop=Hp*a+H*ap
    pr=H*t*c/3; prp=(Hp*t*c+H*tp*c+H*t*cp)/3
    Sq=H*mq/m*d; Sqp=Hp*mq/m*d+H*(mqp/m-mq*mp/m**2)*d+H*mq/m*dp
    V,Vq=potential(q); db=b-1
    # Second derivative of the exact tuned numerator P(d), using Taylor remainder.
    P0=poly(k[2:],db)*db**2+K9*db**9
    P1=poly([i*k[i] for i in range(2,9)],db)*db+9*K9*db**8
    P2=poly([i*(i-1)*k[i] for i in range(2,9)],db)+72*K9*db**7
    J0=P0/b**4; Jp=P1/b**4-4*J0/b; Jpp=P2/b**4-8*P1/b**5+20*P0/b**6
    fac=fac0*ex(-2*alpha*q); Vqq=fac*(Jpp*bp**2-3*alpha*Jp*bp+4*alpha**2*J0)
    Vp=Vq*qp; Vqp=Vqq*qp
    g1p=up/F-u*Fp/F**2+(prp-Vp)/(2*F)-(pr-V)*Fp/(2*F**2)+r*v*v/2+r*r*v*vp/2
    g2p=(rhop+Fp*r*r*v*v/2+F*r*v*v+F*r*r*v*vp+Vp)/6
    g3p=W*(Wp*(Sq+Vq)+Sqp+Vqp)/3
    return [vp,g1p,g2p,g3p]

def refine(a,b,X,Y,E,C,w,ec,source):
    if a==0:return E
    ga=source(I(a),X); dg=source_derivative(I(a,b),Y,C,w,ec,source)
    dt=(b*b-a*a)/2; lam=(a/b)**3
    w1=(b**3-a**3)/3-a*dt
    w2=3*(b**4-a**4)/(4*b**3)-a*(1-lam)
    assert w1>=0 and w2>=0
    R=[X[0]+dt*ga[0]+w1*dg[0],X[1]+dt*ga[1]+w1*dg[1],lam*X[2]+(1-lam)*ga[2]+w2*dg[2],lam*X[3]+(1-lam)*ga[3]+w2*dg[3]]
    return [intersect(a,b) for a,b in zip(E,R)]

if __name__=='__main__':
    for n in (3,4):run(n,int(sys.argv[1]) if len(sys.argv)>1 else 400,refine)
    print('PASS: derivative-corrected validated cell endpoint enclosures')
