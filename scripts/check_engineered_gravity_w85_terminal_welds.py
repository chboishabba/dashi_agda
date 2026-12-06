"""Original W54 angular reconstruction and W84 finite-window massive exterior dual.
Exact symbolic identities and rational bounds; not physical-source admission.
"""
import argparse,json,math
from fractions import Fraction as Fq
from pathlib import Path
import numpy as np
import sympy as s


def angular():
    r,F,n,v,rho,p,S,V,Vq,Vqq,dr,dp,dS,u,up,Q,D,J,Jp,B,Bp,UB,PB,PT=s.symbols('r F n v rho p S V Vq Vqq dr dp dS u up Q D J Jp B Bp UB PB PT',real=True)
    Fr=(1-F)/r-r*(rho+F*v*v/2+V)
    vp=(Vq+S)/F-(2/r+n+Fr/(2*F))*v
    pp=-(rho+p)*n-S*v
    ne=(1-F)/(2*r*F)+r*(p+F*v*v/2-V)/(2*F)
    np_=sum(s.diff(ne,k)*t for k,t in [(r,1),(F,Fr),(p,pp),(v,vp),(V,Vq*v)])
    H=-2*u+J; Hp=-2*up+Jp
    Kp=-2*up+(H-2*u)*n+(H+2*u)/r-2*v*Q+B
    C=Hp/2-Kp
    upp=((dr+3*dp-2*Vq*Q+2*UB)/2+H*(rho+3*p-2*V)/2+F*C*n+6*u/r**2-(Fr/2+2*F/r+2*F*n)*up)/F
    Kpp=-2*upp+(Jp-4*up)*n+(J-4*u)*np_+Jp/r-J/r**2-2*vp*Q-2*v*D+Bp
    T=(rho-p)/2+V; dT=(dr-dp)/2+Vq*Q
    rr=Hp*n/2-Kpp-2*n*up-upp-Fr*(Kp+up)/(2*F)+Hp/r-2*Kp/r+3*H/(r*r*F)
    res=s.factor((F*rr-2*F*v*D-T*H-dT-PB).subs(n,ne))
    a,ap,Z,zq,g2=s.symbols('a ap Z zq g2',real=True)
    app=2*a/(F*r*r)-r*r*p/(F*Z)-(n+Fr/(2*F)+zq*v)*ap
    j=2*g2*Z*F*ap*ap/3; jp=2*g2*Z*((zq*v*F+Fr)*ap*ap+2*F*ap*app)/3
    sub={B:4*g2*Z*a*ap/(3*r*r),Bp:4*g2*Z*((zq*v-2/r)*a*ap+ap*ap+a*app)/(3*r*r),J:j,Jp:jp,UB:g2*Z*(4*a*a/(3*r**4)-F*ap*ap/(3*r*r)),PB:g2*Z*(-4*a*a/(3*r**4)-F*ap*ap/(3*r*r)),PT:4*g2*Z*a*a/(3*r**4)}
    rhon,Sn,Sq=s.symbols('rhon Sn Sq',real=True)
    Hsrc=2*g2*a/3
    matter={dr:rhon*u+(S+Sn)*Q-rho*Hsrc,dp:-(rho+p)*u-S*Q-p*Hsrc,dS:Sn*u+Sq*Q-S*Hsrc}
    rrres=s.factor(res.subs(sub,simultaneous=True).subs(matter,simultaneous=True).subs(n,ne));assert rrres==0
    # Retain signed independent failure if the pressure response is wrong.
    defect=s.Symbol('pressure_defect');assert s.diff(res,dp)==2
    assert s.factor(res.subs(sub,simultaneous=True).subs({**matter,dp:matter[dp]+defect},simultaneous=True).subs(n,ne))==2*defect
    A=r*F*n+r*Fr/2+F
    K=(r*r*(dT+PT)+r*r*F*Kpp/2+(r*r*F*n/2+r*r*Fr/4+2*r*F)*Kp-r*F*Hp/2+r*F*up-(A+s.Rational(3,2))*H-3*u)/2
    DD=(Vqq*Q+dS+zq*UB+H*(Vq+S)+F*C*v-F*up*v+6*Q/r**2-(Fr/2+2*F/r+F*n)*D)/F
    def literal(e):return e.subs(sub,simultaneous=True).subs(matter,simultaneous=True)
    def reduce(e):return s.factor(literal(e).subs(n,ne))
    U2,Q2,Kpred,Kred=map(reduce,(upp,DD,Kp,K))
    flow={r:1,F:Fr,rho:rhon*n+(S+Sn)*v,p:pp,S:Sn*n+Sq*v,V:Vq*v,Vq:Vqq*v,v:vp,a:ap,ap:app,Z:Z*zq*v,u:up,up:U2,Q:D,D:Q2}
    assert s.factor(sum(s.diff(Kred,k)*s.sympify(t).subs(n,ne) for k,t in flow.items())-Kpred)==0
    assert not Kred.has(rhon,Sn,Sq,dr,dp,dS,J,Jp,B,Bp)
    # Actual W75 forcing reduction; eliminate a'' with original W54 Maxwell ODE.
    delta=s.factor(jp/2-j*(n+1/r)-sub[B]); delta_expected=-j*(zq*v/2+2*n+1/r)-2*g2*r*r*p*ap/3
    assert s.factor(delta-delta_expected)==0
    aa=(rhon-3*(rho+p))/2-(rho+3*p-2*V)+4*F*n*n
    cc=Sn-2*S-2*Vq+4*F*n*v; dd=Vqq+Sq+2*F*v*v
    su=-(rho+3*p)*Hsrc/2+sub[UB]+j*(rho+3*p-2*V)/2+F*delta_expected*n
    sv=-S*Hsrc+zq*sub[UB]+j*(Vq+S)+F*delta_expected*v
    assert s.factor(literal(F*upp)+(Fr/2+2*F/r+F*n)*up-6*u/r**2-aa*u-cc*Q/2-su)==0
    assert s.factor(literal(F*DD)+(Fr/2+2*F/r+F*n)*D-6*Q/r**2-cc*u-dd*Q-sv)==0
    # Regular matched fluid-vacuum surface: algebraic reconstruction needs only
    # continuous r,F,v,V,Vq,p,rho,S,a,ap,Z,u,up,Q,D; response derivatives may jump.
    assert Kred.free_symbols <= {r,F,v,V,Vq,p,rho,S,a,ap,Z,u,up,Q,D,g2}
    return {'rr':'exact_zero','K_derivative':'exact_zero','pressure_defect_multiplier':2,'W75_forcing':'exact_zero','stationary_only':True}


def expneg(x):
    assert 0<=x<=10
    term=Fq(1); total=term
    for k in range(1,102):
        term*=-x/k;total+=term
        if k==100:hi=total
    return total,hi


def meanball(z):
    terms=[3*z**(2*k)/Fq(math.factorial(2*k+1)*(2*k+3)) for k in range(12)]
    lo=sum(terms);ratio=z*z/6;assert ratio<1
    return lo,lo+terms[-1]*ratio/(1-ratio)


def poly(l,z):
    cs=[Fq(math.factorial(2*l-k),math.factorial(l-k)*math.factorial(k)*2**(l-k)) for k in range(l+1)]
    return sum(a*z**k for k,a in enumerate(cs)),sum(k*a*z**(k-1) for k,a in enumerate(cs) if k)


def rootup(x):
    assert x>=0
    d=10**35;return Fq(math.isqrt((x.numerator*d*d)//x.denominator)+1,d)


def transient():
    b=Fq('.138');mu=Fq(16,11);h=Fq('.01');T=Fq('27.5');pts=list(map(Fq,[1,3,-3]));N=24
    M=meanball(mu*h); intervals=[]; coeff=[]
    for l in range(N):
        Pb,Db=poly(l,mu*b);d=(l+1)/b+mu*(1-Db/Pb);assert d>0
        row=[]
        for z in pts:
            r=abs(z);Pr,Dr=poly(l,mu*r);dr=(l+1)/r+mu*(1-Dr/Pr);assert dr>0
            fac=(b/r)**(l+1)*Pr/Pb*dr;el,eh=expneg(mu*(r-b));lo,hi=fac*el*M[0],fac*eh*M[1]
            row.append((-hi,-lo) if z<0 and l%2 else (lo,hi))
        intervals.append(row);coeff.append(Fq(2*l+1)/(b*b*d))
    # Numeric proposal only, the signed dual is rounded to exact rationals.
    K=np.zeros((3,3))
    for row,k in zip(intervals,coeff):
        x=np.array([float((lo+hi)/2) for lo,hi in row]);K+=float(k)*np.outer(x,x)
    target=np.array([1.,1.,0.]);v=np.linalg.solve(K,target);v/=max(abs(v));lam=[Fq(round(x*10**10),10**10) for x in v]
    upper=Fq(0)
    for row,k in zip(intervals,coeff):
        lo=sum(min(a*l,a*u) for a,(l,u) in zip(lam,row));hi=sum(max(a*l,a*u) for a,(l,u) in zip(lam,row));upper+=k*max(lo*lo,hi*hi)
    # Exact analytic PSD tail bound: each diagonal <= massless tail times
    # M^2(1+mu*r/(N+1))^2. Sum diagonal bounds then multiply ||lambda||^2.
    trace=Fq(0)
    for z in pts:
        r=abs(z);x=(b/r)**2;tail=(1+3*x)/(1-x)**3-sum((l+1)*(2*l+1)*x**l for l in range(N));assert tail>=0
        trace+=b/r**4*tail*M[1]**2*(1+mu*r/(N+1))**2
    tail=trace*sum(a*a for a in lam);upper+=tail
    # chi=30*t^2*(T-t)^2/T^5, chi'' L1 <=60/T^2, zero chi and chi' ends.
    t,tt=s.symbols('t T',positive=True);chi=30*t*t*(tt-t)**2/tt**5
    assert s.integrate(chi,(t,0,tt))==1 and all(z==0 for z in (chi.subs(t,0),chi.subs(t,tt),s.diff(chi,t).subs(t,0),s.diff(chi,t).subs(t,tt)))
    eps=Fq(60)/(299792458**2*mu**2*T*T)
    err=eps*rootup(3*sum(a*a for a in lam)/h**3)
    y=Fq('9.80665')/200;num=y*(lam[0]+lam[1]);assert num!=0
    norm=rootup(upper);G=Fq('6.67430e-11')
    lower=Fq(3)/(2*G)*num*num/(norm+err)**2;static=Fq(3)/(2*G)*num*num/norm**2
    # Return a downward decimal rational certificate, not an approximate optimum.
    floor=lambda a:a.numerator//a.denominator
    return {'radius_m':str(b),'mu_per_m':str(mu),'aperture_radius_m':str(h),'duration_s':str(T),'dual':[str(a) for a in lam],'modes':N,'tail_upper':float(tail),'dual_gram_upper':float(upper),'window_correction':float(err),'static_lower_J_integer':str(floor(static)),'transient_sup_energy_lower_J_integer':str(floor(lower)),'physical_admission':False}


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--receipt',required=True);args=p.parse_args()
    result={'angular':angular(),'transient':transient(),'physical_admission':False};data=json.dumps(result,indent=2)+'\n';Path(args.receipt).write_text(data);print(data,end='')
