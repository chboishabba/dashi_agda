#!/usr/bin/env python3
"""Fixed-count order-twist^2 monopole, finite-domain W52 reference."""
import numpy as np
from scipy.integrate import solve_bvp, simpson
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base
import check_engineered_gravity_w52_current as cur


def run(n,order=48,tol=1e-7):
    f,mu,L,eps,qe=.1,.2,50.,5e-6,.001
    w=n*n/(n*n+base.beta**2); g2=2*w/f; scale=1e-6
    saved=[]; mags=[]; old=base.solve_bvp; oldc=cur.solve_bvp; oldsolve=base.solve; infos=[]
    def capture(*args,**kw):
        s=old(*args,**kw); saved.append(s); return s
    def capmag(*args,**kw):
        s=oldc(*args,**kw); mags.append(s); return s
    def capinfo(*args,**kw):
        i=oldsolve(*args,**kw); infos.append(i); return i
    base.solve_bvp=capture; cur.solve_bvp=capmag; base.solve=capinfo
    try: cur.run(n)
    finally: base.solve_bvp=old; cur.solve_bvp=oldc; base.solve=oldsolve
    bg,=saved; mag,=mags; info,=infos; C=info['C']; alpha=base.alpha
    nodes,weights=leggauss(order); x=(nodes+1)/2; weights=weights/2
    ec=np.exp(-qe/np.sqrt(6))*np.sqrt(1-w+w/(1+np.expm1(alpha*qe)/f)**2)
    pol=np.polynomial.polynomial
    def profile(r,ext):
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps)
        q,v,m,nu=bg.sol(t)[4:] if ext else bg.sol(t)[:4]; q=q*qe; v=v*qe
        a,j=mag.sol(t)[2:] if ext else mag.sol(t)[:2]
        F=1-2*m/r; N=np.exp(nu); b=1+np.expm1(alpha*q)/f; bp=alpha*np.exp(alpha*q)/f; bpp=alpha*bp
        Z=b**3; zz=3*bp/b; ap=j/(N*np.sqrt(F)*Z)
        mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2); frac=(w/b**2)/(1-w+w/b**2); ell=bp/b
        ls=-1/np.sqrt(6)-frac*ell; lt=2*frac*(1-frac)*ell**2-frac*(bpp/b-ell**2)
        mq=mass*ls; mqq=mass*(ls**2+lt)
        J=pol.polyval(b-1,base.coef); Jp=pol.polyval(b-1,pol.polyder(base.coef)); Jpp=pol.polyval(b-1,pol.polyder(base.coef,2))
        fac=mu**2*f*f/(alpha**2*base.J2)*np.exp(-2*alpha*q)
        V=fac*J; Vq=fac*(Jp*bp-2*alpha*J); Vqq=fac*(Jpp*bp**2+Jp*bpp-4*alpha*Jp*bp+4*alpha**2*J)
        pm=np.sqrt(np.maximum((ec/N-mass)*(ec/N+mass),0)); pm=np.zeros_like(pm) if ext else pm
        p=pm[:,None]*x; e=np.sqrt(mass[:,None]**2+p*p); eq=(mass*mq)[:,None]/e
        eqq=(mq*mq+mass*mqq)[:,None]/e-eq*eq/e
        measure=4*np.pi*pm[:,None]*weights*p*p
        d=C*np.maximum(ec-N[:,None]*e,0); dq=-C*N[:,None]*eq; dn=-C*N[:,None]*e
        inte=lambda y:np.sum(measure*y,axis=1)
        h=p*p/(3*e); hq=-h*eq/e
        mom=np.array([inte(d*e),inte(d*h),inte(d*eq),inte(d)])
        mqmom=np.array([inte(dq*e+d*eq),inte(dq*h+d*hq),inte(dq*eq+d*eqq),inte(dq)])
        mnmom=np.array([inte(dn*e),inte(dn*h),inte(dn*eq),inte(dn)])
        rho,pres,S,num=mom
        mr=r*r*(rho+F*v*v/2+V)/2; nr=(m/r**2+r*(pres+F*v*v/2-V)/2)/F; Fr=2*m/r**2-2*mr/r
        UB=g2*Z*(2*a*a/(3*r**4)+F*ap*ap/(3*r*r)); PB=g2*Z*(-2*a*a/(3*r**4)+F*ap*ap/(3*r*r))
        H=2*g2*a/3
        UB2=g2*Z*(4*a*a/(3*r**4)-F*ap*ap/(3*r*r))
        c2=np.array([inte(d*d),inte(2*d*dq),inte(2*d*dn),inte(d*d*p*p)])
        return (q,v,m,nu,F,N,V,Vq,Vqq,mom,mqmom,mnmom,mr,nr,Fr,UB,PB,zz,H,UB2,c2)
    def rhs(r,Y,c,ext,source=True):
        q,v,m,nu,F,N,V,Vq,Vqq,mom,mqmom,mnmom,mr,nr,Fr,UB,PB,zz,H,UB2,c2=profile(r,ext)
        Q,D,M,U=Y[:4]; dF=-2*M/r
        if not source: UB=PB=H=np.zeros_like(r)
        dmom=mqmom*Q+mnmom*U+mom*(c+H/scale)
        dr,dp,dS,dnum=dmom; rho,pres,S,num=mom
        dm=r*r*(dr+dF*v*v/2+F*v*D+Vq*Q+UB/scale)/2
        du=(M/r**2+r*(dp+dF*v*v/2+F*v*D-Vq*Q+PB/scale)/2-nr*dF)/F
        dFr=2*M/r**2-2*dm/r
        dd=(Vqq*Q+dS+zz*UB/scale)/F-(Vq+S)*dF/F**2-(2/r+nr+Fr/(2*F))*D-(du+dFr/(2*F)-Fr*dF/(2*F**2))*v
        count=r*r/np.sqrt(F)*(dnum+num*M/(r*F))
        return np.array([D,dd,dm,du,count])
    def fun(t,Y,p):
        ri=eps+(1-eps)*t; re=1+(L-1)*t
        return np.vstack(((1-eps)*rhs(ri,Y[:5],p[0],False),(L-1)*rhs(re,Y[5:],p[0],True)[:4]))
    def bc(a,b,p):
        # Leading regular center expansion and monopole matching at original edge.
        r=np.array([eps]); P=profile(r,False); Q,D,M,U=a[:4]; F=P[4][0]
        mom,mqm,mnm=P[9][:,0],P[10][:,0],P[11][:,0]; UB,zz,H=P[15][0],P[17][0],P[18][0]
        dmo=mqm*Q+mnm*U+mom*(p[0]+H/scale)
        dc=dmo[0]+P[7][0]*Q+UB/scale
        ds=P[8][0]*Q+dmo[2]+zz*UB/scale
        # Magnetic r^-6 forcing at outer boundary: leading particular scalar tail.
        po=profile(np.array([L]),True); part=-po[17][0]*po[15][0]/(mu*mu*scale)
        return np.r_[D-eps*ds/3,M-eps**3*dc/6,a[4],b[4],b[3],b[:4]-a[5:],b[6]+(mu+1/L)*b[5]-(mu-5/L)*part]
    t=np.linspace(0,1,350); sol=solve_bvp(fun,bc,t,np.zeros((9,len(t))),p=[0.],tol=tol,max_nodes=12000)
    assert sol.success,sol.message
    r=np.linspace(eps,1,4001); y=sol.sol((r-eps)/(1-eps)); P=profile(r,False)
    count=simpson(rhs(r,y[:5],sol.p[0],False)[4],x=r)
    count0=simpson(r*r*P[9][3]/np.sqrt(P[4]),x=r)
    count_rel=abs(count*scale/count0); assert count_rel<1e-9
    edge=sol.sol(1.); Q,D,M,U=edge[:4]*scale; P=profile(np.array([1.]),False); q,v,m,nu,F=P[:5]; nr=P[13]; dnu=rhs(np.array([1.]),edge[:5,None],sol.p[0],False)[3]*scale
    # Inward acceleration monopole at original areal r=1, not shifted surface.
    acc=np.sqrt(F)*np.exp(q/np.sqrt(6))*(nr-v/np.sqrt(6))
    da=np.sqrt(F)*np.exp(q/np.sqrt(6))*(dnu-D/np.sqrt(6)+(Q/np.sqrt(6)-M/F)*(nr-v/np.sqrt(6)))
    # Matched physical Jordan radius: R_J=r exp(-q/sqrt(6)) R.
    drj=Q/np.sqrt(6)/(1-v/np.sqrt(6))
    def accbg(rr,ext):
        B=profile(np.array([rr]),ext)
        return (np.sqrt(B[4])*np.exp(B[0]/np.sqrt(6))*(B[13]-B[1]/np.sqrt(6)))[0]
    apr=[(accbg(1+h,True)-accbg(1-h,False))/(2*h) for h in (1e-4,1e-5)]
    assert abs(apr[0]-apr[1])<1e-5*abs(apr[1])
    daj=da+apr[-1]*drj
    # Quadratic Casimir of the pair: sum f_s^2, canonical phase measure.
    # The common even correction and volume variation are from the monopole;
    # angle-averaged square of odd Lz term = 2 r^2 p^2 / 9.
    P0=profile(r,False); c2=P0[20]; F0=P0[4]; H0=P0[18]
    c2delta=(c2[1]*y[0]+c2[2]*y[3]+2*c2[0]*(sol.p[0]+H0/scale)+c2[0]*y[2]/(r*F0))*scale+2*r*r*c2[3]/9
    dc2=simpson(r*r*c2delta/np.sqrt(F0),x=r)/simpson(r*r*c2[0]/np.sqrt(F0),x=r)
    out=dict(relative_inward_same_jordan_radius=float((daj/acc)[0]),relative_quadratic_casimir=float(dc2),n=n,order=order,tol=tol,dlogC=float(scale*sol.p[0]),dq_center=float(scale*sol.sol(0.)[0]),dq_edge=float(Q),dm_outer=float(scale*edge[7]),relative_mass=float(scale*edge[7]/info['mass_outer']),relative_inward=float((da/acc)[0]),count_error=float(count_rel),residual=float(max(sol.rms_residuals)))
    # Fixed-metric scalar l=2 inverse: not the full stationary metric block.
    def coeff2(r,ext):
        p=profile(r,ext); F,N=p[4],p[5]; weight=r*r*N/np.sqrt(F)
        pot=6/r**2+p[8]+p[10][2]
        source=p[17]*p[19]-p[18]*p[9][2]
        return r*r*N*np.sqrt(F),weight,pot,source/scale
    def rhs2(r,y,ext):
        P,W,pot,src=coeff2(r,ext)
        return np.vstack((y[1]/P,W*(pot*y[0]+src)))
    def fun2(t,y):
        return np.vstack(((1-eps)*rhs2(eps+(1-eps)*t,y[:2],False),(L-1)*rhs2(1+(L-1)*t,y[2:],True)))
    kappa=mu+1/L+(3/(mu*L**2)+6/(mu**2*L**3))/(1+3/(mu*L)+3/(mu*L)**2)
    def bc2(a,b):
        pc=coeff2(np.array([eps]),False)[0][0]; po,_,_,src=coeff2(np.array([L]),True); part=-src[0]/mu**2
        return np.array([a[1]-2*pc*a[0]/eps,b[0]-a[2],b[1]-a[3],b[3]/po[0]+kappa*b[2]-(kappa-6/L)*part])
    so=solve_bvp(fun2,bc2,t,np.zeros((4,len(t))),tol=tol,max_nodes=12000); assert so.success,so.message
    def quadpart(ext):
        rr=np.linspace(1,L,12001) if ext else np.linspace(eps,1,6001); tt=(rr-1)/(L-1) if ext else (rr-eps)/(1-eps)
        yy=so.sol(tt)[2:] if ext else so.sol(tt)[:2]; P,W,pot,src=coeff2(rr,ext)
        return (float(np.min(pot/(6/rr**2+mu**2))),simpson(yy[1]**2/P+W*pot*yy[0]**2,x=rr),simpson(-W*src*yy[0],x=rr),yy[:,0],yy[:,-1],P[0],P[-1],src[-1])
    ai,ei,wi,si,bi,pi,_,_=quadpart(False); ae,ee,we,se,be,_,pe,srce=quadpart(True)
    energy=ei+ee+2*pi*si[0]**2/eps+pe*kappa*be[0]**2
    work=wi+we+pe*(kappa-6/L)*(-srce/mu**2)*be[0]
    err2=abs(energy-work)/max(abs(energy),1e-30)
    assert energy>0 and err2<1e-4
    out.update(q2_edge=float(scale*bi[0]),q2_potential_ratio_min=min(ai,ae),q2_residual=float(max(so.rms_residuals)),q2_energy_error=float(err2))
    print(out,flush=True); return out

if __name__=='__main__':
    for n in (3,4):
        a=run(n,32,1e-6); b=run(n,64,1e-8)
        err=max(abs(a[k]-b[k])/max(abs(b[k]),1e-15) for k in ('dlogC','dq_center','dm_outer','relative_inward','q2_edge','relative_inward_same_jordan_radius','relative_quadratic_casimir'))
        assert err<2e-3,err
        print('refinement',n,err,flush=True)
    print('PASS: matched-count monopole and fixed-metric quadrupole scalar diagnostics')
