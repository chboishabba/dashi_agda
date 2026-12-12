#!/usr/bin/env python3
"""Static l=2 coupled metric/scalar response in W52 stationary ensemble."""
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
        app=2*a/(F*r*r)-r*r*pres/(F*Z)-(nr+Fr/(2*F)+zz*v)*ap
        A=g2*Z/scale
        j2=2*A*F*ap*ap/3
        jp=2*A*((zz*v*F+Fr)*ap*ap+2*F*ap*app)/3
        cross=4*A*a*ap/(3*r*r)
        crossp=4*A*((zz*v-2/r)*a*ap+ap*ap+a*app)/(3*r*r)
        PB2=A*(-4*a*a/(3*r**4)-F*ap*ap/(3*r*r))
        PT2=4*A*a*a/(3*r**4)
        npp=bg.sol(t,2)[7 if ext else 3]/((L-1) if ext else (1-eps))**2
        vprime=(Vq+S)/F-(2/r+nr+Fr/(2*F))*v
        return (q,v,F,V,Vq,Vqq,mom,mqmom,mnmom,nr,Fr,zz,H/scale,UB2/scale,j2,jp,cross,crossp,PB2,PT2,npp,vprime)
    def evaleq(r,Y,ext,source=True):
        q,v,F,V,Vq,Vqq,mom,mqmom,mnmom,nr,Fr,zz,Hsrc,UB2,J,Jp,B,Bp,PB2,PT2,npp,vprime=profile(r,ext)
        if not source:
            Hsrc,UB2,J,Jp,B,Bp,PB2,PT2=[np.zeros_like(r) for _ in range(8)]
        u,up,Q,D=Y; rho,p,S,num=mom
        dr,dp,dS,_=mqmom*Q+mnmom*u-mom*Hsrc
        H=-2*u+J; Hp=-2*up+Jp
        Kp=-2*up+(H-2*u)*nr+(H+2*u)/r-2*v*Q+B
        C=Hp/2-Kp
        upp=( (dr+3*dp-2*Vq*Q+2*UB2)/2+H*(rho+3*p-2*V)/2+F*C*nr+6*u/r**2-(Fr/2+2*F/r+2*F*nr)*up)/F
        DD=(Vqq*Q+dS+zz*UB2+H*(Vq+S)+F*C*v-F*up*v+6*Q/r**2-(Fr/2+2*F/r+F*nr)*D)/F
        Kpp=-2*upp+(Jp-4*up)*nr+(J-4*u)*npp+Jp/r-J/r**2-2*vprime*Q-2*v*D+Bp
        T=(rho-p)/2+V; dT=(dr-dp)/2+Vq*Q
        A=r*F*nr+r*Fr/2+F
        K=(r*r*(dT+PT2)+r*r*F*Kpp/2+(r*r*F*nr/2+r*r*Fr/4+2*r*F)*Kp-r*F*Hp/2+r*F*up-(A+1.5)*H-3*u)/2
        rr=Hp*nr/2-Kpp-2*nr*up-upp-Fr*(Kp+up)/(2*F)+Hp/r-2*Kp/r+3*H/(r*r*F)
        rr_rhs=2*v*D+(T*H+dT+PB2)/F
        return np.array([up,upp,D,DD]),K,Kp,rr,rr_rhs,H
    def fun(t,Y):
        return np.vstack(((1-eps)*evaleq(eps+(1-eps)*t,Y[:4],False)[0],(L-1)*evaleq(1+(L-1)*t,Y[4:],True)[0]))
    kappa=mu+1/L+(3/(mu*L**2)+6/(mu**2*L**3))/(1+3/(mu*L)+3/(mu*L)**2)
    p=profile(np.array([L]),True); u_part=p[13][0]*L*L/6; q_part=-p[11][0]*p[13][0]/mu**2
    def bc(a,b):
        return np.r_[a[1]-2*a[0]/eps,a[3]-2*a[2]/eps,b[:4]-a[4:],b[5]+3*b[4]/L+u_part/L,b[7]+kappa*b[6]-(kappa-6/L)*q_part]
    t=np.linspace(0,1,300); sol=solve_bvp(fun,bc,t,np.zeros((8,len(t))),tol=tol,max_nodes=16000)
    assert sol.success,sol.message
    diag=[]
    for ext in (False,True):
        r=np.linspace(1.0001,L-.0001,3000) if ext else np.linspace(.01,.9999,3000)
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps)
        Y=sol.sol(t)[4:] if ext else sol.sol(t)[:4]
        _,K,Kp,rr,rrhs,H=evaleq(r,Y,ext)
        # Differentiate independently reconstructed angular trace solution using centered differences.
        d=1e-5
        def reconstruct(r0):
            t0=(r0-1)/(L-1) if ext else (r0-eps)/(1-eps)
            Y0=sol.sol(t0)[4:] if ext else sol.sol(t0)[:4]
            return evaleq(r0,Y0,ext)[1]
        diff=(reconstruct(r+d)-reconstruct(r-d))/(2*d)
        kr=np.max(abs(diff-Kp))/max(np.max(abs(Kp)),1e-30)
        rrerr=np.max(abs(rr-rrhs))/max(np.max(abs(rr)),np.max(abs(rrhs)),1e-30)
        diag.append((kr,rrerr))
    # Independent homogeneous Dirichlet-to-Neumann interface test.
    maps=[]
    for ext in (False,True):
        lo,hi=(1.,L) if ext else (eps,1.)
        cols=[]
        for e in np.eye(2):
            def fh(r,y): return evaleq(r,y,ext,False)[0]
            def bh(a,b):
                if ext:return np.r_[a[[0,2]]-e,b[1]+3*b[0]/L,b[3]+kappa*b[2]]
                return np.r_[a[1]-2*a[0]/eps,a[3]-2*a[2]/eps,b[[0,2]]-e]
            rr=np.linspace(lo,hi,250); hs=solve_bvp(fh,bh,rr,np.zeros((4,len(rr))),tol=tol,max_nodes=16000)
            assert hs.success,hs.message
            cols.append(hs.sol(1.)[[1,3]])
        maps.append(np.column_stack(cols))
    jump=maps[0]-maps[1]; sig=np.linalg.svd(jump,compute_uv=False)
    assert sig[-1]>1 and max(z[0] for z in diag)<1e-4 and max(z[1] for z in diag)<1e-6
    edge=sol.sol(1.)[:4,None]; _,K,_,_,_,H=evaleq(np.array([1.]),edge,False)
    result=dict(n=n,tol=tol,order=order,lapse_edge=float(scale*edge[0,0]),scalar_edge=float(scale*edge[2,0]),H_edge=float(scale*H[0]),K_edge=float(scale*K[0]),residual=float(max(sol.rms_residuals)),constraints=diag,interface_singular_values=sig.tolist())
    print(result,flush=True)
    return result
if __name__=='__main__':
    for n in (3,4):
        a=run(n,32,1e-6); b=run(n,64,1e-8)
        print('refinement',n,max(abs(a[k]-b[k])/max(abs(b[k]),1e-20) for k in ('lapse_edge','scalar_edge','H_edge','K_edge')),flush=True)
    print('PASS: coupled finite-domain quadrupole, independent rr and reconstruction checks, interface inverse')
