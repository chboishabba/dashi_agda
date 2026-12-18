#!/usr/bin/env python3
"""Radial gravitational mixed-block Schur lower bound, sampled scalar subspaces."""
import numpy as np
from scipy.integrate import cumulative_trapezoid as cum, simpson
from scipy.interpolate import CubicSpline
from scipy.optimize import brentq, minimize_scalar
from scipy.linalg import eigvalsh
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base


def run(n,order,nr):
    f,mu,L,eps,qe=.1,.2,50.,5e-6,.001
    w=n*n/(n*n+base.beta**2); a=base.alpha
    old=base.solve_bvp; saved=[]
    def capture(*args,**kw):
        s=old(*args,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=L,tol=1e-8,order=64,eps=eps)
    finally: base.solve_bvp=old
    sol,=saved; C=info['C']; pol=np.polynomial.polynomial
    def profile(r):
        r=np.atleast_1d(r); y=np.empty((4,len(r))); inside=r<=1
        y[:,inside]=sol.sol((np.maximum(r[inside],eps)-eps)/(1-eps))[:4]
        y[:,~inside]=sol.sol((r[~inside]-1)/(L-1))[4:]
        q,v,M,nu=y; q*=qe; v*=qe; F=1-2*M/np.maximum(r,eps); N=np.exp(nu)
        b=1+np.expm1(a*q)/f; bp=a*np.exp(a*q)/f; j=bp/b
        m=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2); frac=(w/b**2)/(1-w+w/b**2)
        ls=-1/np.sqrt(6)-frac*j; lt=2*frac*(1-frac)*j*j-frac*(a*j-j*j)
        mq=m*ls; mqq=m*(ls*ls+lt)
        J=pol.polyval(b-1,base.coef); Jp=pol.polyval(b-1,pol.polyder(base.coef)); Jpp=pol.polyval(b-1,pol.polyder(base.coef,2))
        sc=mu*mu*f*f/(a*a*base.J2)*np.exp(-2*a*q)
        Vq=sc*(Jp*bp-2*a*J); Vqq=sc*(Jpp*bp*bp+Jp*a*bp-4*a*Jp*bp+4*a*a*J)
        return F,N,m,mq,mqq,v,Vq,Vqq
    def gauss(k,l,h):
        x,w=leggauss(k); return l+(h-l)*(x+1)/2,w*(h-l)/2
    # A uniform interior grid, separate exterior grid, exact matter edge.
    r=np.r_[np.linspace(eps,1,nr),np.linspace(1,6,nr)[1:]]
    F,N,m,mq,mqq,qp,Vq,Vqq=profile(r); W=N/np.sqrt(F)
    ec=profile([1.])[2][0]; pm=np.sqrt(np.maximum((ec/N-m)*(ec/N+m),0)); pm[r>1]=0
    x,wx=gauss(24,0,1); z,wz=gauss(12,-1,1)
    p=pm[:,None,None]*x[None,:,None]; pr2=p*p*z[None,None,:]**2
    e=np.sqrt(m[:,None,None]**2+p*p); aa=(m*mq)[:,None,None]/e
    eeqq=(mq*mq+m*mqq)[:,None,None]/e-aa*aa/e
    measure=2*np.pi*pm[:,None,None]*p*p*wx[None,:,None]*wz[None,None,:]
    dist=C*np.maximum(ec-N[:,None,None]*e,0); integ=lambda x:np.sum(measure*x,axis=(1,2))
    S=integ(dist*aa); Eqq=integ(dist*eeqq)
    J=integ(dist*aa*(1-pr2/e**2)); A0=integ(C*e*e); A1=integ(C*(e+pr2/e)**2); A2=integ(dist*(e*e-pr2)**2/(4*e**3))
    k2=cum(r*r*W*W*np.sqrt(F)*A0,r,initial=0)/(r*r*F*F*W*W)
    alpha=np.sqrt(simpson(r*r*W*W*np.sqrt(F)*k2*A1,x=r)); beta=simpson(r*r*W*k2*A2,x=r); a0=1-alpha-beta
    assert a0>0
    scales=np.array([.4,.8,1.6]); g=np.exp(-(r[:,None]/scales)**2); t=r[:,None]/6; cut=(1-t*t)**3
    eta=g*cut; ep=g*(-2*r[:,None]/scales**2*cut-r[:,None]/6*(1-t*t)**2)
    vol=r*r*W
    U=-cum(vol[:,None]*((S+Vq)[:,None]*eta+(F*qp)[:,None]*ep),r,axis=0,initial=0)/(r*F*W)[:,None]
    T=J[:,None]*eta+2*(F*qp)[:,None]*ep
    adj_src=(r/F)[:,None]*(T-2*A2[:,None]*U)
    tail=-cum(adj_src[::-1],r[::-1],axis=0,initial=0)[::-1]
    sym=lambda x,y:(x[:,:,None]*y[:,None,:]+y[:,:,None]*x[:,None,:])/2
    integrate=lambda x:simpson(x,x=r,axis=0)
    norm=integrate(vol[:,None,None]*(F[:,None,None]*sym(ep,ep)+mu*mu*sym(eta,eta)))
    G=integrate(vol[:,None,None]*(F[:,None,None]*sym(ep,ep)+(Vqq+Eqq)[:,None,None]*sym(eta,eta)+sym(U,T)-A2[:,None,None]*sym(U,U)))
    # Riesz mixed field in kinetic norm C dGamma/(4pi), variable v=d/C.
    def mixed(N,e,aa,pr2,et,uu,tt):
        return N[...,None]*(aa[...,None]*et+uu*(e+pr2/e)[...,None]/2-e[...,None]*tt/2)
    # Local phase measure: build matrix entrywise to limit memory.
    h=mixed(N[:,None,None],e,aa,pr2,eta[:,None,None,:],U[:,None,None,:],tail[:,None,None,:])
    K=np.empty((3,3))
    for i in range(3):
        for j in range(3):K[i,j]=simpson(r*r/np.sqrt(F)*integ(C*h[...,i]*h[...,j]),x=r)
    # Conditional average onto E,L invariants: independent orbit integration.
    eta_i=CubicSpline(r,eta); U_i=CubicSpline(r,U); tail_i=CubicSpline(r,tail)
    es,ew=gauss(order,profile([eps])[1][0]*profile([eps])[2][0],ec); xs,xw=gauss(order,0,1); th,tw=gauss(2*order,0,np.pi)
    P=np.zeros((3,3)); Korb=P.copy()
    for E,we in zip(es,ew):
        def ell2(r):
            _,N,m,*_=profile([r]); return r*r*((E/N[0])**2-m[0]**2)
        rc=brentq(lambda r:profile([r])[1][0]*profile([r])[2][0]-E,eps,1,xtol=1e-13)
        opt=minimize_scalar(lambda r:-ell2(r),bounds=(eps,rc),method='bounded',options={'xatol':1e-13}); assert opt.success
        lm2=-opt.fun
        for x,wx in zip(xs,xw):
            ls=lm2*x; lo=brentq(lambda r:ell2(r)-ls,eps,opt.x,xtol=1e-14); hi=brentq(lambda r:ell2(r)-ls,opt.x,rc,xtol=1e-14)
            rr=(lo+hi)/2-(hi-lo)/2*np.cos(th); dr=(hi-lo)/2*np.sin(th)
            F,N,m,mq,*_=profile(rr); e=E/N; pr2=e*e-m*m-ls/rr**2; assert np.min(pr2)>0
            wt=tw*dr*e/(N*np.sqrt(F*pr2)); total=sum(wt)
            h=mixed(N,e,m*mq/e,pr2,eta_i(rr),U_i(rr),tail_i(rr))
            fac=2*np.pi*C*we*wx*lm2; avg=wt@h/total
            Korb+=fac*(h.T@(wt[:,None]*h)); P+=fac*total*np.outer(avg,avg)
    rel=np.linalg.norm(K-Korb)/np.linalg.norm(K); assert rel<1e-4
    assert np.min(eigvalsh(P))>-1e-10 and np.min(eigvalsh(Korb-P))>-1e-10
    # Use locally integrated K and separate projected P, with a0 from the kinetic bound.
    raw=eigvalsh(G-K/a0,norm); lower=eigvalsh(G-(K-P)/a0,norm)
    print('mode',n,'grid',nr,'orbit order',order,'a0',a0,'measure mismatch',rel,'unprojected bound',raw,'projected bound',lower,flush=True)
    assert lower[0]>0
    return lower

if __name__=='__main__':
    for n in (3,4):
        a=run(n,16,1001); b=run(n,32,2001)
        assert np.max(abs(a-b))<1e-4
    print('PASS: sampled mixed radial Schur lower bound on scalar trial spaces, arbitrary accessible kinetic directions conditional on a0')
