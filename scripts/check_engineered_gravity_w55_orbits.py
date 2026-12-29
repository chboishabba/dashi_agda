#!/usr/bin/env python3
"""Fixed-metric scalar energy-Casimir with invariant orbit projection diagnostics."""
import numpy as np
from scipy.optimize import brentq, minimize_scalar
from scipy.integrate import simpson
from scipy.linalg import eigvalsh
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base


def run(n,order):
    f,mu,L,eps,qe=.1,.2,50.,5e-6,.001
    w=n*n/(n*n+base.beta**2); alpha=base.alpha
    old=base.solve_bvp; saved=[]
    def capture(*a,**kw):
        s=old(*a,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=L,tol=1e-8,order=64,eps=eps)
    finally: base.solve_bvp=old
    sol,=saved; C=info['C']; pol=np.polynomial.polynomial
    def profile(r):
        r=np.atleast_1d(r); y=np.empty((4,len(r))); inside=r<=1
        y[:,inside]=sol.sol((np.maximum(r[inside],eps)-eps)/(1-eps))[:4]
        y[:,~inside]=sol.sol((r[~inside]-1)/(L-1))[4:]
        q,v,m,nu=y; q*=qe; v*=qe; F=1-2*m/np.maximum(r,eps); N=np.exp(nu)
        b=1+np.expm1(alpha*q)/f; bp=alpha*np.exp(alpha*q)/f
        mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2)
        frac=w/b**2/(1-w+w/b**2); j=bp/b
        ls=-1/np.sqrt(6)-frac*j; lt=2*frac*(1-frac)*j*j-frac*(alpha*j-j*j)
        mq=mass*ls; mqq=mass*(ls*ls+lt)
        J=pol.polyval(b-1,base.coef); Jp=pol.polyval(b-1,pol.polyder(base.coef)); Jpp=pol.polyval(b-1,pol.polyder(base.coef,2))
        Vqq=mu**2*f*f/(alpha*alpha*base.J2)*np.exp(-2*alpha*q)*(Jpp*bp*bp+Jp*alpha*bp-4*alpha*Jp*bp+4*alpha*alpha*J)
        return F,N,mass,mq,mqq,Vqq
    def gauss(k,a,b):
        x,w=leggauss(k); return a+(b-a)*(x+1)/2,w*(b-a)/2
    ec=profile([1.])[2][0]; emin=(profile([eps])[1]*profile([eps])[2])[0]
    es,ew=gauss(order,emin,ec); xs,xw=gauss(order,0,1); th,tw=gauss(order*2,0,np.pi)
    scales=np.array([.4,.8,1.6])
    def shapes(r,l):
        r=np.asarray(r); g=np.exp(-(r[:,None]/scales)**2); t=r[:,None]/6
        cut=(1-t*t)**3; eta=r[:,None]**l*g*cut
        d=(l*r[:,None]**(l-1) if l else np.zeros_like(t))*g*cut+r[:,None]**l*g*(-2*r[:,None]/scales**2*cut-r[:,None]/6*(1-t*t)**2)
        return eta,d
    # direct momentum integration of the unrestricted response and field block
    r=np.linspace(eps,6,6001); F,N,m,mq,mqq,Vqq=profile(r); W=N/np.sqrt(F)
    x,wx=gauss(64,0,1); pm=np.sqrt(np.maximum((ec/N-m)*(ec/N+m),0)); pm[r>1]=0
    p=pm[:,None]*x; e=np.sqrt(m[:,None]**2+p*p)
    eq=(m*mq)[:,None]/e; eqq=(mq*mq+m*mqq)[:,None]/e-eq*eq/e
    measure=4*np.pi*pm[:,None]*wx*p*p; dist=C*np.maximum(ec-N[:,None]*e,0)
    resp=np.sum(measure*C*N[:,None]**2*eq*eq,axis=1)
    direct=np.sum(measure*dist*eqq,axis=1)
    states={}
    for l in (0,2):
        eta,d=shapes(r,l); fac=4*np.pi/(2*l+1)
        outer=lambda a,b:a[:,:,None]*b[:,None,:]
        integrate=lambda z:fac*simpson(z,x=r,axis=0)
        G=integrate((r*r*W*F)[:,None,None]*outer(d,d)+(W*(l*(l+1)+r*r*(Vqq+direct)))[:,None,None]*outer(eta,eta))
        K=integrate((r*r/np.sqrt(F)*resp)[:,None,None]*outer(eta,eta))
        norm=integrate((r*r*W*F)[:,None,None]*outer(d,d)+(W*(l*(l+1)+r*r*mu*mu))[:,None,None]*outer(eta,eta))
        states[l]=[G,K,norm,np.zeros((3,3)),np.zeros((3,3))]
    for E,we in zip(es,ew):
        def ell2(r):
            _,N,m,*_=profile([r]); return r*r*((E/N[0])**2-m[0]**2)
        rc=brentq(lambda r:profile([r])[1][0]*profile([r])[2][0]-E,eps,1,xtol=1e-13)
        opt=minimize_scalar(lambda r:-ell2(r),bounds=(eps,rc),method='bounded',options={'xatol':1e-13})
        assert opt.success and -opt.fun>0
        lm2=-opt.fun; rm=opt.x
        for x,wx in zip(xs,xw):
            ell_sq=lm2*x
            a=brentq(lambda r:ell2(r)-ell_sq,eps,rm,xtol=1e-14)
            b=brentq(lambda r:ell2(r)-ell_sq,rm,rc,xtol=1e-14)
            rr=(a+b)/2-(b-a)/2*np.cos(th); dr=(b-a)/2*np.sin(th)
            F,N,m,mq,*_=profile(rr); ee=E/N
            pr2=(ee*ee-m*m)-ell_sq/(rr*rr)
            assert min(pr2)>0
            wt=tw*dr*ee/(N*np.sqrt(F*pr2)); T=sum(wt)
            for l in (0,2):
                eta,_=shapes(rr,l); h=(N*m*mq/ee)[:,None]*eta
                # L dL = lm2 dx/2, orientational average P_l^2=1/(2l+1)
                factor=16*np.pi**2*C*we*wx*lm2/2/(2*l+1)
                M=states[l]; avg=wt@h/T
                M[3]+=factor*(h.T@(wt[:,None]*h))
                M[4]+=factor*T*np.outer(avg,avg)*(1 if l==0 else .25)
    for l,(G,K,norm,Korb,P) in states.items():
        rel=np.linalg.norm(K-Korb)/np.linalg.norm(K)
        assert rel<.015,rel
        assert np.min(eigvalsh(P))>-1e-10*np.linalg.norm(P)
        assert np.min(eigvalsh(Korb-P))>-1e-10*np.linalg.norm(Korb)
        print('mode',n,'order',order,'l',l,'measure_error',rel,'projection_ratios',eigvalsh(P,Korb),'unrestricted',eigvalsh(G-K,norm),'projected_lower',eigvalsh(G-K+P,norm),flush=True)
    return states

if __name__=='__main__':
    for n in (3,4):
        a=run(n,16); b=run(n,32)
        for l in (0,2):
            err=np.linalg.norm(a[l][4]-b[l][4])/np.linalg.norm(b[l][4]); assert err<.02
            print('projection refinement',n,l,err,flush=True)
    print('PASS: orbit measure, invariant projection bounds and fixed-metric Ritz comparison')
