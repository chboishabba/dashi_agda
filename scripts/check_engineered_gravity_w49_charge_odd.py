#!/usr/bin/env python3
"""W49: charge-odd linear response on W48, not nonlinear current equilibrium."""
import json
import numpy as np
from scipy.integrate import solve_bvp, simpson
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w48_einstein_vlasov as base

def check(f,mu,L,eps,order,w=.5):
    saved=[]; original=base.solve_bvp
    def capture(*a,**k):
        s=original(*a,**k); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.run(f,mu,L,1e-7,order,eps=eps,w=w)
    finally: base.solve_bvp=original
    sol,=saved; qe=.01*f
    nodes,weights=leggauss(order); xi=(nodes+1)/2; weights=weights/2
    def profile(r,ext):
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps)
        q,dq,m,nu=sol.sol(t)[4:] if ext else sol.sol(t)[:4]
        q,dq=q*qe,dq*qe; F=1-2*m/r
        b=1+np.expm1(base.alpha*q)/f
        mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2)
        be=1+np.expm1(base.alpha*qe)/f
        ec=np.exp(-qe/np.sqrt(6))*np.sqrt(1-w+w/be**2)
        local=ec*np.exp(-nu); pm=np.sqrt(np.maximum((local-mass)*(local+mass),0))
        p=pm[:,None]*xi; en=np.sqrt(mass[:,None]**2+p*p)
        dist=np.exp(nu[:,None])*np.maximum((pm[:,None]**2-p*p)/(local[:,None]+en),0)
        measure=info['C']*4*np.pi*pm[:,None]*weights*p*p*dist
        pressure=np.sum(measure*p*p/(3*en),axis=1); num=np.sum(measure,axis=1)
        if ext: pressure[:]=0.; num[:]=0.
        return q,dq,F,nu,b**3,pressure,num
    # Normalized dipole response to odd angular-momentum distribution.
    def coeff(r,ext):
        q,dq,F,nu,Z,p,num=profile(r,ext)
        return np.exp(nu)*np.sqrt(F)*Z,2*np.exp(nu)*Z/np.sqrt(F),np.exp(nu)*r*r*p/np.sqrt(F)
    def rhs(r,y,ext):
        pc,kc,j=coeff(r,ext)
        return np.vstack((y[1]/pc,kc*y[0]/r**2-j))
    def fun(t,y):
        return np.vstack(((1-eps)*rhs(eps+(1-eps)*t,y[:2],False),(L-1)*rhs(1+(L-1)*t,y[2:],True)))
    def bc(a,b):
        pc0=coeff(np.array([eps]),False)[0][0]; pcL=coeff(np.array([L]),True)[0][0]
        return np.array([a[1]-2*pc0*a[0]/eps,b[0]-a[2],b[1]-a[3],b[3]+pcL*b[2]/L])
    t=np.linspace(0,1,300); ms=solve_bvp(fun,bc,t,np.zeros((4,len(t))),tol=1e-10,max_nodes=10000)
    assert ms.success,ms.message
    def evaluate(ext):
        r=np.linspace(1,L,12001) if ext else np.linspace(eps,1,6001)
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps)
        y=ms.sol(t)[2:] if ext else ms.sol(t)[:2]; pc,kc,j=coeff(r,ext)
        return simpson(y[1]**2/pc+kc*y[0]**2/r**2,x=r),simpson(j*y[0],x=r),y[:,0],y[:,-1],pc[0],pc[-1]
    li,wi,ai,bi,pi,_=evaluate(False); le,we,ae,be,_,pe=evaluate(True)
    form=li+le+2*pi*ai[0]**2/eps+pe*be[0]**2/L
    err=abs(form-wi-we)/form; assert form>0 and err<2e-5
    r=np.linspace(eps,1,6001); q,dq,F,nu,Z,p,num=profile(r,False)
    rest=4*np.pi*simpson(r*r*num/np.sqrt(F),x=r); energy=8*np.pi*info['m_outer']
    q,dq,F,nu,Z,p,num=profile(np.array([1.]),False); y=sol.sol(1.)[:4]
    nuprime=sol.sol(1.,1)[3]/(1-eps); A=np.exp(-q[0]/np.sqrt(6)); dl=np.sqrt(F[0])/A
    inward=dl*(nuprime-dq[0]/np.sqrt(6)); transverse=-inward*dl*(1-dq[0]/np.sqrt(6))
    d2q=sol.sol(1.,1)[1]*qe/(1-eps); d2nu=sol.sol(1.,2)[3]/(1-eps)**2
    dm=sol.sol(1.,1)[2]/(1-eps); Fp=2*y[2]-2*dm; dlp=dl*(Fp/(2*F[0])+dq[0]/np.sqrt(6))
    radial=-(dl*(dlp*(nuprime-dq[0]/np.sqrt(6))+dl*(d2nu-d2q/np.sqrt(6)))+inward**2)
    assert inward>0 and transverse<0 and rest>0
    return dict(f=f,mu=mu,L=L,eps=eps,order=order,w=w,compactness=info['compactness'],qcenter=info['qcenter'],mass_outer=info['m_outer'],dipole_edge=float(bi[0]),bilinear_residual=float(err),dipole_residual=float(max(ms.rms_residuals)),rest_ratio=float(energy/rest),inward=float(inward),radial_tide=float(radial),transverse_tide=float(transverse))

if __name__=='__main__':
    keys=('mass_outer','dipole_edge','rest_ratio','inward','transverse_tide')
    for f,mu in ((.1,.2),(.1,1.),(.3,.2)):
        a=check(f,mu,35.,1e-5,32); b=check(f,mu,50.,5e-6,64)
        err=max(abs(a[k]-b[k])/abs(b[k]) for k in keys); assert err<2e-3
        print(json.dumps(dict(b,refinement=err)),flush=True)
    a=check(.1,.2,35.,1e-5,32)
    for label,L,eps,order in [('outer',50.,1e-5,32),('center',35.,5e-6,32),('quadrature',35.,1e-5,64)]:
        b=check(.1,.2,L,eps,order)
        print(json.dumps(dict(refinement_axis=label,max_change=max(abs(a[k]-b[k])/abs(b[k]) for k in keys))),flush=True)
    w=1/(1+(base.z0/(2*np.pi))**2)
    a=check(.1,.2,35.,1e-5,32,w); b=check(.1,.2,50.,5e-6,64,w)
    err=max(abs(a[k]-b[k])/abs(b[k]) for k in keys); assert err<2e-3
    print(json.dumps(dict(b,donor_n1=True,refinement=err)),flush=True)
    print('PASS: charge-odd linear dipole, positive bilinear identity, receiver and rest-energy diagnostics')
