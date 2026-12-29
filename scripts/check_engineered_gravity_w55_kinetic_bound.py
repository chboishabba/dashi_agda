#!/usr/bin/env python3
"""Sampled Volterra sufficient bound for radial kinetic-only constrained block."""
import numpy as np
from scipy.integrate import cumulative_trapezoid, simpson
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base


def run(n,nr,order):
    f,mu,L,eps,qe=.1,.2,50.,5e-6,.001
    old=base.solve_bvp; saved=[]
    def capture(*a,**kw):
        s=old(*a,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=L,tol=1e-8,order=64,eps=eps)
    finally: base.solve_bvp=old
    sol,=saved; C=info['C']; w=n*n/(n*n+base.beta**2)
    r=np.linspace(eps,1,nr); q,_,m,nu=sol.sol((r-eps)/(1-eps))[:4]; q*=qe
    F=1-2*m/r; N=np.exp(nu); W=N/np.sqrt(F)
    mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/(1+np.expm1(base.alpha*q)/f)**2)
    ec=mass[-1]; pm=np.sqrt(np.maximum((ec/N-mass)*(ec/N+mass),0))
    x,wx=leggauss(order); x=(x+1)/2; wx=wx/2
    z,wz=leggauss(order//2)
    p=pm[:,None,None]*x[None,:,None]; pr2=p*p*z[None,None,:]**2
    e=np.sqrt(mass[:,None,None]**2+p*p); d=C*np.maximum(ec-N[:,None,None]*e,0)
    measure=2*np.pi*pm[:,None,None]*p*p*wx[None,:,None]*wz[None,None,:]
    integ=lambda a:np.sum(measure*a,axis=(1,2))
    A0=integ(C*e*e); A1=integ(C*(e+pr2/e)**2); A2=integ(d*(e*e-pr2)**2/(4*e**3))
    V=cumulative_trapezoid(r*r*W*W*np.sqrt(F)*A0,r,initial=0)
    k2=V/(r*r*F*F*W*W)
    cross=np.sqrt(simpson(r*r*W*W*np.sqrt(F)*k2*A1,x=r))
    square=simpson(r*r*W*k2*A2,x=r)
    lower=1-cross-square
    assert lower>0
    print('mode',n,'radial',nr,'momentum',order,'cross',cross,'square',square,'lower',lower,flush=True)
    return np.array([cross,square,lower])

if __name__=='__main__':
    for n in (3,4):
        a=run(n,3001,24); b=run(n,6001,48)
        assert np.max(abs(a-b))<1e-6
    print('PASS: sampled sufficient radial kinetic block bound, not interval certified')
