#!/usr/bin/env python3
"""Exact stationary two-integral ansatz on fixed W51 background; sampled finite amplitude."""
import numpy as np
from scipy.integrate import solve_bvp, simpson
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base

def run(n,twist=1.):
    f,mu,L,eps=.1,.2,50.,5e-6; qe=.001
    w=n*n/(n*n+base.beta**2); charge=np.sqrt(2*w/f)
    saved=[]; old=base.solve_bvp
    def capture(*a,**kw):
        s=old(*a,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,f,mu,L,1e-8,64,eps)
    finally: base.solve_bvp=old
    sol,=saved; nodes,weights=leggauss(64); x=(nodes+1)/2; weights=weights/2
    ec=np.exp(-qe/np.sqrt(6))*np.sqrt(1-w+w/(1+np.expm1(base.alpha*qe)/f)**2)
    def profile(r,ext):
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps)
        q,_,m,nu=sol.sol(t)[4:] if ext else sol.sol(t)[:4]
        q=q*qe; F=1-2*m/r; N=np.exp(nu); b=1+np.expm1(base.alpha*q)/f
        mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2)
        loc=ec/N; pm=np.sqrt(np.maximum((loc-mass)*(loc+mass),0)); p=pm[:,None]*x
        en=np.sqrt(mass[:,None]**2+p*p)
        dis=N[:,None]*np.maximum((pm[:,None]**2-p*p)/(loc[:,None]+en),0)
        measure=info['C']*4*np.pi*pm[:,None]*weights*p*p*dis
        press=np.sum(measure*p*p/(3*en),axis=1); num=np.sum(measure,axis=1)
        rho=np.sum(measure*en,axis=1)
        if ext: press[:]=0.; num[:]=0.; rho[:]=0.
        return N*np.sqrt(F)*b**3,2*N*b**3/np.sqrt(F),N*r*r*press/np.sqrt(F),pm,num,rho,F
    def rhs(r,y,ext):
        p,k,j,*_=profile(r,ext); return np.vstack((y[1]/p,k*y[0]/r**2-j))
    def fun(t,y):return np.vstack(((1-eps)*rhs(eps+(1-eps)*t,y[:2],False),(L-1)*rhs(1+(L-1)*t,y[2:],True)))
    def bc(a,b):
        pc=profile(np.array([eps]),False)[0][0]; pl=profile(np.array([L]),True)[0][0]
        return np.array([a[1]-2*pc*a[0]/eps,b[0]-a[2],b[1]-a[3],b[3]+pl*b[2]/L])
    t=np.linspace(0,1,300); ms=solve_bvp(fun,bc,t,np.zeros((4,len(t))),tol=1e-10,max_nodes=10000); assert ms.success
    r=np.linspace(eps,1,6001); t=(r-eps)/(1-eps); a=ms.sol(t)[0]; _,_,_,pm,num,rho,F=profile(r,False)
    # Dimensionless gauge potential is A_phi/(M4 R). Coupling Q M4/m_n=charge.
    # canonical L_z/(m_n R)=r sin(theta) p_hat_phi + sign*charge*A_phi.
    # A_phi=twist*charge*a(r)*sin(theta)^2. Both signs have multiplier
    # 1 + sign*twist*r sin(theta)*p_hat_phi + twist^2*charge^2*a sin(theta)^2.
    Lmax=np.max(r*pm); potential=np.max(abs(a))*twist**2*charge**2
    lo=1-abs(twist)*Lmax-potential; hi=1+abs(twist)*Lmax+potential
    occupation=info['occupation6']*hi
    assert lo>0 and occupation<1
    # Particle count increases at order twist^2 in this chosen ensemble; not fixed count.
    delta=simpson(r*r*num*a/np.sqrt(F),x=r)/simpson(r*r*num/np.sqrt(F),x=r)*2/3*twist**2*charge**2
    # Matter density correction bounded by potential; gauge stress is also second order.
    print('mode',n,'twist',twist,'Lmax',Lmax,'common_density_fraction_bound',potential,'multiplier bounds',lo,hi,'occupation6 upper sampled',occupation,'particle_count_fraction_change',delta,'magnetic RMS',max(ms.rms_residuals),flush=True)
    return lo,hi,occupation
if __name__=='__main__':
    for n in (3,4):run(n)
    print('PASS: finite-amplitude stationary fixed-background ansatz, sampled positivity and occupation')
