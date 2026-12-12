#!/usr/bin/env python3
"""Neutral static Einstein-scalar-Vlasov reference. Finite exterior truncation."""
import numpy as np
from scipy.integrate import solve_bvp
from scipy.optimize import brentq
from scipy.special import zeta
from numpy.polynomial.legendre import leggauss
from math import factorial, comb
import json
alpha=np.sqrt(2/3); ns=np.arange(1,65); zz=zeta(5,1)
def F(z):
    y=z*ns; return np.sum(np.exp(-y)*(1+y+y*y/3)/ns**5)/zz

def Fp(z):
    y=z*ns; return -np.sum(np.exp(-y)*(y+y*y)/ns**4)/3/zz
z0=brentq(lambda z:F(z)-z*Fp(z)/5-.75,1,3,xtol=1e-14)
ell=9-12*F(z0)
# Taylor coefficients of the donor Jordan potential J(b)=ell*b+(-9+12 F(z0*b))/b^4.
# Exact zeroth and first coefficients vanish by vacuum tuning.
y=z0*ns; pol=[1+y+y*y/3,y+2*y*y/3,y*y/3]; fs=[]
for k in range(19):
    fs.append(np.sum(np.exp(-y)*sum(pol[j]*(-y)**(k-j)/factorial(k-j) for j in range(min(2,k)+1))/ns**5)/zz)
g=np.array(fs)*12;g[0]-=9
coef=np.array([sum(g[j]*(-1)**(k-j)*comb(k-j+3,3) for j in range(k+1)) for k in range(19)])
coef[:2]+=[ell,ell]; assert max(abs(coef[:2]))<1e-12
coef[:2]=0
J2=2*coef[2]; assert abs(J2-23.619407163)<1e-7

def run(f=.1,mu=.2,L=35.,tol=1e-7,order=48,gravity=1.,full=True,eps=1e-5,w=.5):
    nodes,weights=leggauss(order); xi=(nodes+1)/2; weights=weights/2
    qe=.01*f; assert 0<w<=1
    def mass(q):
        b=1+np.expm1(alpha*q)/f; k=w/b**2
        m=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+k)
        mp=-m*(1/np.sqrt(6)+alpha*np.exp(alpha*q)/(f*b)*k/(1-w+k))
        return m,mp
    ec=mass(qe)[0]
    def potential(q):
        if not full:return mu**2*q*q/2,mu**2*q
        delta=np.expm1(alpha*q)/f
        if np.max(abs(delta))>.3: raise ValueError('outside local Casimir series guard')
        J=np.polynomial.polynomial.polyval(delta,coef)
        Jp=np.polynomial.polynomial.polyval(delta,np.arange(1,len(coef))*coef[1:])
        scale=mu**2*f*f/(alpha**2*J2); pref=np.exp(-2*alpha*q)
        return scale*pref*J,scale*pref*(Jp*alpha*np.exp(alpha*q)/f-2*alpha*J)
    def moments(q,nu,C):
        m,mp=mass(q); local=ec*np.exp(-nu)
        pm=np.sqrt(np.maximum((local-m)*(local+m),0)); p=pm[:,None]*xi
        e=np.sqrt(m[:,None]**2+p*p)
        dist=np.exp(nu[:,None])*np.maximum((pm[:,None]**2-p*p)/(local[:,None]+e),0)
        measure=C*4*np.pi*pm[:,None]*weights*p*p*dist
        return (np.sum(measure*e,axis=1),np.sum(measure*p*p/(3*e),axis=1),np.sum(measure*m[:,None]*mp[:,None]/e,axis=1))
    def rhs(r,Y,C,matter):
        q,dq,m,nu=Y; q=q*qe; dq=dq*qe
        rho,p,S=moments(q,nu,C) if matter else (np.zeros_like(q),)*3
        V,Vq=potential(q); F0=1-2*m/r
        mr=gravity*r*r*(rho+F0*dq*dq/2+V)/2
        nr=(m/r**2+gravity*r*(p+F0*dq*dq/2-V)/2)/F0
        Fr=2*m/r**2-2*mr/r
        qr=((Vq+S)/F0-(2/r+nr+Fr/(2*F0))*dq)/qe
        return np.array([dq/qe,qr,mr,nr])
    def fun(t,Y,p):
        C=np.exp(p[0]); return np.vstack(((1-eps)*rhs(eps+(1-eps)*t,Y[:4],C,True),(L-1)*rhs(1+(L-1)*t,Y[4:],C,False)))
    def bc(a,b,p):
        C=np.exp(p[0]); rho,pr,S=moments(np.array([a[0]*qe]),np.array([a[3]]),C); V,Vq=potential(a[0]*qe)
        return np.r_[a[1]-eps*(Vq+S[0])/(3*qe),a[2]-gravity*eps**3*(rho[0]+V)/6,b[0]-1,b[3],b[:4]-a[4:],b[5]+(mu+1/L)*b[4]]
    t=np.linspace(0,1,300); r=eps+(1-eps)*t; R=1+(L-1)*t
    q0=1+1.2*(1+mu)*(1-r*r); d0=-2*1.2*(1+mu)*r
    Q=np.exp(-mu*(R-1))/R; D=-(mu+1/R)*Q
    C0=10*qe/abs(moments(np.array([q0[0]*qe]),np.array([0.]),1.)[2][0])
    Y=np.vstack((q0,d0,np.zeros_like(r),np.zeros_like(r),Q,D,np.zeros_like(R),np.zeros_like(R)))
    sol=solve_bvp(fun,bc,t,Y,p=[np.log(C0)],tol=tol,max_nodes=18000)
    assert sol.success,sol.message
    t=np.linspace(0,1,3001); y=sol.sol(t); C=np.exp(sol.p[0]); r=eps+(1-eps)*t; R=1+(L-1)*t
    q=y[0]*qe; nu=y[3]; qext=y[4]*qe; nuext=y[7]; m=y[2]; mext=y[6]
    assert np.all(1-2*m/r>0) and np.all(1-2*mext/R>0)
    assert np.min(ec*np.exp(-nu)-mass(q)[0])>-1e-10
    assert np.max(ec*np.exp(-nuext)-mass(qext)[0])<1e-10
    # Physical Jordan receiver acceleration magnitude: c² sqrt(F)/A * d(log A+nu)/dr, radial proper frame.
    ne=rhs(np.array([1.]),y[:4,-1:],C,True)[3,0]; se=-y[1,-1]*qe/np.sqrt(6)
    return dict(f=f,mu=mu,L=L,order=order,full=full,gravity=gravity,qcenter=float(q[0]),C=float(C),m_outer=float(mext[-1]),compactness=float(max(np.max(2*m/r),np.max(2*mext/R))),edge_log_lapse_relative_to_outer=float(-nuext[-1]),edge_scalar_tensor_ratio=float(se/ne) if gravity else None,outer_q=float(qext[-1]),residual=float(max(sol.rms_residuals)),nodes=len(sol.x))
if __name__=='__main__':
    # Independently compare the local polynomial to the original winding sum.
    max_val=0.; max_grad=0.
    for delta in np.linspace(-.07,.07,51):
        b=1+delta
        j=ell*b+(-9+12*F(z0*b))/b**4
        jp=ell+12*z0*Fp(z0*b)/b**4-4*(-9+12*F(z0*b))/b**5
        max_val=max(max_val,abs(j-np.polynomial.polynomial.polyval(delta,coef)))
        max_grad=max(max_grad,abs(jp-np.polynomial.polynomial.polyval(delta,np.arange(1,len(coef))*coef[1:])))
    assert max_val<2e-12 and max_grad<2e-12
    print(json.dumps(dict(z0=z0,ell=ell,J2=J2,series_value_error=max_val,series_gradient_error=max_grad)),flush=True)
    for f,mu in ((.1,.2),(.1,1.),(.3,.2)):
        a=run(f,mu,35.,1e-6,32,eps=1e-5)
        b=run(f,mu,50.,1e-8,64,eps=5e-6)
        err=max(abs(a[k]-b[k])/abs(b[k]) for k in ('qcenter','C','m_outer','compactness','edge_scalar_tensor_ratio'))
        assert err<2e-5
        print(json.dumps(dict(a,level='coarse')),flush=True)
        print(json.dumps(dict(b,level='fine',refinement=err)),flush=True)
    print('PASS: 3 nonlinear neutral equilibria, 6 BVP solves; sampled vacuum series and refinement checks')
