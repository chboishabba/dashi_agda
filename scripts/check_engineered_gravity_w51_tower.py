#!/usr/bin/env python3
"""KK tower occupation comparison in the conditional static neutral model."""
import json
import numpy as np
from scipy.integrate import solve_bvp, simpson
from scipy.optimize import brentq
from scipy.special import zeta
from numpy.polynomial.legendre import leggauss
from math import factorial, comb
alpha=np.sqrt(2/3); ns=np.arange(1,65); zz=zeta(5,1)
def W(z):
    y=z*ns; return np.sum(np.exp(-y)*(1+y+y*y/3)/ns**5)/zz

def Wp(z):
    y=z*ns; return -np.sum(np.exp(-y)*(y+y*y)/ns**4)/3/zz
z0=brentq(lambda z:W(z)-z*Wp(z)/5-.75,1,3,xtol=1e-14)
ell=9-12*W(z0); beta=z0/(2*np.pi)
y=z0*ns; pol=[1+y+y*y/3,y+2*y*y/3,y*y/3]; fs=[]
for k in range(19):
    fs.append(np.sum(np.exp(-y)*sum(pol[j]*(-y)**(k-j)/factorial(k-j) for j in range(min(2,k)+1))/ns**5)/zz)
g=np.array(fs)*12; g[0]-=9
coef=np.array([sum(g[j]*(-1)**(k-j)*comb(k-j+3,3) for j in range(k+1)) for k in range(19)])
coef[:2]+=[ell,ell]; assert max(abs(coef[:2]))<1e-12; coef[:2]=0
J2=2*coef[2]; K2=2*(3*zz/(64*np.pi**6))*J2/3

def solve(n,f=.1,mu=.2,L=35.,tol=1e-7,order=32,eps=1e-5):
    w=n*n/(n*n+beta*beta); qe=.01*f
    nodes,weights=leggauss(order); xi=(nodes+1)/2; weights=weights/2
    def mass(q):
        b=1+np.expm1(alpha*q)/f; k=w/b**2
        m=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+k)
        mp=-m*(1/np.sqrt(6)+alpha*np.exp(alpha*q)/(f*b)*k/(1-w+k))
        return m,mp
    ec=mass(qe)[0]
    def potential(q):
        d=np.expm1(alpha*q)/f
        J=np.polynomial.polynomial.polyval(d,coef); Jp=np.polynomial.polynomial.polyval(d,np.arange(1,len(coef))*coef[1:])
        sc=mu**2*f*f/(alpha**2*J2)*np.exp(-2*alpha*q)
        return sc*J,sc*(Jp*alpha*np.exp(alpha*q)/f-2*alpha*J)
    def moments(q,nu,C):
        m,mp=mass(q); local=ec*np.exp(-nu)
        pm=np.sqrt(np.maximum((local-m)*(local+m),0)); p=pm[:,None]*xi
        e=np.sqrt(m[:,None]**2+p*p)
        dist=np.exp(nu[:,None])*np.maximum((pm[:,None]**2-p*p)/(local[:,None]+e),0)
        measure=C*4*np.pi*pm[:,None]*weights*p*p*dist
        return (np.sum(measure*e,axis=1),np.sum(measure*p*p/(3*e),axis=1),np.sum(measure*m[:,None]*mp[:,None]/e,axis=1),np.sum(measure,axis=1))
    def rhs(r,Y,C,matter):
        q,dq,m,nu=Y; q=q*qe; dq=dq*qe
        rho,p,S,_=moments(q,nu,C) if matter else (np.zeros_like(q),)*4
        V,Vq=potential(q); F=1-2*m/r
        mr=r*r*(rho+F*dq*dq/2+V)/2
        nr=(m/r**2+r*(p+F*dq*dq/2-V)/2)/F
        Fr=2*m/r**2-2*mr/r
        qr=((Vq+S)/F-(2/r+nr+Fr/(2*F))*dq)/qe
        return np.array([dq/qe,qr,mr,nr])
    def fun(t,Y,p):
        C=np.exp(p[0]); return np.vstack(((1-eps)*rhs(eps+(1-eps)*t,Y[:4],C,True),(L-1)*rhs(1+(L-1)*t,Y[4:],C,False)))
    def bc(a,b,p):
        C=np.exp(p[0]); rho,pr,S,_=moments(np.array([a[0]*qe]),np.array([a[3]]),C); V,Vq=potential(a[0]*qe)
        return np.r_[a[1]-eps*(Vq+S[0])/(3*qe),a[2]-eps**3*(rho[0]+V)/6,b[0]-1,b[3],b[:4]-a[4:],b[5]+(mu+1/L)*b[4]]
    t=np.linspace(0,1,300); r=eps+(1-eps)*t; R=1+(L-1)*t
    q0=1+1.2*(1+mu)*(1-r*r); d0=-2*1.2*(1+mu)*r
    Q=np.exp(-mu*(R-1))/R; D=-(mu+1/R)*Q
    C0=10*qe/abs(moments(np.array([q0[0]*qe]),np.array([0.]),1.)[2][0])
    Y=np.vstack((q0,d0,np.zeros_like(r),np.zeros_like(r),Q,D,np.zeros_like(R),np.zeros_like(R)))
    sol=solve_bvp(fun,bc,t,Y,p=[np.log(C0)],tol=tol,max_nodes=18000)
    assert sol.success,sol.message
    t=np.linspace(0,1,3001); y=sol.sol(t); C=np.exp(sol.p[0]); r=eps+(1-eps)*t; R=1+(L-1)*t
    q=y[0]*qe; nu=y[3]; qext=y[4]*qe; nuext=y[7]; m=y[2]; mext=y[6]; F=1-2*m/r
    assert np.min(F)>0 and np.min(1-2*mext/R)>0
    assert np.min(ec*np.exp(-nu)-mass(q)[0])>-1e-10 and np.max(ec*np.exp(-nuext)-mass(qext)[0])<1e-10
    assert max(np.max(abs(np.expm1(alpha*q)/f)),np.max(abs(np.expm1(alpha*qext)/f)))<.07
    peak=float(np.max(C*np.maximum(ec-np.exp(nu)*mass(q)[0],0)))
    gmin=(2*np.pi)**3*K2*peak/(2*f*f*mu*mu*(n*n+beta*beta)**2)
    num=moments(q,nu,C)[3]; rest=4*np.pi*simpson(r*r*num/np.sqrt(F),x=r)
    nuprime=rhs(np.array([1.]),y[:4,-1:],C,True)[3,0]
    scalar=-y[1,-1]*qe/np.sqrt(6)
    inward=np.sqrt(F[-1])*np.exp(qe/np.sqrt(6))*(nuprime+scalar)
    return dict(n=n,w=w,peak=peak,gmin=float(gmin),occupation6=float(gmin/6),mass_outer=float(mext[-1]),rest_ratio=float(8*np.pi*mext[-1]/rest),inward=float(inward),qcenter=float(q[0]),C=float(C),compactness=float(max(np.max(2*m/r),np.max(2*mext/R))),residual=float(max(sol.rms_residuals)))

if __name__=='__main__':
    for n in (1,2,3,4):
        a=solve(n); b=solve(n,L=50.,tol=1e-8,order=64,eps=5e-6)
        err=max(abs(a[k]-b[k])/abs(b[k]) for k in ('peak','gmin','mass_outer','rest_ratio','inward','qcenter'))
        assert err<2e-5
        print(json.dumps(dict(b,refinement=err)),flush=True)
        if n==1: assert 140<b['gmin']<150
        if n>=3: assert b['occupation6']<1
    print('PASS: original donor tower, separate nonlinear equilibria and sampled occupation tests')
