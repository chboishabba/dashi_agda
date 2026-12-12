#!/usr/bin/env python3
"""Two-ended numerical matching, not a validated root."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
from numpy.polynomial.polynomial import polyval
from check_engineered_gravity_w61_moments import coefficients,Q
import check_engineered_gravity_w51_tower as base
f=.1; mu=.2; L=50.; qe=.001; alpha=base.alpha
coefs=[np.array([float(v) for v in coefficients(j,a)]) for j,a in ((2,Q(1,2)),(4,Q(-1,2)),(2,Q(-1,2)))]
k=base.z0*base.ns; wt=12*np.exp(-k)/base.ns**5/base.zz
p0=1+k+k*k/3; p1=k+2*k*k/3; p2=k*k/3

def potential(q):
    d=np.expm1(alpha*q)/f; b=1+d; x=-k*d
    ex=np.exp(x); em=np.expm1(x); em2=em-x; mask=abs(x)<.01; v=x[mask]
    em2[mask]=v*v*(.5+v*(1/6+v*(1/24+v*(1/120+v*(1/720+v/5040)))))
    h=np.sum(wt*(p0*em2+p1*d*em+p2*d*d*ex))
    hp=np.sum(wt*((p1-k*p0)*em+ex*((2*p2-k*p1)*d-k*p2*d*d)))
    j=(base.ell*d*d*(10+d*(10+d*(5+d)))+h)/b**4
    jp=(base.ell*d*(20+d*(30+d*(20+5*d)))+hp)/b**4-4*j/b
    fac=mu*mu*f*f/(alpha*alpha*base.J2)*np.exp(-2*alpha*q)
    return fac*j,fac*(jp*alpha*np.exp(alpha*q)/f-2*alpha*j)

def mass(q,w):
    b=1+np.expm1(alpha*q)/f; k=w/b**2; m=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+k)
    return m,-m*(1/np.sqrt(6)+alpha*np.exp(alpha*q)/(f*b)*k/(1-w+k))

def moments(q,nu,C,w):
    m,mq=mass(q,w); N=np.exp(nu); s=mass(qe,w)[0]/(N*m); t=max(0.,(s-1)*(s+1))
    assert t<.1,t
    a,b,c=[polyval(t,v) for v in coefs]; p=4*np.pi*C*N*m**5*t**2.5
    return p*a,p*t*b/3,p*mq/m*c

def run(n,rtol,defect):
    w=n*n/(n*n+base.beta**2); eps=2.5e-6; saved=[]; old=base.solve_bvp
    def capture(*a,**kw):
        s=old(*a,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=L,tol=1e-8,order=64,eps=eps)
    finally: base.solve_bvp=old
    bg,=saved; c=bg.sol(0.)[:4]; e=bg.sol(1.)[4:]; scale=np.array([qe,qe,1e-4,1e-4])
    guess=np.array([c[0],c[3]/1e-4,np.log(info['C']),e[0]*qe/1e-9,e[2]/1e-4])
    def rhs(r,y,C,matter):
        q,qp,m,nu=y*scale; F=1-2*m/r; V,Vq=potential(q); rho,p,S=moments(q,nu,C,w) if matter else (0.,0.,0.)
        mr=r*r*(rho+F*qp*qp/2+V)/2; nr=(m/r**2+r*(p+F*qp*qp/2-V)/2)/F
        qr=(Vq+S)/F-(2/r+nr+(2*m/r**2-2*mr/r)/(2*F))*qp
        return np.array([qp,qr,mr,nr])/scale
    def solve(p,dense=False):
        q0,nu0=p[0]*qe,p[1]*1e-4; C=np.exp(p[2]); qL=p[3]*1e-9; mL=p[4]*1e-4
        rho,pr,S=moments(q0,nu0,C,w); V,Vq=potential(q0)
        yi=np.array([q0+(Vq+S)*eps**2/6,(Vq+S)*eps/3,(rho+V)*eps**3/6,nu0+(rho+3*pr-2*V)*eps**2/12])/scale
        si=solve_ivp(lambda r,y:rhs(r,y,C,True),(eps,1),yi,rtol=rtol,atol=rtol*.01,method='DOP853',dense_output=dense)
        se=solve_ivp(lambda r,y:rhs(r,y,C,False),(L,1),np.array([qL,-(mu+1/L)*qL+defect,mL,0.])/scale,rtol=rtol,atol=rtol*1e-5,method='DOP853',dense_output=dense)
        assert si.success and se.success
        i=si.y[:,-1]; e=se.y[:,-1]; R=np.array([i[0]-1,i[3],i[0]-e[0],i[1]-e[1],i[2]-e[2]])
        return (R,si,se) if dense else R
    sol=root(solve,guess,tol=1e-10); R,si,se=solve(sol.x,True); assert np.max(abs(R))<1e-8,(sol.message,R)
    h=1e-5; J=np.column_stack([(solve(sol.x+h*e)-solve(sol.x-h*e))/(2*h) for e in np.eye(5)]); sv=np.linalg.svd(J,compute_uv=False)
    r=np.linspace(eps,1,3001); q,qp,m,nu=si.sol(r)*scale[:,None]; t=(mass(qe,w)[0]/(np.exp(nu)*mass(q,w)[0]))**2-1
    re=np.linspace(1,L,3001); qex,qpex,mex,nuex=se.sol(re)*scale[:,None]; nuex-=nuex[0]; gap=np.exp(nuex)*mass(qex,w)[0]-mass(qe,w)[0]
    assert np.min(t)>-1e-9 and np.max(t)<.1 and np.min(gap)>-1e-9
    assert np.min(1-2*m/r)>0 and np.min(1-2*mex/re)>0
    print('mode',n,'rtol',rtol,'defect',defect,'params',sol.x.tolist(),'residual',np.max(abs(R)),'sv',sv.tolist(),'tmax',max(t),'gapL',gap[-1],flush=True)
    return sol.x

if __name__=='__main__':
    for q in (1e-9,1e-5,.001,.0039):
        d=np.expm1(alpha*q)/f; J=polyval(d,base.coef); Jp=polyval(d,np.arange(1,len(base.coef))*base.coef[1:]); fac=mu*mu*f*f/(alpha*alpha*base.J2)*np.exp(-2*alpha*q)
        assert np.allclose(potential(q),(fac*J,fac*(Jp*alpha*np.exp(alpha*q)/f-2*alpha*J)),rtol=1e-10,atol=1e-20)
    for n in (3,4):
        a=run(n,1e-9,0.); b=run(n,1e-11,0.); assert np.max(abs(a-b))<1e-5
        c=run(n,1e-11,6.8e-14); d=run(n,1e-11,-6.8e-14)
        print('mode',n,'refinement',np.max(abs(a-b)),'boundary sensitivity sample',max(np.max(abs(c-b)),np.max(abs(d-b))),flush=True)
    print('PASS: two-ended numerical matching, NOT a validated root')
