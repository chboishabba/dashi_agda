#!/usr/bin/env python3
"""W51 radial constrained Ritz and linear dipole replay on occupation-admitted tower modes."""
import numpy as np
from scipy.integrate import cumulative_trapezoid, simpson, solve_bvp
from scipy.linalg import eigvalsh
from numpy.polynomial.legendre import leggauss, Legendre
import check_engineered_gravity_w51_tower as base


def run(nmode,n,modes):
    f,mu,L,eps=.1,.2,35.,1e-5; w=nmode*nmode/(nmode*nmode+base.beta**2)
    saved=[]; old=base.solve_bvp
    def capture(*a,**k):
        s=old(*a,**k); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(nmode,f,mu,L,1e-8,48,eps)
    finally: base.solve_bvp=old
    sol,=saved; C=info['C']; qe=.01*f
    r=np.linspace(eps,6,n); inside=r<=1
    def background(r,ext):
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps)
        return sol.sol(t)[4:] if ext else sol.sol(t)[:4]
    Y=np.empty((4,n)); Y[:,inside]=background(r[inside],False); Y[:,~inside]=background(r[~inside],True)
    q,qp,m,nu=Y; q=q*qe; qp=qp*qe; F=1-2*m/r; N=np.exp(nu); W=N/np.sqrt(F)
    a=base.alpha; b=1+np.expm1(a*q)/f; bp=a*np.exp(a*q)/f; bpp=a*bp
    k=w/b**2; frac=k/(1-w+k); l=bp/b
    mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+k)
    ls=-1/np.sqrt(6)-frac*l; lt=2*frac*(1-frac)*l*l-frac*(bpp/b-l*l)
    mq=mass*ls; mqq=mass*(ls*ls+lt)
    de=b-1; pol=np.polynomial.polynomial; J=pol.polyval(de,base.coef); Jp=pol.polyval(de,pol.polyder(base.coef)); Jpp=pol.polyval(de,pol.polyder(base.coef,2))
    sc=mu*mu*f*f/(a*a*base.J2)*np.exp(-2*a*q)
    V=sc*J; Vq=sc*(Jp*bp-2*a*J); Vqq=sc*(Jpp*bp*bp+Jp*bpp-4*a*Jp*bp+4*a*a*J)
    x,wx=leggauss(24); z,wz=leggauss(12); x=(x+1)/2; wx=wx/2
    ec=np.exp(-qe/np.sqrt(6))*np.sqrt(1-w+w/(1+np.expm1(a*qe)/f)**2)
    pmax=np.sqrt(np.maximum((ec/N)**2-mass**2,0)); pmax[~inside]=0
    p=pmax[:,None,None]*x[None,:,None]; pr2=p*p*z[None,None,:]**2; pt2=p*p-pr2
    e=np.sqrt(mass[:,None,None]**2+p*p); measure=2*np.pi*pmax[:,None,None]*p*p*wx[None,:,None]*wz[None,None,:]
    dist=C*np.maximum(ec-N[:,None,None]*e,0); integ=lambda v: np.sum(measure*v,axis=(1,2))
    rho=integ(dist*e); pressure=integ(dist*pr2/e); S=integ(dist*mass[:,None,None]*mq[:,None,None]/e)
    mr=r*r*(rho+F*qp*qp/2+V)/2; nr=(m/r**2+r*(pressure+F*qp*qp/2-V)/2)/F; Fr=2*m/r**2-2*mr/r
    h=r*((rho+pressure)/(2*F)+qp*qp/2); iw=np.exp(cumulative_trapezoid(h,r,initial=0))
    weight_error=np.max(abs(iw/iw[0]-W/W[0])); assert weight_error<1e-7
    ds=[]; et=[]; ep=[]
    for j in range(modes):
        P=Legendre.basis(j); u=2*r*r-1; xi=r*P(u); xip=P(u)+4*r*r*P.deriv()(u)
        D=N[:,None,None]*(xip[:,None,None]*pr2/e-xi[:,None,None]*(nr[:,None,None]*e+(mass[:,None,None]*mq[:,None,None]*qp[:,None,None]+Fr[:,None,None]*pr2/(2*F[:,None,None])-pt2/r[:,None,None])/e))
        ds.append(-C*D); et.append(np.zeros(n)); ep.append(np.zeros(n))
    for j in range(modes):
        scale=.25*2**(j/max(1,modes-1)*3); t=r/6; cut=(1-t*t)**3; cutp=-r/6*(1-t*t)**2
        g=np.exp(-(r/scale)**2); ds.append(np.zeros_like(pr2)); et.append(g*cut); ep.append(g*(cutp-2*r/scale**2*cut))
    def form(df,eta,eta_p):
        source=r*r/2*(integ(df*e)+S*eta+F*qp*eta_p+Vq*eta)
        dm=cumulative_trapezoid(iw*source,r,initial=0)/iw; dF=-2*dm/r; u=dF/F
        e1=(mass[:,None,None]*mq[:,None,None]*eta[:,None,None]+pr2*u[:,None,None]/2)/e
        e2=((mq*mq+mass*mqq)*eta*eta)[:,None,None]/e-e1*e1/e
        rho2=integ(dist*(e2+u[:,None,None]*e1-u[:,None,None]**2*e/4)+2*df*(e1+u[:,None,None]*e/2))
        cas=integ(df*df/C)/np.sqrt(F)
        norm=simpson(r*r*(W*(F*eta_p*eta_p+mu*mu*eta*eta)+cas),x=r)
        val=simpson(r*r*(W*(rho2+F*eta_p*eta_p+2*dF*qp*eta_p+Vqq*eta*eta)+cas),x=r)
        return np.array([val,norm])
    first=[]
    for df,eta,eta_p in zip(ds,et,ep):
        src=r*r/2*(integ(df*e)+S*eta+F*qp*eta_p+Vq*eta)
        first.append(abs(simpson(iw*src,x=r))/max(simpson(abs(iw*src),x=r),1e-30))
    assert max(first)<1e-4
    B=len(ds); mats=np.zeros((2,B,B))
    for i in range(B): mats[:,i,i]=form(ds[i],et[i],ep[i])
    for i in range(B):
        for j in range(i):
            mats[:,i,j]=mats[:,j,i]=(form(ds[i]+ds[j],et[i]+et[j],ep[i]+ep[j])-mats[:,i,i]-mats[:,j,j])/2
    d=np.sqrt(np.diag(mats[1])); mats=mats/d[None,:,None]/d[None,None,:]
    eig=eigvalsh(mats[0],mats[1]); assert eig[0]>0 and info['occupation6']<1
    # Same normalized linear charge-odd dipole as W49. Not a finite current solution.
    nodes,weights=leggauss(48); xx=(nodes+1)/2; weights=weights/2
    def coeff(r,ext):
        q,_,m,nu=background(r,ext); q=q*qe; F=1-2*m/r; N=np.exp(nu)
        b=1+np.expm1(a*q)/f; Z=b**3
        mass=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2)
        local=ec/N; pm=np.sqrt(np.maximum((local-mass)*(local+mass),0)); p=pm[:,None]*xx
        en=np.sqrt(mass[:,None]**2+p*p)
        dis=N[:,None]*np.maximum((pm[:,None]**2-p*p)/(local[:,None]+en),0)
        pres=np.sum(C*4*np.pi*pm[:,None]*weights*p*p*dis*p*p/(3*en),axis=1)
        if ext: pres[:]=0
        return N*np.sqrt(F)*Z,2*N*Z/np.sqrt(F),N*r*r*pres/np.sqrt(F)
    def rhs(r,y,ext):
        pc,kc,j=coeff(r,ext); return np.vstack((y[1]/pc,kc*y[0]/r**2-j))
    def fun(t,y): return np.vstack(((1-eps)*rhs(eps+(1-eps)*t,y[:2],False),(L-1)*rhs(1+(L-1)*t,y[2:],True)))
    def bc(a,b):
        pc0=coeff(np.array([eps]),False)[0][0]; pcL=coeff(np.array([L]),True)[0][0]
        return np.array([a[1]-2*pc0*a[0]/eps,b[0]-a[2],b[1]-a[3],b[3]+pcL*b[2]/L])
    t=np.linspace(0,1,300); ms=solve_bvp(fun,bc,t,np.zeros((4,len(t))),tol=1e-10,max_nodes=10000); assert ms.success
    def evalpart(ext):
        r=np.linspace(1,L,12001) if ext else np.linspace(eps,1,6001)
        t=(r-1)/(L-1) if ext else (r-eps)/(1-eps); y=ms.sol(t)[2:] if ext else ms.sol(t)[:2]
        pc,kc,j=coeff(r,ext)
        return simpson(y[1]**2/pc+kc*y[0]**2/r**2,x=r),simpson(j*y[0],x=r),y[:,0],y[:,-1],pc[0],pc[-1]
    li,wi,ai,bi,pi,_=evalpart(False); le,we,ae,be,_,pe=evalpart(True)
    val=li+le+2*pi*ai[0]**2/eps+pe*be[0]**2/L; err=abs(val-wi-we)/val; assert val>0 and err<2e-5
    print(f'nmode={nmode} grid={n} basis={B} min={eig[0]:.9g} max={eig[-1]:.9g} first={max(first):.3g} weight={weight_error:.3g} dipole={bi[0]:.9g} energyerr={err:.3g} magneticres={max(ms.rms_residuals):.3g}',flush=True)
    return eig[0]

if __name__=='__main__':
    for mode in (3,4):
        for n,m in ((1201,3),(2401,5),(4801,5)):
            run(mode,n,m)
    print('PASS: sampled radial constrained energy and linear dipole on admitted tower backgrounds')
