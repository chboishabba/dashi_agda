#!/usr/bin/env python3
"""Time-symmetric spherical constrained energy-Casimir Ritz diagnostic."""
import numpy as np
from scipy.integrate import cumulative_trapezoid, simpson
from scipy.linalg import eigvalsh
from numpy.polynomial.legendre import leggauss, Legendre
import check_engineered_gravity_w48_einstein_vlasov as base


def run(n, modes, w):
    f,mu,L,eps=.1,.2,35.,1e-5
    saved=[]; old=base.solve_bvp
    def capture(*a,**k):
        s=old(*a,**k); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.run(f,mu,L,1e-8,48,eps=eps,w=w)
    finally: base.solve_bvp=old
    sol,=saved; C=info['C']; qe=.01*f
    r=np.linspace(eps,6,n); inside=r<=1
    Y=np.empty((4,n))
    Y[:,inside]=sol.sol((r[inside]-eps)/(1-eps))[:4]
    Y[:,~inside]=sol.sol((r[~inside]-1)/(L-1))[4:]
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
    weight_error=np.max(abs(iw/iw[0]-W/W[0]))
    assert weight_error<1e-7
    # Casimir radius normalization makes the peak occupation independent of R.
    c0=3*base.zz/(64*np.pi**6); K2=2*c0*base.J2/3
    degeneracy_required=(2*np.pi)**3/2*K2/(f*f*mu*mu*(1+(base.z0/(2*np.pi))**2)**2)*C*max(ec-N*mass)
    assert degeneracy_required>12
    # Each generator xi(r) P_r is odd in canonical radial momentum.
    ds=[]; et=[]; ep=[]
    for j in range(modes):
        P=Legendre.basis(j); u=2*r*r-1; xi=r*P(u); xip=P(u)+4*r*r*P.deriv()(u)
        D=N[:,None,None]*(xip[:,None,None]*pr2/e-xi[:,None,None]*(nr[:,None,None]*e+(mass[:,None,None]*mq[:,None,None]*qp[:,None,None]+Fr[:,None,None]*pr2/(2*F[:,None,None])-pt2/r[:,None,None])/e))
        ds.append(-C*D); et.append(np.zeros(n)); ep.append(np.zeros(n))
    for j in range(modes):
        scale=.25*2**(j/max(1,modes-1)*3); t=r/6; cut=(1-t*t)**3; cutp=-r/6*(1-t*t)**2
        g=np.exp(-(r/scale)**2); ds.append(np.zeros_like(pr2)); et.append(g*cut); ep.append(g*(cutp-2*r/scale**2*cut))
    # quadratic form and positive comparison norm, using the linear mass constraint.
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
    eig=eigvalsh(mats[0],mats[1]); print(f'w={w:.9f} n={n} modes={modes} min={eig[0]:.9g} max={eig[-1]:.9g} first={max(first):.3g} weight={weight_error:.3g} g_required={degeneracy_required:.9g}',flush=True)
    assert np.all(np.isfinite(eig))
    return eig[0]


if __name__=='__main__':
    w=1/(1+(base.z0/(2*np.pi))**2)
    for n,m in ((1201,3),(2401,3),(2401,5),(4801,5)):
        run(n,m,w)
