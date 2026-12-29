#!/usr/bin/env python3
"""Finite-interval radial coarse/complement sufficient test; sampled coefficients."""
import numpy as np
from scipy.integrate import cumulative_trapezoid as cum, simpson
from scipy.interpolate import interp1d
from scipy.optimize import brentq, minimize_scalar
from scipy.linalg import eigvalsh
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base


def run(n,order,ni,ne,sub=20):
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
        y[:,inside]=sol.sol((r[inside]-eps)/(1-eps))[:4]
        y[:,~inside]=sol.sol((r[~inside]-1)/(L-1))[4:]
        q,v,M,nu=y; q*=qe; v*=qe; F=1-2*M/r; N=np.exp(nu)
        b=1+np.expm1(a*q)/f; bp=a*np.exp(a*q)/f; j=bp/b
        m=np.exp(-q/np.sqrt(6))*np.sqrt(1-w+w/b**2); frac=(w/b**2)/(1-w+w/b**2)
        ls=-1/np.sqrt(6)-frac*j; lt=2*frac*(1-frac)*j*j-frac*(a*j-j*j)
        mq=m*ls; mqq=m*(ls*ls+lt)
        J=pol.polyval(b-1,base.coef); Jp=pol.polyval(b-1,pol.polyder(base.coef)); Jpp=pol.polyval(b-1,pol.polyder(base.coef,2))
        sc=mu*mu*f*f/(a*a*base.J2)*np.exp(-2*a*q)
        V=sc*J; Vq=sc*(Jp*bp-2*a*J); Vqq=sc*(Jpp*bp*bp+Jp*a*bp-4*a*Jp*bp+4*a*a*J)
        return F,N,m,mq,mqq,v,Vq,Vqq,M,V
    def gauss(k,l,h):
        x,w=leggauss(k); return l+(h-l)*(x+1)/2,w*(h-l)/2
    nodes=np.r_[np.linspace(eps,1,ni+1),np.linspace(1,6,ne+1)[1:]]; widths=np.diff(nodes); ncell=len(widths); dim=ncell-1
    r=np.concatenate([np.linspace(x,y,sub+1)[:-1] for x,y in zip(nodes[:-1],nodes[1:])]+[nodes[-1:]])
    F,N,m,mq,mqq,qp,Vq,Vqq,M,V=profile(r); W=N/np.sqrt(F); A=N*np.sqrt(F)
    ec=profile([1.])[2][0]; pm=np.sqrt(np.maximum((ec/N-m)*(ec/N+m),0)); pm[r>1]=0
    x,wx=gauss(24,0,1); z,wz=gauss(12,-1,1)
    p=pm[:,None,None]*x[None,:,None]; pr2=p*p*z[None,None,:]**2
    e=np.sqrt(m[:,None,None]**2+p*p); aa=(m*mq)[:,None,None]/e
    eeqq=(mq*mq+m*mqq)[:,None,None]/e-aa*aa/e
    measure=2*np.pi*pm[:,None,None]*p*p*wx[None,:,None]*wz[None,None,:]
    dist=C*np.maximum(ec-N[:,None,None]*e,0); integ=lambda x:np.sum(measure*x,axis=(1,2))
    rho=integ(dist*e); pres=integ(dist*pr2/e); S=integ(dist*aa); Eqq=integ(dist*eeqq)
    J=integ(dist*aa*(1-pr2/e**2)); A0=integ(C*e*e); A1=integ(C*(e+pr2/e)**2); A2=integ(dist*(e*e-pr2)**2/(4*e**3))
    mr=r*r*(rho+F*qp*qp/2+V)/2; nr=(M/r**2+r*(pres+F*qp*qp/2-V)/2)/F; Fr=2*M/r**2-2*mr/r
    qpp=(Vq+S)/F-(2/r+nr+Fr/(2*F))*qp
    k2=cum(r*r*W*W*np.sqrt(F)*A0,r,initial=0)/(r*r*F*F*W*W)
    alpha=np.sqrt(simpson(r*r*W*W*np.sqrt(F)*k2*A1,x=r)); beta=simpson(r*r*W*k2*A2,x=r); a0=1-alpha-beta
    assert a0>0
    # Local elimination using exact background scalar equation; finite-domain leading-center omission.
    Veff=Vqq+Eqq-r*qp*J-A2*r*r*qp*qp-F*qp*qp-r*(F*nr+Fr/2)*qp*qp+2*r*qp*(Vq+S)
    D=W*Veff+A*(nr+Fr/(2*F))/r
    d=(J+2*A2*r*qp)/F-2*(qp/r+qpp)
    # B y = N[(a + r q' (e-p_r²/e)/2) y/r - e/2 int_r^6 d y].
    ell=aa+(r*qp)[:,None,None]*(e-pr2/e)/2
    b0=integ(C*N[:,None,None]**2*ell**2)/np.sqrt(F)
    b1=-r*integ(C*N[:,None,None]**2*ell*e)/np.sqrt(F)/2
    b2=r*r*integ(C*N[:,None,None]**2*e*e)/np.sqrt(F)/4
    eye=np.eye(ncell+1)[:,1:-1]; hat=interp1d(nodes,eye,axis=0,bounds_error=True)
    Y=hat(r); tail=-cum((d[:,None]*Y)[::-1],r[::-1],axis=0,initial=0)[::-1]
    # Exact derivative stiffness of piecewise linear coarse interpolation.
    grad=np.diff(eye,axis=0)/widths[:,None]; stiff=grad.T@(widths[:,None]*grad)
    # composite trapezoid positive weights, deliberately refine independently.
    rw=np.r_[np.diff(r)[0]/2,(r[2:]-r[:-2])/2,np.diff(r)[-1]/2]
    gram=lambda a,b,c:a.T@((rw*c)[:,None]*b)
    K=gram(Y,Y,b0)+gram(Y,tail,b1)+gram(tail,Y,b1)+gram(tail,tail,b2)
    G=gram(Y,Y,D); Gabs=gram(Y,Y,abs(D)); c=float(min(A))
    # independent orbit quadrature, subdivide turning-point map at all coarse nodes.
    es,ew=gauss(order,profile([eps])[1][0]*profile([eps])[2][0],ec); xs,xw=gauss(order,0,1); th,tw=gauss(6,0,1)
    taili=interp1d(r,tail,axis=0); P=np.zeros_like(K); Ko=np.zeros_like(K)
    for E,we in zip(es,ew):
        def ell2(r):
            _,N,m,*_=profile([r]); return r*r*((E/N[0])**2-m[0]**2)
        rc=brentq(lambda r:profile([r])[1][0]*profile([r])[2][0]-E,eps,1,xtol=1e-13)
        opt=minimize_scalar(lambda r:-ell2(r),bounds=(eps,rc),method='bounded',options={'xatol':1e-13}); assert opt.success
        lm2=-opt.fun
        for x,wx in zip(xs,xw):
            ls=lm2*x; lo=brentq(lambda r:ell2(r)-ls,eps,opt.x,xtol=1e-14); hi=brentq(lambda r:ell2(r)-ls,opt.x,rc,xtol=1e-14)
            cuts=nodes[(nodes>lo)&(nodes<hi)]; ang=np.r_[0.,np.arccos(np.clip((lo+hi-2*cuts)/(hi-lo),-1,1)),np.pi]
            t=(ang[:-1,None]+np.diff(ang)[:,None]*th).ravel(); wt=(np.diff(ang)[:,None]*tw).ravel()
            rr=(lo+hi)/2-(hi-lo)/2*np.cos(t); dr=(hi-lo)/2*np.sin(t)
            F,N,m,mq,_,qp,*_=profile(rr); e=E/N; pr2=e*e-m*m-ls/rr**2; assert np.min(pr2)>0
            wt=wt*dr*e/(N*np.sqrt(F*pr2)); total=sum(wt)
            h=N[:,None]*((m*mq/e+rr*qp*(e-pr2/e)/2)[:,None]*hat(rr)/rr[:,None]-e[:,None]*taili(rr)/2)
            fac=2*np.pi*C*we*wx*lm2; avg=wt@h/total
            P+=fac*total*np.outer(avg,avg); Ko+=fac*(h.T@(wt[:,None]*h))
    rel=np.linalg.norm(K-Ko)/np.linalg.norm(K); assert rel<.02,rel
    # Conservative Poincare complement estimates, when sample extrema are replaced by enclosures.
    dcomp2=max((h/np.pi)**2*max(abs(D[j*sub:(j+1)*sub+1])) for j,h in enumerate(widths))
    bloc=max(h/np.pi*np.sqrt(max(b0[j*sub:(j+1)*sub+1])) for j,h in enumerate(widths))
    btail=np.sqrt(simpson(b2,x=r))*np.sqrt(sum((h/np.pi)**2*simpson(d[j*sub:(j+1)*sub+1]**2,x=r[j*sub:(j+1)*sub+1]) for j,h in enumerate(widths)))
    bcomp=bloc+btail
    B=K-P
    gc=float(eigvalsh(Gabs,stiff)[-1]); bc=float(eigvalsh(B,stiff)[-1]); coarse=float(eigvalsh(c*stiff+G-B/a0,stiff)[0]); complement=c-dcomp2-bcomp*bcomp/a0
    cross=np.sqrt(gc*dcomp2)+np.sqrt(max(bc,0))*bcomp/a0
    lower=float(eigvalsh(np.array([[coarse,-cross],[-cross,complement]]))[0])
    print(dict(n=n,order=order,ni=ni,ne=ne,sub=sub,a0=a0,c=c,measure=rel,coarse=coarse,complement=complement,cross=cross,lower=lower,dcomp2=dcomp2,bcomp=bcomp,bc=bc,gc=gc),flush=True)
    return lower

if __name__=='__main__':
    for n in (3,4):
        for order,sub in ((32,16),(48,24)):
            assert run(n,order,48,32,sub)>0
    print('PASS: sampled coarse/complement sufficient test on finite Dirichlet interval')
