#!/usr/bin/env python3
"""Massive-norm diagnostic with exterior mixed kernel removed modulo invariants."""
import numpy as np
from scipy.integrate import cumulative_trapezoid as cum, simpson
from numpy.polynomial.legendre import legvander
from scipy.linalg import eigvalsh
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base


def run(n,order,ni,ne,sub=20,eps=5e-6):
    f,mu,L,qe=.1,.2,50.,.001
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
        y[:,inside]=sol.sol((np.maximum(r[inside],eps)-eps)/(1-eps))[:4]
        y[:,~inside]=sol.sol((r[~inside]-1)/(L-1))[4:]
        # Leading smooth center continuation, not an enclosure.
        central=r<eps
        if np.any(central):
            rr=r[central]; v0=y[1,central].copy(); y[0,central]+=v0*(rr**2-eps**2)/(2*eps)
            y[1,central]*=rr/eps; y[2,central]*=(rr/eps)**3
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
    nodes=np.r_[np.linspace(0,1,ni+1),np.linspace(1,12,ne+1)[1:]]; widths=np.diff(nodes); ncell=len(widths); dim=ncell
    r=np.concatenate([np.linspace(x,y,sub+1)[:-1] for x,y in zip(nodes[:-1],nodes[1:])]+[np.linspace(nodes[-1],L,1001)])
    r[0]=1e-12
    F,N,m,mq,mqq,qp,Vq,Vqq,M,V=profile(r); W=N/np.sqrt(F); A=N*np.sqrt(F)
    ec=profile([1.])[2][0]; pm=np.sqrt(np.maximum((ec/N-m)*(ec/N+m),0)); pm[r>1]=0
    x,wx=gauss(order,0,1); z,wz=gauss(order//2,-1,1)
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
    # For occupied r<=1, replacing the upper integration limit infinity by 1
    # changes B by a multiple of E=N*e, exactly an invariant. Set exterior d=0
    # and integrate up to the matter edge explicitly to avoid endpoint leakage.
    edge=ni*sub
    assert r[edge]==1.
    d_inside=d[:edge+1].copy()
    # B y = N[(a + r q' (e-p_r²/e)/2) y/r - e/2 int_r^1 d y].
    ell=aa+(r*qp)[:,None,None]*(e-pr2/e)/2
    b0=integ(C*N[:,None,None]**2*ell**2)/np.sqrt(F)
    b1=-r*integ(C*N[:,None,None]**2*ell*e)/np.sqrt(F)/2
    b2=r*r*integ(C*N[:,None,None]**2*e*e)/np.sqrt(F)/4
    eye=np.eye(ncell+1)[:,1:]
    def hat(rr):
        rr=np.asarray(rr); j=np.clip(np.searchsorted(nodes,rr,side='right')-1,0,ncell-1)
        out=(np.sinh(mu*(nodes[j+1]-rr))/np.sinh(mu*widths[j]))[:,None]*eye[j]+(np.sinh(mu*(rr-nodes[j]))/np.sinh(mu*widths[j]))[:,None]*eye[j+1]
        ext=rr>=nodes[-1]; out[ext]=np.exp(-mu*(rr[ext]-nodes[-1]))[:,None]*eye[-1]
        return out
    Y=hat(r); tail=np.zeros_like(Y)
    tail[:edge+1]=-cum((d_inside[:,None]*Y[:edge+1])[::-1],r[:edge+1][::-1],axis=0,initial=0)[::-1]
    stiff=np.zeros((dim,dim))
    for j,h in enumerate(widths):
        E=eye[j:j+2]; stiff+=E.T@(mu/np.sinh(mu*h)*np.array([[np.cosh(mu*h),-1],[-1,np.cosh(mu*h)]]))@E
    stiff[-1,-1]+=mu
    # composite trapezoid positive weights, deliberately refine independently.
    rw=np.r_[np.diff(r)[0]/2,(r[2:]-r[:-2])/2,np.diff(r)[-1]/2]
    gram=lambda a,b,c:a.T@((rw*c)[:,None]*b)
    K=gram(Y,Y,b0)+gram(Y,tail,b1)+gram(tail,Y,b1)+gram(tail,tail,b2)
    c=float(min(A)); D=D-c*mu**2
    G=gram(Y,Y,D); Gabs=gram(Y,Y,abs(D))
    # Projection onto finite conserved polynomials of E and L^2.
    e_min=(profile([eps])[1]*profile([eps])[2])[0]
    ehat=2*(N[:,None,None]*e-e_min)/(ec-e_min)-1
    L2=r[:,None,None]**2*(p*p-pr2)
    lmax=float(np.max(L2)); lhat=2*L2/lmax-1
    idx=np.where(r<=1)[0]; nv=25
    Jinv=np.zeros((nv,nv)); X=np.zeros((nv,dim)); Kdirect=np.zeros_like(K)
    for i in idx:
        ww=(rw[i]*r[i]**2/np.sqrt(F[i])*C*measure[i]).ravel()
        ee=np.broadcast_to(ehat[i],pr2[i].shape).ravel(); ll=lhat[i].ravel()
        v=(legvander(ee,4)[:,:,None]*legvander(ll,4)[:,None,:]).reshape(-1,nv)
        h=N[i]*(ell[i].ravel()[:,None]*Y[i]/r[i]-np.broadcast_to(e[i],pr2[i].shape).ravel()[:,None]*tail[i]/2)
        Jinv+=v.T@(ww[:,None]*v); X+=v.T@(ww[:,None]*h); Kdirect+=h.T@(ww[:,None]*h)
    lam,U=np.linalg.eigh(Jinv); keep=lam>lam[-1]*1e-11
    XX=(U[:,keep].T@X)/np.sqrt(lam[keep])[:,None]; P=XX.T@XX
    rel=np.linalg.norm(K-Kdirect)/np.linalg.norm(K); assert rel<1e-10
    # Freeze the fitted invariant map; integrate its residual directly.
    # For the analytic inequality the coefficients need not be optimal.
    coeff=U[:,keep]@((U[:,keep].T@X)/lam[keep,None])
    B=np.zeros_like(K)
    for i in idx:
        ww=(rw[i]*r[i]**2/np.sqrt(F[i])*C*measure[i]).ravel()
        ee=np.broadcast_to(ehat[i],pr2[i].shape).ravel(); ll=lhat[i].ravel()
        v=(legvander(ee,4)[:,:,None]*legvander(ll,4)[:,None,:]).reshape(-1,nv)
        h=N[i]*(ell[i].ravel()[:,None]*Y[i]/r[i]-np.broadcast_to(e[i],pr2[i].shape).ravel()[:,None]*tail[i]/2)
        res=h-v@coeff
        B+=res.T@(ww[:,None]*res)
    fit_error=np.linalg.norm(B-(K-P))/np.linalg.norm(B)
    assert fit_error<1e-8
    dcomp2=max(max((h/np.pi)**2*max(abs(D[j*sub:(j+1)*sub+1])) for j,h in enumerate(widths)),max(abs(D[ncell*sub:]))/mu**2)
    bloc=max(h/np.pi*np.sqrt(max(b0[j*sub:(j+1)*sub+1])) for j,h in enumerate(widths))
    btail=np.sqrt(simpson(b2,x=r))*np.sqrt(sum((h/np.pi)**2*simpson(d_inside[j*sub:(j+1)*sub+1]**2,x=r[j*sub:(j+1)*sub+1]) for j,h in enumerate(widths[:ni])))
    bcomp=bloc+btail
    gc=float(eigvalsh(Gabs,stiff)[-1]); bc=float(eigvalsh(B,stiff)[-1]); coarse=float(eigvalsh(c*stiff+G-B/a0,stiff)[0]); complement=c-dcomp2-bcomp*bcomp/a0
    cross=np.sqrt(gc*dcomp2)+np.sqrt(max(bc,0))*bcomp/a0
    lower=float(eigvalsh(np.array([[coarse,-cross],[-cross,complement]]))[0])
    print('invariant fit check',fit_error,'invariants',int(sum(keep)),'min gram ratio',lam[keep][0]/lam[-1],'tail D max',max(abs(D[ncell*sub:])),'last D,d',D[-1],d[-1],flush=True)
    print(dict(n=n,order=order,ni=ni,ne=ne,sub=sub,a0=a0,c=c,measure=rel,coarse=coarse,complement=complement,cross=cross,lower=lower,dcomp2=dcomp2,bcomp=bcomp,bc=bc,gc=gc),flush=True)
    return lower

if __name__=='__main__':
    for n in (3,4):
        for order,sub,eps in ((24,12,5e-6),(32,20,2.5e-6)):
            assert run(n,order,48,48,sub,eps)>0
    print('PASS: sampled massive-norm coarse/complement diagnostic, missing exact background and exterior scalar coefficient enclosure')
