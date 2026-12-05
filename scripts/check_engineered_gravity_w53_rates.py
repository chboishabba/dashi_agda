#!/usr/bin/env python3
"""Ordinary-circle initial loss reference; not a W41 augmented-theory rate."""
import numpy as np
from scipy.interpolate import RegularGridInterpolator
from numpy.polynomial.legendre import leggauss
import check_engineered_gravity_w51_tower as base
import check_engineered_gravity_w52_collisions as coll


def fastamp(n,k,beta,pi,ct):
    E=np.sqrt(n*n+beta*beta+pi*pi); pf=np.sqrt(E*E-k*k-beta*beta)
    p=np.array([E,0,0,pi,n]); q=np.array([E,0,0,-pi,-n])
    P=np.array([E,pf*np.sqrt(1-ct*ct),0,pf*ct,k]); Q=p+q-P
    def spin(p,k):
        V=coll.vertex(p,k).reshape(25,4,4)
        A=coll.slash(k)+beta*np.eye(4); B=coll.slash(p)+beta*np.eye(4)
        return np.einsum('ij,ajk,kl,bli->ab',A,V,B,coll.adj(V),optimize=True)
    L,R=spin(p,P),spin(q,Q); t=coll.dot(p-P,p-P)
    z=np.einsum('ab,cd,ac,bd->',coll.proj,coll.proj,L,R,optimize=True)/(4*t*t)
    assert z.real>0 and abs(z.imag)<1e-8*max(1,z.real)
    return z.real,pf,E


def run(n, fine=False):
    saved=[]; old=base.solve_bvp
    def capture(*a,**kw):
        s=old(*a,**kw); saved.append(s); return s
    base.solve_bvp=capture
    try: info=base.solve(n,L=50.,tol=1e-8,order=64,eps=5e-6)
    finally: base.solve_bvp=old
    sol,=saved; eps=5e-6; f=.1; qe=.001
    def gauss(k,a,b):
        x,w=leggauss(k); return a+(b-a)*(x+1)/2,w*(b-a)/2
    nr,np_,na,nb,ni,nf=(80,16,16,5,17,16) if fine else (40,10,10,3,9,10)
    r,wr=gauss(nr,eps,1); x,wx=gauss(np_,0,1); ca,wa=gauss(na,-1,1); ct,wt=gauss(nf,-1,1)
    y=sol.sol((r-eps)/(1-eps))[:4]; q=y[0]*qe; b=1+np.expm1(base.alpha*q)/f; A=np.exp(-q/np.sqrt(6))
    N=np.exp(y[3]); Nout=N*np.exp(-sol.sol(1.)[7]); F=1-2*y[2]/r
    ref=np.hypot(n,base.beta); mass=A*np.hypot(n/b,base.beta)/ref
    ec=np.exp(-qe/np.sqrt(6))*np.hypot(n/(1+np.expm1(base.alpha*qe)/f),base.beta)/ref
    local=ec/N; pm=np.sqrt(np.maximum((local-mass)*(local+mass),0)); p=pm[:,None]*x; en=np.sqrt(mass[:,None]**2+p*p)
    dist=info['C']*N[:,None]*np.maximum((pm[:,None]**2-p*p)/(local[:,None]+en),0)
    measure=4*np.pi*pm[:,None]*wx*p*p*dist; num=np.sum(measure,axis=1)
    # Local reference-circle Jordan momenta in inverse-radius units.
    locp=p*ref*b[:,None]/A[:,None]; locm2=n*n+(base.beta*b)**2
    le=np.sqrt(locm2[:,None]+locp*locp)
    p1,p2=locp[:,:,None,None],locp[:,None,:,None]; e1,e2=le[:,:,None,None],le[:,None,:,None]
    pi2=np.maximum((e1*e2-p1*p2*ca[None,None,None,:]-locm2[:,None,None,None])/2,0)
    boost=(locm2[:,None,None,None]+pi2)/(e1*e2)
    # Initial partner: half opposite sign, two of three flavors distinct, isotropic angle weight 1/2.
    pair=measure[:,:,None,None]*measure[:,None,:,None]*wa[None,None,None,:]/6
    radial=wr*r*r/np.sqrt(F); den=np.sum(radial*num)
    betas=np.linspace(base.beta*.999,base.beta*(1+np.max(np.expm1(base.alpha*q)/f))*1.001,nb)
    pis=np.linspace(0,float(np.max(pi2))*1.001,ni)
    coords=np.stack((np.broadcast_to((base.beta*b)[:,None,None,None],pi2.shape),pi2),axis=-1)
    out=[]
    for k in range(n):
        for u,a in ((0.,.2),(.4,-.7)):
            v=fastamp(n,k,base.beta,u,a); refamp=coll.amp(n,k,base.beta,u,a)
            assert np.allclose(v,refamp[:3],rtol=1e-10,atol=1e-10)
        grid=np.empty((nb,ni))
        for i,B in enumerate(betas):
            for j,u in enumerate(pis):
                vals=[fastamp(n,k,B,np.sqrt(u),a) for a in ct]
                Bavg=sum(wt[z]*v[0] for z,v in enumerate(vals))/2
                _,pf,E=vals[0]; grid[i,j]=Bavg*pf/(32*np.pi*E**3)
        kernel=RegularGridInterpolator((betas,pis),grid)(coords)
        # Mbulk,E^2=A^2 b Mbulk,0^2; local inverse radius=A/(b R0).
        rate=np.sum(pair*kernel*boost,axis=(1,2,3))/(A*A*b**4)
        coeff=float(np.sum(radial*Nout*rate)/den)
        assert coeff>0 and np.isfinite(coeff)
        out.append(coeff)
    print('mode',n,'fine',fine,'coefficients',out,'total',sum(out),flush=True)
    return np.array(out)

if __name__=='__main__':
    for n in (3,4):
        a=run(n); b=run(n,True); err=np.max(abs(a-b)/b)
        assert err<.01,err
        print('refinement',n,err,flush=True)
    print('PASS: ordinary-circle distinct-flavor opposite-mode initial loss reference')
