#!/usr/bin/env python3
"""W43 dimensionless periodic-box scalar response diagnostic, not a physical source."""
import json
import numpy as np
from scipy.fft import rfftn, irfftn, fftfreq, rfftfreq
from scipy.sparse.linalg import LinearOperator, gmres
from threadpoolctl import threadpool_limits
def run(n,L,gamma=4.):
    assert n%2==1
    dx=L/n; x=(np.arange(n)-n//2)*dx
    X,Y,Z=np.meshgrid(x,x,x,indexing='ij',sparse=True)
    s=np.sqrt(X*X+Y*Y); t=np.sqrt((s-1)**2+Z*Z)
    mask=(t>.25)&(t<.5)
    ss=np.broadcast_to(s,t.shape)[mask]; tt=t[mask]
    zz=np.broadcast_to(Z,t.shape)[mask]
    xx=np.broadcast_to(X,t.shape)[mask]; yy=np.broadcast_to(Y,t.shape)[mask]
    h=((tt-.25)*(.5-tt))**2/(.125**4)
    E=np.array([h*(ss-1)*xx/(tt*ss),h*(ss-1)*yy/(tt*ss),h*zz/tt])
    shape=t.shape
    k=[2*np.pi*fftfreq(n,dx)[:,None,None],2*np.pi*fftfreq(n,dx)[None,:,None],2*np.pi*rfftfreq(n,dx)[None,None,:]]
    k2=sum(v*v for v in k); inv=np.divide(1.,k2,out=np.zeros_like(k2),where=k2>0)
    def lift(a):
        out=np.zeros(shape); out[mask]=a; return out
    def K(a,relaxed):
        if not relaxed:return h*h*a
        dot=sum(ki*rfftn(lift(ei*a)) for ki,ei in zip(k,E))
        return sum(ei*irfftn(ki*inv*dot,s=shape)[mask] for ki,ei in zip(k,E))
    def G(a):return irfftn(inv*rfftn(lift(a)),s=shape)
    rng=np.random.default_rng(43); a=rng.normal(size=len(h)); b=rng.normal(size=len(h))
    ka=K(a,True); kb=K(b,True)
    assert abs(a@kb-b@ka)<1e-10*max(1,abs(a@kb),abs(b@ka))
    assert -1e-10<=a@ka<=a@K(a,False)+1e-10
    results=[]
    for axis,inc in [(0,xx),(2,zz)]:
        for relaxed in (False,True):
            def op(u):return u+gamma*G(K(u,relaxed))[mask]
            mat=LinearOperator((len(h),len(h)),matvec=op,dtype=float)
            count=[0]
            def tick(_):count[0]+=1
            u,info=gmres(mat,inc,rtol=1e-9,atol=0.,callback=tick,callback_type='pr_norm',restart=30,maxiter=10)
            rhs=-gamma*K(u,relaxed)
            res=np.linalg.norm(op(u)-inc)/np.linalg.norm(inc)
            assert info==0 and res<2e-9
            grad=irfftn(1j*k[axis]*inv*rfftn(lift(rhs)),s=shape)[n//2,n//2,n//2]
            frozen=inc@K(inc,False); retained=inc@K(inc,True)/frozen
            results.append(dict(axis=axis,relaxed=relaxed,transmission=float(1+grad),residual=float(res),iterations=count[0],incident_retained=float(retained),source_mean=float(np.sum(rhs)*dx**3)))
    return dict(n=n,L=L,gamma=gamma,dx=dx,support_points=len(h),results=results)

if __name__=='__main__':
    cases=[(49,4.),(65,4.),(81,81*4/65),(81,4.),(105,105*4/81),(125,125*4/81)]
    with threadpool_limits(limits=1):
        for n,L in cases:
            print(json.dumps(run(n,L)),flush=True)
