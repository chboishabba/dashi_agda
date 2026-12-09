"""BR321 signed three-port harmonic dynamics plus local curl dissipation.

Finite SBP conformal Maxwell: E=0 outer reflection; Bdot belongs to
im(curl) + span(H_1,H_2,H_3). Port power and curl power are both retained.
Original source path uses BR312 setup, not an invented physical E field.
Not a causal outgoing or coupled Einstein-RMHD boundary theorem.
"""
import argparse
import numpy as np


def sbp(n, dx):
    D=np.zeros((n,n))
    D[0,:2]=[-1/dx,1/dx];D[-1,-2:]=[-1/dx,1/dx]
    for i in range(1,n-1):D[i,i-1]=-1/(2*dx);D[i,i+1]=1/(2*dx)
    h=np.full(n,dx);h[[0,-1]]=dx/2
    assert np.max(abs(h[:,None]*D+D.T*h[None,:]-np.diag([-1]+[0]*(n-2)+[1])))<1e-12
    return D,h


def deriv(a,D,i):
    return np.moveaxis(np.tensordot(D,np.moveaxis(a,i,0),axes=(1,0)),0,i)


def curl(v,D):
    return np.stack([deriv(v[...,2],D,1)-deriv(v[...,1],D,2),
                     deriv(v[...,0],D,2)-deriv(v[...,2],D,0),
                     deriv(v[...,1],D,0)-deriv(v[...,0],D,1)],axis=-1)


def adjoint_curl(v,D):
    return np.stack([deriv(v[...,1],D.T,2)-deriv(v[...,2],D.T,1),
                     deriv(v[...,2],D.T,0)-deriv(v[...,0],D.T,2),
                     deriv(v[...,0],D.T,1)-deriv(v[...,1],D.T,0)],axis=-1)


def harmonic(n,D):
    _,_,vt=np.linalg.svd(D.T)
    left=vt[-1];right=np.ones(n)/np.sqrt(n)
    H=[]
    for i in range(3):
        seq=[left,left,left];seq[i]=right
        t=np.zeros((n,n,n,3));t[...,i]=np.einsum('i,j,k->ijk',*seq)
        H.append(t)
    H=np.array(H)
    assert np.max(abs(np.einsum('axyzi,bxyzi->ab',H,H)-np.eye(3)))<1e-12
    for v in H:
        assert np.max(abs(sum(deriv(v[...,i],D,i) for i in range(3))))<1e-11
        assert np.max(abs(adjoint_curl(v,D)))<1e-11
    return H


def setup(n,mode):
    if mode=='original':
        from check_hopf369_br312_conformal_adm_sbp import setup as source_setup
        D,h,k,W,E,B=source_setup(n,mode)
    else:
        x=np.linspace(-1.5,1.5,n);D,h=sbp(n,x[1]-x[0])
        X=np.stack(np.meshgrid(x,x,x,indexing='ij'),axis=-1)
        r=np.sum(X*X,axis=-1)
        psi=1+.07/(1+r)+.02*X[...,0]*X[...,1]/(1+r)
        k=psi**-2
        a=np.stack([X[...,1]*X[...,2]/(1+r),X[...,0]*X[...,2]/(2+r),X[...,0]*X[...,1]/(1+r)],axis=-1)
        b=np.stack([X[...,0]*X[...,1]/(1+r),X[...,1]*X[...,2]/(1+r),X[...,0]*X[...,2]/(1+r)],axis=-1)
        B=curl(a,D);E=curl(b,D)
        W=np.multiply.outer(np.multiply.outer(h,h),h)
    return D,h,k,W,E,B


def run(n,mode,steps,dt,eta=.2,gamma=.08):
    D,h,k,W,E,B=setup(n,mode)
    H=harmonic(n,D)
    mask=np.zeros((n,)*3,bool)
    for i in range(3):
        idx=[slice(None)]*3;idx[i]=0;mask[tuple(idx)]=True
        idx[i]=-1;mask[tuple(idx)]=True
    E[mask]=0
    if mode=='manufactured':
        # Explicit nonzero, signed harmonic initial data; original mode does
        # not alter the supplied original B or its source-derived amplitude.
        B=B+np.einsum('a,axyzi->xyzi',np.array([.08,-.05,.03]),H)
    divergence=lambda b:sum(deriv(b[...,i],D,i) for i in range(3))
    energy=lambda e,b:.5*np.sum(W*k*np.sum(e*e+b*b,axis=-1))
    port=lambda b:np.einsum('axyzi,xyzi->a',H,W[...,None]*k[...,None]*b)
    amplitudes=lambda b:np.einsum('axyzi,xyzi->a',H,b)
    assert np.max(abs(divergence(B)))<1e-11
    initial_port=amplitudes(B).copy()
    def rhs(e,b):
        de=curl(k[...,None]*b,D);de[mask]=0
        weighted=W[...,None]*k[...,None]*b
        edge=mask[...,None]*adjoint_curl(weighted,D)
        curl_damping=-eta*curl(edge,D)
        p=port(b)
        harmonic_damping=-gamma*np.einsum('a,axyzi->xyzi',p,H)
        db=-curl(k[...,None]*e,D)+curl_damping+harmonic_damping
        power_curl=eta*np.sum(edge**2)
        power_ports=gamma*np.dot(p,p)
        assert np.max(abs(divergence(db)))<1e-10
        return de,db,power_curl,power_ports,p
    # Energy orthogonality of the two dissipators; both are necessary.
    _,db0,pc0,pp0,p0=rhs(E,B)
    assert pc0>0 and pp0>0
    wrong_sign_port=gamma*np.dot(p0,p0)
    assert wrong_sign_port>0
    start=energy(E,B);total_curl=total_ports=0.;maxdiv=0.;maxledger=0.;maxiter=0
    port_integrated=np.zeros(3)
    for j in range(steps):
        e0,b0=E.copy(),B.copy(); me,mb=e0.copy(),b0.copy()
        for it in range(100):
            de,db,*_=rhs(me,mb)
            ne=e0+dt*de/2;nb=b0+dt*db/2
            err=max(np.max(abs(ne-me)),np.max(abs(nb-mb)))
            me,mb=ne,nb
            if err<2e-14:break
        assert err<1e-11
        maxiter=max(maxiter,it+1)
        de,db,pc,pp,p=rhs(me,mb)
        E=e0+dt*de;B=b0+dt*db
        port_integrated+=dt*(-gamma*p)
        assert np.max(abs(amplitudes(B)-amplitudes(b0)+dt*gamma*p))<1e-10
        assert np.max(abs(E[mask]))==0
        err=energy(E,B)-energy(e0,b0)+dt*(pc+pp)
        assert abs(err)<1e-10
        maxledger=max(maxledger,abs(err));maxdiv=max(maxdiv,np.max(abs(divergence(B))))
        total_curl+=dt*pc;total_ports+=dt*pp
    ledger=energy(E,B)+total_curl+total_ports-start
    assert maxdiv<1e-9 and abs(ledger)<1e-9
    assert max(abs(total_ports),abs(total_curl))>0
    assert np.max(abs(amplitudes(B)-initial_port-port_integrated))<1e-10
    print('BR321',mode,n,'steps',steps,'initial energy',start,'final',energy(E,B),
          'curl work',total_curl,'signed harmonic port work',total_ports,
          'initial signed ports',initial_port.tolist(),
          'final signed ports',amplitudes(B).tolist(),
          'maximum divB',maxdiv,'energy ledger error',ledger,
          'largest step error',maxledger,'iterations',maxiter,
          'wrong sign port power',wrong_sign_port,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=5)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    p.add_argument('--steps',type=int,default=6);p.add_argument('--dt',type=float,default=.001)
    a=p.parse_args();run(a.n,a.mode,a.steps,a.dt)
