"""BR318 local curl-image boundary dissipation for conformal ADM Maxwell.
Nonlocal BR316-free, zero E at outer nodes; reflecting plus local magnetic
resistivity, not outgoing characteristic or coupled Einstein-RMHD exterior.
"""
import argparse
import numpy as np
import check_hopf369_br312_conformal_adm_sbp as em


def transpose_derivative(f, D, axis):
    return em.derivative(f, D.T, axis)


def adjoint_curl(v, D):
    return np.stack((transpose_derivative(v[..., 1], D, 2)-transpose_derivative(v[..., 2], D, 1),
                     transpose_derivative(v[..., 2], D, 0)-transpose_derivative(v[..., 0], D, 2),
                     transpose_derivative(v[..., 0], D, 1)-transpose_derivative(v[..., 1], D, 0)), axis=-1)


def run(n=7, dt=.001, steps=6, mode='manufactured'):
    D,h,k,W,E,B=em.setup(n,mode)
    mask=np.zeros((n,)*3,bool)
    for ax in range(3):
        s=[slice(None)]*3;s[ax]=0;mask[tuple(s)]=True
        s[ax]=-1;mask[tuple(s)]=True
    E[mask]=0
    eta=.2
    def energy(e,b):return em.energy(k,W,e,b)
    def div(b):return sum(em.derivative(b[...,i],D,i) for i in range(3))
    def rhs(e,b):
        de=em.curl(k[...,None]*b,D)
        de[mask]=0
        cov=W[...,None]*k[...,None]*b
        adj=adjoint_curl(cov,D)
        edge=mask[...,None]*adj
        damping=-eta*em.curl(edge,D)
        db=-em.curl(k[...,None]*e,D)+damping
        dissip=eta*np.sum(edge**2)
        return de,db,dissip,damping
    err_adjoint=0
    rng=np.random.default_rng(318)
    for _ in range(3):
        aa=rng.normal(size=B.shape);bb=rng.normal(size=B.shape)
        lhs=np.sum(aa*em.curl(bb,D));right=np.sum(adjoint_curl(aa,D)*bb)
        err_adjoint=max(err_adjoint,abs(lhs-right))
    assert err_adjoint<1e-11
    de,db,dissip,damping=rhs(E,B)
    initial_div=np.max(abs(div(B)))
    negative=np.sum(W*k*np.sum(B*(-damping),axis=-1))
    assert negative>0 and abs(negative-dissip)<1e-10
    assert np.max(abs(div(db)))<1e-12
    initial=energy(E,B);total_loss=0.;largest_div=initial_div;worst_ledger=0.;maxiter=0
    for _ in range(steps):
        e0,b0=E.copy(),B.copy()
        me,mb=e0.copy(),b0.copy()
        for iteration in range(100):
            ee,bb,_,_=rhs(me,mb)
            ne=e0+dt*ee/2;nb=b0+dt*bb/2
            diff=max(np.max(abs(ne-me)),np.max(abs(nb-mb)))
            me,mb=ne,nb
            if diff<1e-14:break
        assert diff<1e-12
        maxiter=max(maxiter,iteration+1)
        ee,bb,diss,_=rhs(me,mb)
        E=e0+dt*ee;B=b0+dt*bb
        before=energy(e0,b0);after=energy(E,B)
        error=abs(after-before+dt*diss)
        worst_ledger=max(worst_ledger,error)
        total_loss+=dt*diss
        largest_div=max(largest_div,np.max(abs(div(B))))
        assert np.max(abs(E[mask]))==0 and after<=before+1e-12 and error<1e-10
    defect=abs(energy(E,B)+total_loss-initial)
    assert largest_div<1e-11 and defect<1e-10 and total_loss>0
    print('BR318',mode,'n',n,'local adjoint check',err_adjoint,'initial magnetic divergence',initial_div,
          'final magnetic divergence',np.max(abs(div(B))),'largest divergence',largest_div,
          'initial energy',initial,'final energy',energy(E,B),
          'positive local magnetic dissipation',total_loss,'energy ledger defect',defect,
          'largest step error',worst_ledger,'iterations',maxiter,'wrong-sign injected power',negative,flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,default=7);p.add_argument('--dt',type=float,default=.001)
    p.add_argument('--steps',type=int,default=6);p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    a=p.parse_args();run(a.n,a.dt,a.steps,a.mode)
