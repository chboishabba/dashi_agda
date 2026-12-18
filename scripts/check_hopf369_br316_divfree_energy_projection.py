"""BR316 energy-orthogonal projection of dissipative Maxwell SAT to ker(div).
Coarse global finite closure, not local/causal physical boundary.
Original mode reuses BR312 original Hopf potential with SBP recurl.
"""
import argparse
import numpy as np
import check_hopf369_br312_conformal_adm_sbp as em

def project_factory(D,k,W):
    n=D.shape[0];I=np.eye(n);N=n**3
    C=np.concatenate([np.kron(np.kron(D,I),I),
                      np.kron(np.kron(I,D),I),
                      np.kron(np.kron(I,I),D)],axis=1)
    weights=(W*k).ravel();G=np.tile(weights,3)
    A=(C/G[None,:])@C.T
    eig,V=np.linalg.eigh(A)
    floor=max(eig)*1e-10
    invA=(V*np.where(eig>floor,1/np.maximum(eig,1e-300),0.))@V.T
    def flat(b):
        return np.concatenate([b[...,i].ravel() for i in range(3)])
    def projected(b):
        z=flat(b);lam=invA@(C@z)
        out=z-(C.T@lam)/G
        return np.stack([out[i*N:(i+1)*N].reshape((n,n,n))
                         for i in range(3)],axis=-1)
    def divergence(b):return C@flat(b)
    return projected,divergence,int(sum(eig>floor))

def run(n,steps,dt,mode):
    D,h,k,W,E,B=em.setup(n,mode)
    proj,div,rank=project_factory(D,k,W)
    assert np.max(abs(div(B)))<1e-12
    assert rank==n**3-1
    def rhs(e,b):
        de,db,flux,inc,out,*_=em.rhs(D,h,k,e,b)
        return de,proj(db),inc,out,db
    en0=em.energy(k,W,E,B)
    loss=0.;maxdiv=0.;projres=0.;orth=0.;unprojected=0.
    for _ in range(steps):
        oldE=E.copy();oldB=B.copy()
        midE=oldE.copy();midB=oldB.copy()
        for it in range(60):
            de,db,*_=rhs(midE,midB)
            ne=oldE+dt*de/2;nb=oldB+dt*db/2
            err=max(np.max(abs(ne-midE)),np.max(abs(nb-midB)))
            midE,midB=ne,nb
            if err<1e-13:break
        assert err<1e-11
        de,db,inc,out,rawdb=rhs(midE,midB)
        orth=max(orth,abs(np.sum(W*k*np.sum(midB*(db-rawdb),axis=-1))))
        unprojected=max(unprojected,np.max(abs(div(rawdb))))
        projres=max(projres,np.max(abs(div(db))))
        E=oldE+dt*de;B=oldB+dt*db
        maxdiv=max(maxdiv,np.max(abs(div(B))))
        loss+=dt*(inc+out)
    final=em.energy(k,W,E,B)
    ledger=final+loss-en0
    assert unprojected>1e-3
    assert maxdiv<1e-9 and projres<1e-9 and orth<1e-9
    assert abs(ledger)<1e-9
    print('BR316',mode,n,'rank',rank,'energy0/end',en0,final,
          'loss',loss,'ledger',ledger,'max_divB',maxdiv,
          'projected_rhs_div',projres,'B_energy_orthogonality',orth,
          'unprojected_SAT_div',unprojected,flush=True)
    print('BR316 OPEN local constraint-preserving boundary, global projection is noncausal',flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=5)
    p.add_argument('--steps',type=int,default=6)
    p.add_argument('--dt',type=float,default=.002)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    a=p.parse_args();run(a.n,a.steps,a.dt,a.mode)
