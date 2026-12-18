"""BR314 strict zero-electric reflecting boundary for conformal Maxwell curl.
Strong boundary restriction, NOT a physical outgoing Einstein-RMHD exterior.
"""
import argparse
import numpy as np
import check_hopf369_br312_conformal_adm_sbp as em

def run(n,steps,dt,mode):
    D,h,k,W,E,B=em.setup(n,mode)
    mask=np.zeros(E.shape[:-1],bool)
    for axis in range(3):
        ix=[slice(None)]*3;ix[axis]=0;mask[tuple(ix)]=True
        ix[axis]=-1;mask[tuple(ix)]=True
    E[mask]=0
    start=em.energy(k,W,E,B)
    def rhs(e,b):
        de=em.curl(k[...,None]*b,D)
        de[mask]=0
        db=-em.curl(k[...,None]*e,D)
        return de,db
    worst=0.;maxiter=0
    for _ in range(steps):
        e0=E.copy();b0=B.copy();emid=e0.copy();bmid=b0.copy()
        for j in range(120):
            de,db=rhs(emid,bmid)
            e1=e0+dt*de/2;b1=b0+dt*db/2
            res=max(np.max(abs(e1-emid)),np.max(abs(b1-bmid)))
            emid,bmid=e1,b1
            if res<2e-14:break
        assert res<1e-12
        maxiter=max(maxiter,j+1)
        de,db=rhs(emid,bmid)
        E=e0+dt*de;B=b0+dt*db
        assert np.max(abs(E[mask]))==0
        worst=max(worst,abs(em.energy(k,W,E,B)-em.energy(k,W,e0,b0)))
    divB=np.max(abs(sum(em.derivative(B[...,i],D,i) for i in range(3))))
    assert divB<2e-12 and worst<2e-10
    # Removing zero-E boundary would change the prescribed boundary state:
    # test its transverse time derivative rather than invent external flux.
    rawde=em.curl(k[...,None]*B,D)
    assert np.max(abs(rawde[mask]))>0
    print('BR314',mode,'grid',n,'initial/final',start,em.energy(k,W,E,B),
          'energy change',em.energy(k,W,E,B)-start,'max step',worst,
          'divB',divB,'iterations',maxiter,
          'unconstrained boundary derivative',np.max(abs(rawde[mask])),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--n',type=int,default=7)
    p.add_argument('--steps',type=int,default=6)
    p.add_argument('--dt',type=float,default=.002)
    p.add_argument('--mode',choices=('manufactured','original'),default='manufactured')
    a=p.parse_args();run(a.n,a.steps,a.dt,a.mode)
