"""Opt-in W12.2 seed integration into literal G3 and BR283/284 owners.
Finite-box comparator, NOT a validated native or continuum evolution.
Historical default source paths remain available in both owners.
"""
import argparse
import numpy as np
from check_engineered_gravity_global_seed_enclosure import g3_seed,g4_seed
import check_engineered_gravity_g3_harmonic as g3
import check_hopf369_br283_284_g4_coupled as g4


def packet3(x):
    n=len(x);g=np.empty((n,n,n,5,5));v=np.empty_like(g)
    for i,j,k in np.ndindex((n,n,n)):
        g[i,j,k],v[i,j,k]=g3_seed([x[i],x[j],x[k]])
    return g,v


def packet4(n,R):
    if n<7 or R<=0:raise ValueError('G4 interior and radius required')
    x=np.linspace(-R,R,n);dx=float(x[1]-x[0])
    g=np.empty((n,n,n,4,4));v=np.empty_like(g);U=np.empty((n,n,n,7))
    for i,j,k in np.ndindex((n,n,n)):
        g[i,j,k],v[i,j,k],U[i,j,k],_=g4_seed([x[i],x[j],x[k]])
    # Literal BR283 discrete initial gauge projection; retain analytic gauge
    # difference as a diagnostic, never identify the two at finite dx.
    av=v.copy();d=g4.spatial(g,dx);I=np.linalg.inv(g)
    v[...,0,0]=-np.einsum('...ij,...ij->...',I[...,1:,1:],v[...,1:,1:])
    v[...,0,1:]=v[...,1:,0]=np.einsum('...jk,...jki->...i',I[...,1:,1:],d[...,1:,1:,1:])-.5*np.einsum('...jk,...ijk->...i',I[...,1:,1:],d[...,1:,1:,1:])
    assert np.max(abs(g4.jets(g,v,dx)[3]))<1e-10
    _,_,_,_,margin=g4.matter(g,U)
    assert margin>0 and np.isfinite(U).all()
    print('G4 analytic vs discrete gauge max',np.max(abs(av-v)),'primitive margin',margin,flush=True)
    return g,v,U,dx


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--lane',choices=('G3','G4'),required=True)
    p.add_argument('--n',type=int,default=7);p.add_argument('--R',type=float,default=.25)
    p.add_argument('--steps',type=int,default=2);p.add_argument('--dt',type=float,default=.002)
    a=p.parse_args()
    if a.n<7 or a.n%2==0 or a.R<=0 or a.steps<1 or a.dt<=0:
        p.error('require odd n>=7, positive radius, steps and dt')
    if a.lane=='G3':
        g3.run(a.n,R=a.R,end=a.steps*a.dt,div=8,initial_data=packet3)
    else:
        if a.steps*a.dt>=a.R/4:raise ValueError('diagnostic slab too large')
        g4.run(a.n,a.steps,a.dt,initial_data=lambda n:packet4(n,a.R))
    print('FINITE COMPARATOR ONLY: no native or continuum acceptance',flush=True)

if __name__=='__main__':main()
