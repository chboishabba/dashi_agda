#!/usr/bin/env python3
"""Native averaged symbol complex continuation and free composite obstruction.
Numerical complex-grid diagnostics, exact rational Gaussian moment checks.
"""
from itertools import product
from fractions import Fraction as Q
import numpy as np


def symbol(p,L):
    # Holomorphic continuation of |h|^2 and |d|^2 on real torus.
    # Central alias removed analytically; no angular quotient singularity.
    p=np.asarray(p,complex)
    ns=np.arange(-(L//2),(L+1)//2)
    P=p+2*np.pi*np.array(list(product(ns,repeat=4)))
    h2=(np.sinc(P/(2*np.pi))/np.sinc(P/(2*np.pi*L)))**2
    lam=np.sum((2*L*np.sin(P/(2*L)))**2,axis=1)
    z=np.flatnonzero(np.all(P==p,axis=1))[0]
    a=h2[z].prod()*h2[z]; ell=lam[z]
    mask=np.arange(len(P))!=z
    tail=np.sum(h2[mask].prod(axis=1)[:,None]*h2[mask]/lam[mask,None],axis=0)
    u=1/(a+ell*tail)
    d=np.expm1(1j*p); ds=np.expm1(-1j*p); w=d*ds
    F=1/h2[z].prod()-np.sum(w*tail/(a*(a+ell*tail)))
    K=ell*np.diag(u)-np.outer(u*d,u*ds)/F
    return K


def reference(p,L):
    P=p+2*np.pi*np.array(list(product(np.arange(-(L//2),(L+1)//2),repeat=4)))
    h2=(np.sinc(P/(2*np.pi))/np.sinc(P/(2*np.pi*L)))**2
    lam=np.sum((2*L*np.sin(P/(2*L)))**2,axis=1)
    c=np.sum(h2.prod(axis=1)[:,None]*h2/lam[:,None],axis=0)
    d=np.expm1(1j*p); u=1/c
    return np.diag(u)-np.outer(u*d,u*d.conj())/np.sum(u*abs(d)**2)


def gaussian_checks():
    count=0; err=0.; null=0.; drift=0.
    rng=np.random.default_rng(20261204)
    for p in [np.zeros(4),np.array([1e-8,0,0,0]),np.array([.2,0,0,0]),np.array([.3,-.4,.5,.6])]+list(rng.uniform(-np.pi,np.pi,(12,4))):
        for L in (1,2,4,8):
            K=symbol(p,L)
            if np.any(p):
                e=np.max(abs(K-reference(p,L)));err=max(err,e);assert e<1e-10;count+=1
            else: assert np.max(abs(K))==0;count+=1
            assert np.max(abs(K@np.expm1(1j*p)))<1e-10;count+=1
            if p[1:].tolist()==[0.,0.,0.]:
                w=4*np.sin(p[0]/2)**2
                assert abs(K[1,1]-w/(1-(1-L**-2)*w/6))<1e-10;count+=1
        for y in (np.zeros(4),np.array([.01,-.01,.005,.01])):
            z=p+1j*y
            for L in (2,4,8):
                K=symbol(z,L);n=np.max(abs(K@np.expm1(1j*z)));null=max(null,n);assert n<1e-10;count+=1
                D=L**2*np.max(abs(K-symbol(z,2*L)));drift=max(drift,D)
                assert np.isfinite(D);count+=1 # diagnostic only, not analytic bound
    # Complex null cone at nonzero p: central denominator exactly zero in limit.
    # p=(t, 2i asinh(sin(t/2))), lambda_1=0.
    for t in (.01,.05,.1):
        p=np.array([t,2j*np.arcsinh(np.sin(t/2)),0,0]); K=symbol(p,1)
        assert np.max(abs(K@np.expm1(1j*p)))<1e-12;count+=1
        assert np.max(abs(K+np.outer(np.expm1(1j*p),np.expm1(-1j*p))))<1e-12;count+=1
    print('numerical symbol checks',count,'real error',err,'complex Ward error',null,'scaled adjacent drift max',drift,flush=True)


def composite_checks():
    count=0
    for L in (2,3,4,6,8,12):
        w=4*np.sin(np.pi*np.arange(L)/L)**2
        W=np.array(np.meshgrid(w,w,w,w,indexing='ij'));s=W.sum(axis=0)
        c=np.divide(W[1]+W[2],s,out=np.zeros_like(s),where=s>0)
        C=np.fft.ifftn(c).real
        assert abs(C.flat[0]-float(Q(L**4-1,2*L**4)))<1e-12;count+=1
        # constant f=1 on fixed physical unit torus, a=1/L
        var=2*L**4*np.sum(C*C)
        assert var>=2*L**4*C.flat[0]**2-1e-10;count+=1
        print('L',L,'Var/L^4',var/L**4,flush=True)
    for eig in product(range(-3,4),repeat=4):
        if not any(eig):continue
        v=2*sum(x*x for x in eig);m4=3*v*v+48*sum(x**4 for x in eig)
        assert m4<=15*v*v;count+=1
        assert Q(v*v,4*m4)>=Q(1,60);count+=1
    print('composite checks',count,'including 12 numerical variance checks',flush=True)

if __name__=='__main__':
    gaussian_checks();composite_checks()
