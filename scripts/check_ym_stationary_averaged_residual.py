#!/usr/bin/env python3
"""Stationary free transfer and spatial averaged residual comparator.
Exact symbolic oscillator and finite lattice incidence checks; not nonlinear YM.
"""
from itertools import product
import sympy as S
import numpy as np


def run():
    count = 0
    t = S.symbols('t', positive=True)
    omega2 = (t - 1/t)**2
    alpha = (t*t - 1/t**2)/2
    # t >= 1 parametrises omega >= 0, alpha = omega sqrt(1+omega²/4).
    A = 1 + omega2/2 + alpha
    assert S.simplify(A-t*t) == 0; count += 1
    assert S.simplify(alpha-(1+omega2/2-1/A)) == 0; count += 1
    assert S.simplify(alpha**2-omega2*(1+omega2/4)) == 0; count += 1
    assert S.simplify((1/A)**2+2*alpha/A-1) == 0; count += 1
    # Exact 3D cochain commutation on integer fields, dyadic and direct maps.
    rng = np.random.default_rng(1205)
    def curl(a):
        return np.stack([(np.roll(a[...,j],-1,axis=i)-a[...,j])-(np.roll(a[...,i],-1,axis=j)-a[...,i]) for i,j in ((0,1),(0,2),(1,2))],axis=-1)
    def avg(a,L,axes):
        n=a.shape[0]; m=n//L
        out=np.zeros((m,m,m,len(axes)),dtype=np.int64)
        for y in product(range(L),repeat=3):
            for j,I in enumerate(axes):
                for shifts in product(range(L),repeat=len(I)):
                    z=list(y)
                    for i,d in zip(I,shifts): z[i]+=d
                    b=a[...,j]
                    for i,d in enumerate(z): b=np.roll(b,-d,axis=i)
                    out[...,j]+=b[::L,::L,::L]
        return out
    edges=((0,),(1,),(2,)); faces=((0,1),(0,2),(1,2))
    for n,L in ((4,2),(6,2),(8,2),(8,4),(9,3)):
        for _ in range(4):
            a=rng.integers(-5,6,size=(n,n,n,3),dtype=np.int64)
            q=avg(a,L,edges); d=curl(a)
            assert np.array_equal(curl(q),avg(d,L,faces)); count+=q.size
            assert np.sum(q*q)<=L**5*np.sum(a*a); count+=1
    print('PASS',count,'exact symbolic/integer checks (finite free comparator)')
    # Independent floating-point alias quotient check; labelled separately.
    worst=0.; tests=0
    for L in (2,3,4,8,16):
        for p in product((-np.pi,-1.,0.,1.,np.pi),repeat=3):
            p=np.array(p); k=p/L
            h=np.array([np.mean(np.exp(1j*np.arange(L)*z)) for z in k])
            diag=np.prod(h)*h
            assert np.min(abs(diag))>=(2/np.pi)**4-1e-12
            df=np.exp(1j*k)-1; dc=np.exp(1j*p)-1
            assert np.max(abs(L*diag*df-np.prod(h)*dc))<1e-12
            if np.linalg.norm(df)>1e-10:
                _,_,vh=np.linalg.svd(df.conj().reshape(1,3),full_matrices=True)
                V=vh.conj().T[:,1:]
                Pc=np.eye(3)-np.outer(dc,dc.conj())/np.vdot(dc,dc)
                # Nyquist phases obey the same incidence identity.
                s=np.linalg.svd(Pc@np.diag(diag)@V,compute_uv=False)[-1]
                assert s>=(2/np.pi)**4-1e-12
                worst=max(worst,1/s)
            tests+=1
    print('PASS',tests,'floating alias quotient checks; max inverse singular value',worst)

if __name__=='__main__': run()
