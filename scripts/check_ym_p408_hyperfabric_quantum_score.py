"""Complete literal RC1 Bessel score in the original C3 temporal orbit.
Finite regular fields, not equilibrium sampling or a proof of physical decay.
"""
from itertools import product
from collections import Counter
import numpy as np
from scipy.special import ive
from check_ym_p408_hyperfabric_phase_circulation import OMEGA, mul, conj, expq, ft, plaquette, seam, shift


def score(u,beta):
    # Actual direction-1 parity-selected links: every (1,j) face contains one.
    M,L=u.shape[1:3];s=np.zeros(u.shape[:-2]+(4,))
    for j in (0,2,3):
        a=u[...,j,:];b=u[...,1,:]
        s+=mul(mul(a,np.roll(b,-1,axis=1+j)),conj(np.roll(a,-1,axis=2)))
        ar=np.roll(a,1,axis=1+j);br=np.roll(b,1,axis=1+j)
        s+=mul(mul(conj(ar),br),np.roll(ar,-1,axis=2))
    r=np.linalg.norm(s,axis=-1);x=beta*r
    # log Z(6 beta)-log Z(beta r)-beta(6-r), stable for regular and rough.
    z=np.ones_like(x);mask=x>1e-10;z[mask]=2*ive(1,x[mask])/x[mask]
    z[~mask]=np.exp(-x[~mask]);a=np.log(2*ive(1,6*beta)/(6*beta))-np.log(z)
    t,xx,y,z=np.indices((M,L,L,L));selected=(t+y+z)%2==0
    assert np.max(a)<1e-10
    return (a*selected[None,...]).sum(axis=(2,3,4))


def phase_loop(w,charges,extra=None):
    M=len(w);tail=np.cumsum(charges[::-1])[::-1]-charges
    if extra is not None:tail=tail+extra
    assert sum(charges)%3==0
    a=np.array([1.,0.,0.]);b=a.astype(complex)
    for t in range(M):
        na=np.zeros(3);nb=np.zeros(3,complex)
        for d in range(3):
            na+=w[t,d]*np.roll(a,d);nb+=w[t,d]*OMEGA**((tail[t]*d)%3)*np.roll(b,d)
        a,b=na,nb
    return b[0]/a[0]


def check(u,beta):
    M,L=u.shape[1:3];_,w,_,_=seam(u,beta);n=0
    F=beta*(2*L**3-(plaquette(u,1,2)[...,0]+plaquette(u,1,3)[...,0]).sum(axis=(2,3,4)))/(2*L**3);f=3*ft(F)[2]
    table=np.zeros((M,3,3),complex)
    for s in range(M):
        for d,e in product(range(3),repeat=2):
            ell=np.zeros(M,int);ell[(s-1)%M]=-d;ell[(s+1)%M]=e
            table[s,d,e]=3*ft(score(shift(u,ell),beta))[2,s]
    freq=np.einsum('kd,le,sde->skl',np.array([[OMEGA**(-k*d)/3 for d in range(3)]for k in range(3)]),np.array([[OMEGA**(-k*d)/3 for d in range(3)]for k in range(3)]),table)
    for s,d,e in product(range(M),range(3),range(3)):
        recon=sum(freq[s,k,l]*OMEGA**(k*d+l*e) for k,l in product(range(3),repeat=2));assert abs(recon-table[s,d,e])<1e-11;n+=1
    q=.8;j=2;coeff=Counter()
    for a,b in [(j,1+q*q),(j-1,-q),(j+1,-q)]:
        for k,z in enumerate((1,-2,1)):coeff[(a+k)%M]+=b*z
    exact=0j
    for t,sep,s in product(range(M),coeff,range(M)):
        v=(t+sep)%M;c=np.zeros(M,int);c[t]-=1;c[v]-=1;c[s]-=1;z=0j
        for k,l in product(range(3),repeat=2):
            x=np.zeros(M,int);x[(s-1)%M]+=k;x[s]+=l;z+=freq[s,k,l]*phase_loop(w,c,x)
        exact+=coeff[sep]*f[t]*f[v]*z/(3*M)
    direct=0j;den=0.
    for ell0 in product(range(3),repeat=M-1):
        ell=np.array((0,*ell0));delta=(np.roll(ell,-1)-ell)%3;p=np.prod(w[np.arange(M),delta]);phase=OMEGA**(-ell)
        z=phase*table[np.arange(M),np.roll(delta,1),delta];raw=3*ft(score(shift(u,ell),beta))[2]
        assert np.max(abs(raw-z))<1e-10;n+=1
        x=f*phase;direct+=p*sum(b*np.sum(x*np.roll(x,-sep))for sep,b in coeff.items())*raw.sum()/(3*M);den+=p
    assert abs(exact-direct/den)<1e-10;n+=1
    print('RC1 complete conditional signed score',exact,'direct',direct/den,'error',abs(exact-direct/den),'checks',n,flush=True)
    return n


if __name__=='__main__':
    rng=np.random.default_rng(1369);u=expq(rng.normal(size=(3,6,2,2,2,4,3))*.25/np.sqrt(20))
    print('PASS',check(u,20.),'actual complete nonlinear score comparisons')
