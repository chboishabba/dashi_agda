"""Actual RC1 retained-only unit tilt: exact conditional phase transfer.
Finite original compact fields; no equilibrium, continuum or gap inference.
"""
from itertools import product
from collections import Counter
import numpy as np
from check_ym_p408_hyperfabric_phase_circulation import OMEGA, expq, ft, plaquette, seam, shift
from check_ym_p408_hyperfabric_quantum_score import score


def orbit_transfer(w,V,t,c,insert=None):
    M=len(w);assert sum(c)%3==0;tail=np.cumsum(c[::-1])[::-1]-c
    # Each row d is the previous seam increment, column e the current.
    A=np.exp(t*V-t*V.max(axis=(1,2),keepdims=True))*w[:,None,:]
    den=0j;num=0j
    for k in range(3):
        D=np.eye(3,dtype=complex);N=D.copy()
        for s in range(M):
            d=A[s]*OMEGA**((k*np.arange(3))%3)[None,:]
            b=A[s]*OMEGA**(((k+tail[s])*np.arange(3))%3)[None,:]
            if insert is not None and s==insert[0]:b=b*insert[1]
            D=D@d;N=N@b
        den+=np.trace(D);num+=np.trace(N)
    assert den.real>0 and abs(den.imag)<1e-10*den.real
    return num/den


def check(u,beta):
    M,L=u.shape[1:3];_,w,_,_=seam(u,beta)
    F=beta*(2*L**3-(plaquette(u,1,2)[...,0]+plaquette(u,1,3)[...,0]).sum(axis=(2,3,4)))/(2*L**3);f=ft(F)
    V=np.zeros((M,3,3));R=np.zeros((M,3,3),complex)
    for s,d,e in product(range(M),range(3),range(3)):
        ell=np.zeros(M,int);ell[(s-1)%M]=-d;ell[(s+1)%M]=e;r=score(shift(u,ell),beta)[:,s]
        V[s,d,e]=r.sum();R[s,d,e]=sum(OMEGA**i*r[i] for i in range(3))
    coeff=Counter();q=.8;j=2
    for a,b in [(j,1+q*q),(j-1,-q),(j+1,-q)]:
        for k,z in enumerate((1,-2,1)):coeff[(a+k)%M]+=b*z
    rows=[];n=0
    for ell0 in product(range(3),repeat=M-1):
        ell=np.array((0,*ell0));delta=(np.roll(ell,-1)-ell)%3;ix=(np.arange(M),np.roll(delta,1),delta)
        r=score(shift(u,ell),beta);z=OMEGA**(-ell)*R[ix]
        assert np.max(abs(r.sum(axis=0)-V[ix]))<1e-10;n+=1
        assert np.max(abs(3*ft(r)[2]-z))<1e-10;n+=1
        Fp=np.stack([np.roll(F[:,s],-ell[s]) for s in range(M)],axis=1)
        Q=sum(b*(Fp*np.roll(Fp,-sep,axis=1)).mean(axis=1) for sep,b in coeff.items())
        zr=3*ft(r.sum(axis=1))[2];zq=3*ft(Q)[2]
        rows.append((np.prod(w[np.arange(M),delta]),r.sum(),Q.mean(),zq*zr.conjugate()/3))
    for tilt in (0.,.5,1.):
        val=0j;cov=0j
        for i,sep in product(range(M),coeff):
            j=(i+sep)%M;b=coeff[sep]/M
            for a in range(3):
                d=(-a)%3;c=np.zeros(M,int);c[i]+=a;c[j]+=d
                val+=b*f[a,i]*f[d,j]*orbit_transfer(w,V,tilt,c)
                d=(-1-a)%3
                for s in range(M):
                    c=np.zeros(M,int);c[i]+=a;c[j]+=d;c[s]+=1
                    cov+=b*f[a,i]*f[d,j]*orbit_transfer(w,V,tilt,c,(s,R[s].conjugate()))
        p=np.array([x[0]*np.exp(tilt*x[1]) for x in rows]);p/=p.sum()
        q0=sum(y*x[2] for y,x in zip(p,rows));r0=sum(y*x[3] for y,x in zip(p,rows))
        assert abs(val-q0)<1e-10;n+=1
        assert abs(cov-r0)<1e-10;n+=1
        print('tilt',tilt,'raw Q orbit',val.real,'signed Q-score orbit',cov,'error',abs(cov-r0),flush=True)
    print('PASS',n,'full-strength actual conditional orbit comparisons');return n

if __name__=='__main__':
    rng=np.random.default_rng(1369);u=expq(rng.normal(size=(3,6,2,2,2,4,3))*.25/np.sqrt(20))
    check(u,20.)
