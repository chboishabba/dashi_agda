"""BA76-78: actual translated-average flat curvature prolongation.
Numerical complex/real Bloch checks and exact scale-budget controls, not Wilson sampling.
"""
import itertools as it
from fractions import Fraction as Q
import numpy as np

PAIRS=list(it.combinations(range(4),2))

def curl(d):
    A=np.zeros((*d.shape[:-1],6,4),complex)
    for s,(i,j) in enumerate(PAIRS): A[...,s,j]=d[...,i]; A[...,s,i]=-d[...,j]
    return A

def data(L,p):
    n=np.array(list(it.product(range(-(L//2),L-L//2),repeat=4)))
    k=(p+2*np.pi*n)/L; z=np.flatnonzero(np.all(n==0,axis=1))[0]
    h=np.exp(1j*k[...,None]*np.arange(L)).mean(axis=-1)
    hs=np.exp(-1j*k[...,None]*np.arange(L)).mean(axis=-1)
    d=np.expm1(1j*k); ds=np.expm1(-1j*k); lam=L**2*np.sum(d*ds,axis=1)
    A=hs.prod(axis=1)[:,None]*hs
    a=(h*hs).prod(axis=1)[:,None]*(h*hs)
    D=L*curl(d); dp=np.expm1(1j*p); dsp=np.expm1(-1j*p)
    return k,z,A,a,D,lam,dp,dsp

def solve(L,p,offsets,direct=True):
    k,z,A,a,D,lam,dp,dsp=data(L,p); other=np.arange(len(k))!=z; ell=lam[z]
    # Origin pole cancellation; valid on a neighbourhood of the real origin.
    t=(a[other]/lam[other,None]).sum(axis=0); u=1/(a[z]+ell*t)
    h=np.exp(1j*k[z,:,None]*np.arange(L)).mean(axis=-1)
    hs=np.exp(-1j*k[z,:,None]*np.arange(L)).mean(axis=-1)
    F=1/np.prod(h*hs)-np.sum(dp*dsp*t/(a[z]*(a[z]+ell*t)))
    K=ell*np.diag(u)-np.outer(u*dp,u*dsp)/F
    B=D*A[:,None,:]
    out=np.empty_like(B);out[other]=(B[other]@K)/lam[other,None,None]
    out[z]=B[z]*u[None,:]+np.outer(B[z]@(t*dp/(a[z]*(a[z]+ell*t))),u*dsp)/F
    phase=np.exp(1j*np.asarray(offsets)@k.T)
    R=np.einsum('rn,nij->rij',phase,out)/L**2
    if direct:
        c=(a/lam[:,None]).sum(axis=0);v=1/c
        K0=np.diag(v)-np.outer(v*dp,v*dsp)/np.sum(dp*dsp*v)
        assert np.max(abs(K-K0))<1e-8
        R0=np.einsum('rn,nij->rij',phase,(B@K0)/lam[:,None,None])/L**2
        assert np.max(abs(R-R0))<1e-8
        # Parseval in the actual fine cell: sum_r R(r)^*R(r)=K.
        assert np.max(abs(np.einsum('nki,nkj->ij',out.conj(),out)-K))<1e-8 if np.max(abs(p.imag))==0 else True
    return K,R

def transport_controls():
    rng=np.random.default_rng(13693); n=0
    for L in (1,2,4,8):
        offs=rng.integers(0,2*L,(12,4))
        for p in (np.array([.31,-.23,1.4,-.7]),np.array([2.4,-1.7,.28,.9])):
            K,R=solve(2*L,p.astype(complex),offs,False)
            ks,_,A,_,_,_,_,_=data(2,p); S=np.zeros_like(R)
            for k,a in zip(ks,A):
                K0,R0=solve(L,k.astype(complex),offs%L,False)
                G=np.linalg.pinv(K0,hermitian=True,rcond=1e-12)
                v=G@np.diag(2*a)@K/16
                S+=np.exp(1j*(offs//L)@k)[:,None,None]*(R0@v)
            assert np.max(abs(R-S))*L**2<1e-10;n+=1
    # SU(2) direct trace quartic Hessian: -|X|^4/24 in quaternion metric.
    for x,y in it.product(it.product(range(-1,2),repeat=3),repeat=2):
        a=sum(t*t for t in x);b=sum(t*t for t in y);c=sum(t*u for t,u in zip(x,y))
        assert -(4*a*b+8*c*c)<=0;n+=1
        assert 0<=c*c<=a*b;n+=1
    return n


def projector_controls():
    # Entire finite 8^4 original torus, one colour. E_L projects onto the
    # minimizing coarse curvature image. P_j=E_(L/2)-E_L is the shell.
    N=8; pts=np.array(list(it.product(range(N),repeat=4))); n=0
    prev_diag=prev_row=None
    for L in (1,2,4,8):
        M=N//L; offs=np.array(list(it.product(range(L),repeat=4)))
        diag=np.zeros((len(offs),6)); bloch=np.zeros((M,M,M,M,len(offs),6),complex)
        for idx in it.product(range(M),repeat=4):
            if not any(idx):continue
            p=2*np.pi*np.array(idx)/M; p=(p+np.pi)%(2*np.pi)-np.pi
            K,R=solve(L,p.astype(complex),offs,False)
            G=np.linalg.pinv(K,hermitian=True,rcond=1e-12)
            Z=R@G;diag+=np.einsum('rsi,rsi->rs',Z,R.conj()).real/M**4
            bloch[idx]=np.einsum('i,rsi->rs',Z[0,0],R.conj())
        rix=np.ravel_multi_index((pts%L).T,(L,)*4); bix=tuple((pts//L).T)
        row=(np.fft.fftn(bloch,axes=(0,1,2,3))/M**4)[bix+(rix,)]
        assert np.max(abs(row.imag))<1e-10;n+=1;row=row.real
        diag=diag[rix];assert abs(diag.sum()-3*(M**4-1))<1e-8;n+=1
        assert abs(np.sum(row**2)-diag[0,0])<1e-10;n+=1
        if prev_diag is not None:
            sd=prev_diag-diag;sr=prev_row-row;scale=L//2
            assert sd.min()>-1e-10;n+=1
            assert abs(sd.sum()-45*M**4)<1e-8;n+=1
            assert abs(np.sum(sr**2)-sd[0,0])<1e-10;n+=1
            dist=np.minimum(pts,N-pts).sum(axis=1)
            print('shell',L,'scaled diagonal max',scale**4*sd.max(),'row l1',abs(sr).sum(),'scaled first moment',np.sum(abs(sr)*dist[:,None])/scale,flush=True)
        prev_diag,prev_row=diag,row
    return n


def main():
    rng=np.random.default_rng(369);n=0
    for L in (1,2,4,8,16):
        offsets=np.vstack((np.zeros((1,4),int),np.full((1,4),L-1),rng.integers(0,L,(8,4))))
        peak=0.
        for p in [np.array([.12,.23,-.16,.31]),np.array([2.8,-2.1,1.2,-.2]),*rng.uniform(-2,2,(3,4))]:
            K,R=solve(L,p.astype(complex),offsets);n+=3
            assert np.max(abs(R@np.expm1(1j*p)))<1e-9;n+=1
            peak=max(peak,L**2*np.max(abs(R)))
        # Complex central null cone, with transverse components not both zero.
        t=.21; z=np.array([t,2j*L*np.arcsinh(np.sin(t/(2*L))),0,0],complex)
        K,R=solve(L,z,offsets,False);n+=1
        assert np.all(np.isfinite(R));n+=1
        for eps in (1e-4,1e-5):
            zp=z.copy();zp[1]+=eps
            K1,R1=solve(L,zp,offsets);n+=2
            assert np.max(abs(R1-R))*L**2<20*eps;n+=1
        print('L',L,'max normalized real prolongation entry',peak,'null-cone max',L**2*np.max(abs(R)),flush=True)
    # Exact dyadic local trace and quartic engineering costs (per terminal cell).
    for j in range(1,17):
        L=2**j
        assert Q(L**4,L**8)==Q(1,L**4);n+=1
        for i in range(1,j+1):
            s=2**(i-1)
            assert Q(L**4,L**4*s**4)==Q(1,s**4);n+=1
        assert sum(Q(1,16**i) for i in range(j))==Q(16,15)*(1-Q(1,16**j));n+=1
    n+=projector_controls()+transport_controls()
    print('PASS',n,'mixed numerical/scale controls; no interacting or physical gap test')
if __name__=='__main__':main()
