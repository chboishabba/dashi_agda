"""Finite checks for the shell connection homotopy and bracket Gram.
Exact integer cochains and numerical actual translated-average flat projectors.
Not a nonlinear chart, full determinant, or physical-gap test.
"""
import itertools as it
import numpy as np

PAIRS=list(it.combinations(range(4),2))

def d(f):
    out={}
    for I,x in f.items():
        for k in range(4):
            if k in I:continue
            J=tuple(sorted((*I,k)));z=(-1)**sum(i<k for i in I)*(np.roll(x,-1,k)-x)
            out[J]=out.get(J,0)+z
    return out

def H(f):
    # Periodic version: pi^0 is basepoint evaluation; pi^1 uses a unit mass at 0.
    out={}
    for I,x in f.items():
        y=x.copy()
        for k in range(4):
            if k in I:
                z=y.copy();sl=[slice(None)]*4;sl[k]=0;sl=tuple(sl)
                z[sl]-=y.sum(axis=k);z=np.roll(np.cumsum(z,axis=k),1,k);z[sl]=0
                J=tuple(i for i in I if i!=k);out[J]=out.get(J,0)+(-1)**sum(i<k for i in I)*z
                z=np.zeros_like(y);z[sl]=y.sum(axis=k);y=z
            else:y=np.broadcast_to(np.take(y,[0],axis=k),y.shape).copy()
    return out

def pi(f):
    out={}
    for I,x in f.items():
        y=x.copy()
        for k in range(4):
            if k in I:
                z=np.zeros_like(y);sl=[slice(None)]*4;sl[k]=0;z[tuple(sl)]=y.sum(axis=k);y=z
            else:y=np.broadcast_to(np.take(y,[0],axis=k),y.shape).copy()
        out[I]=y
    return out

def arr(f):return np.stack([f[I] for I in sorted(f)])

def cochain():
    rng=np.random.default_rng(369);n=0
    for N in (3,4,5):
        for p in range(5):
            f={I:rng.integers(-4,5,(N,)*4) for I in it.combinations(range(4),p)}
            a,b,c=d(H(f)),H(d(f)),pi(f)
            for I in f:
                assert np.array_equal(a.get(I,0)+b.get(I,0),f[I]-c[I]);n+=1
    return n

def curvature(dv):
    C=np.zeros((6,4),complex)
    for k,(i,j) in enumerate(PAIRS):C[k,j]=dv[i];C[k,i]=-dv[j]
    return C

def coarse_project(f,L):
    # Actual additive translated-average stationary curvature projector E_L.
    N=f.shape[0];M=N//L;F=np.fft.fftn(f,axes=range(4));out=np.zeros_like(F)
    aliases=np.array(list(it.product(range(L),repeat=4)))
    for z in it.product(range(M),repeat=4):
        if not any(z):continue
        ix=(np.array(z)+M*aliases)%N;key=tuple(ix.T);k=2*np.pi*ix/N
        h=np.exp(1j*k[...,None]*np.arange(L)).mean(-1);m=L*h.prod(1)[:,None]*h
        D=[curvature(np.expm1(1j*u)) for u in k];w=np.sum(abs(np.expm1(1j*k))**2,axis=1)
        C=np.diag((abs(m)**2/w[:,None]).sum(0));dp=np.expm1(2j*np.pi*np.array(z)/M)
        T=np.eye(4)-np.outer(dp,dp.conj())/np.vdot(dp,dp);G=np.linalg.pinv(T@C@T,hermitian=True,rcond=1e-12)
        # Column range D(k) diag(conj(m))/w; project orthogonally in fine-face metric.
        R=np.stack([a*b.conj()[None,:]/v for a,b,v in zip(D,m,w)]);R=R.reshape(-1,4)
        V=F[key].reshape(-1);P=R@G@R.conj().T
        out[key]=(P@V).reshape(-1,6)
    return np.fft.ifftn(out,axes=range(4)).real

def projector():
    rng=np.random.default_rng(1369);n=0;N=4
    f=rng.normal(size=(N,)*4+(6,));parts=[]
    for s in (1,2):
        a=coarse_project(f,s);b=coarse_project(f,2*s);c=a-b;parts.append(c)
        assert np.max(abs(coarse_project(c,s)-c))<1e-10;n+=1
        assert np.max(abs(coarse_project(c,2*s)))<1e-10;n+=1
        F={I:c[...,j] for j,I in enumerate(PAIRS)}
        assert np.max(abs(arr(d(F))))<1e-10;n+=1
        assert np.max(abs(arr(d(H(F)))-arr(F)))<1e-10;n+=1
    assert abs(np.vdot(*parts))<1e-9;n+=1
    return n

def gram():
    rng=np.random.default_rng(369);n=0
    for a,b in ((3,4),(5,2),(7,6)):
        U=rng.integers(-2,3,(12,a));V=rng.integers(-2,3,(12,b));K=U@U.T;J=V@V.T
        X=rng.integers(-2,3,(12,12));X=X+X.T;Y=rng.integers(-2,3,(12,12));Y=Y+Y.T
        A=U.T@X@V;B=U.T@Y@V
        assert np.sum(A*B)==np.trace(X@K@Y@J);n+=1
        assert np.sum(A*A)>=0;n+=1
        assert np.sum((A+B)**2)==np.sum(A*A)+2*np.sum(A*B)+np.sum(B*B);n+=1
    from fractions import Fraction as Q
    for j in range(1,21):
        for m in range(j+1):
            assert sum(Q(1,4**(j-i)) for i in range(j-m+1))<=Q(4,3*4**m);n+=1
    return n

if __name__=='__main__':
    a,b,c=cochain(),projector(),gram();print('PASS',a+b+c,'controls:',a,'exact cochain,',b,'actual flat projector,',c,'exact Gram/scale')
