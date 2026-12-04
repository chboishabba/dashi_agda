"""Single-frequency terminal matching and uncertainty bounds; not physical calibration."""
import numpy as np

def herm(a):
    return (a+a.conj().T)/2

def terminal(A,B,C):
    A,B,C=map(np.asarray,(A,B,C))
    if not all(np.isfinite(x).all() for x in (A,B,C)):
        raise ValueError('nonfinite operator')
    H=herm(A)
    if np.linalg.eigvalsh(H).min()<=0 or np.linalg.matrix_rank(B)!=B.shape[1]:
        raise ValueError('reopen null or redundant modes')
    W=np.linalg.solve(A,B); V0=np.linalg.solve(A,C)
    Z=B.conj().T@W; U=B.conj().T@V0; R=herm(Z)
    if np.linalg.eigvalsh(R).min()<=0:
        raise ValueError('no strict terminal loss')
    I=np.linalg.solve(R,U)/2
    V=V0-W@I
    P=float(np.vdot(I,R@I).real)
    return Z,U,R,I,V,P

def uncertainty(R,U,dR,dU):
    # Spectral norm error for Hermitian R, Frobenius norm error for U.
    # Bounds exact in real arithmetic; floating evaluation not interval-certified.
    if not (np.isfinite(R).all() and np.isfinite(U).all() and np.isfinite(dR) and np.isfinite(dU) and dR>=0 and dU>=0):
        raise ValueError('invalid uncertainty')
    if not np.allclose(R,R.conj().T):
        raise ValueError('non-Hermitian loss')
    eye=np.eye(R.shape[0]); lo=R-dR*eye; hi=R+dR*eye
    if np.linalg.eigvalsh(lo).min()<=0:
        raise ValueError('coercivity not certified over uncertainty set')
    def norm(M):
        return np.sqrt(max(0.,np.vdot(U,np.linalg.solve(M,U)).real))
    a=max(0.,norm(hi)-dU/np.sqrt(np.linalg.eigvalsh(hi).min()))
    b=norm(lo)+dU/np.sqrt(np.linalg.eigvalsh(lo).min())
    return a*a/4,b*b/4

def selftest():
    rng=np.random.default_rng(369); checks=0
    for n in (3,4,6,9):
        for k in range(16):
            X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            A=X.conj().T@X+np.eye(n)+X-X.conj().T
            B=rng.normal(size=(n,2))+1j*rng.normal(size=(n,2))
            C=rng.normal(size=(n,3))+1j*rng.normal(size=(n,3))
            Z,U,R,I,V,P=terminal(A,B,C)
            H=herm(A); W=np.linalg.solve(A,B)
            assert np.allclose(R,W.conj().T@H@W); checks+=1
            assert np.allclose(B.conj().T@V,Z.conj().T@I); checks+=1
            assert np.allclose(A@V+B@I,C); checks+=1
            assert np.isclose(P,np.vdot(V,C).real-np.vdot(V,H@V).real); checks+=1
            D=np.linalg.cholesky(H).conj().T; Vstar=np.linalg.solve(H,C)/2
            T=np.linalg.lstsq(D@W,D@(np.linalg.solve(A,C)-Vstar),rcond=None)[0]
            assert np.allclose(I,T); checks+=1
            L=np.linalg.inv(Z.conj().T)
            assert np.linalg.eigvalsh(herm(L)).min()>0; checks+=1
            assert np.allclose(np.linalg.solve(A+B@L@B.conj().T,C),V); checks+=1
            dr=np.linalg.eigvalsh(R).min()/4; du=np.linalg.norm(U)/10
            a,b=uncertainty(R,U,dr,du)
            E=herm(rng.normal(size=R.shape)+1j*rng.normal(size=R.shape)); E*=dr/np.linalg.norm(E,2)
            F=rng.normal(size=U.shape)+1j*rng.normal(size=U.shape); F*=du/np.linalg.norm(F)
            p=np.vdot(U+F,np.linalg.solve(R+E,U+F)).real/4
            assert a<=p<=b; checks+=1
    print(f'{checks}/{checks} synthetic terminal controls PASS')
if __name__=='__main__': selftest()
