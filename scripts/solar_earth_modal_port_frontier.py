#!/usr/bin/env python3
"""Conditional loaded-state and port-reachability frontier, not Earth calibration."""
import numpy as np

def frontier(A, H, B, C):
    # A is open-circuit admittance, H its strictly positive Hermitian part,
    # B maps allowable terminal currents into full source coordinates.
    # C columns are weighted natural-source realizations, Q=C C*.
    A,H,B,C=map(np.asarray,(A,H,B,C))
    if not np.allclose(H,(A+A.conj().T)/2):
        raise ValueError("wrong dissipation owner")
    if np.linalg.eigvalsh(H).min()<=0:
        raise ValueError("unpaid semidefinite/null mode")
    V0=np.linalg.solve(A,C)
    W=np.linalg.solve(A,B)
    Vstar=np.linalg.solve(H,C)/2
    # All voltages attainable by arbitrary terminal currents form affine
    # V0 + range(W). This relaxes passivity and common load constraints.
    D=np.linalg.cholesky(H).conj().T
    Z=np.linalg.lstsq(D@W,D@(Vstar-V0),rcond=None)[0]
    Vrel=V0+W@Z
    upper=float(np.trace(C.conj().T@np.linalg.solve(H,C)).real/4)
    gap=float(np.linalg.norm(D@(Vrel-Vstar))**2)
    return upper, upper-gap, Vrel

def evaluate(A,B,C,L):
    # Same load for every source column, passive Hermitian part.
    R=(L+L.conj().T)/2
    if np.linalg.eigvalsh(R).min() < -1e-12:
        raise ValueError("active load")
    V=np.linalg.solve(A+B@L@B.conj().T,C)
    Y=B.conj().T@V
    return float(np.trace(Y.conj().T@R@Y).real),V

def stable_linear(J,H,M,B,L):
    # Storage U=x* M x/2, M xdot=(J-H-B L B*)x+f.
    # Strict H is a sufficient common Lyapunov certificate, not a nonlinear claim.
    if not (np.allclose(J,-J.conj().T) and np.allclose(H,H.conj().T) and np.allclose(M,M.conj().T)):
        raise ValueError("invalid energy geometry")
    R=H+B@((L+L.conj().T)/2)@B.conj().T
    if np.linalg.eigvalsh(M).min()<=0 or np.linalg.eigvalsh(R).min()<=0:
        raise ValueError("no strict energy certificate")
    return np.linalg.eigvals(np.linalg.solve(M,J-H-B@L@B.conj().T))

def selftest():
    rng=np.random.default_rng(369)
    checks=0
    for n in (3,4,5,8):
        for _ in range(12):
            X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            J=X-X.conj().T
            H=X.conj().T@X+np.eye(n)
            A=H-J
            C=rng.normal(size=(n,3))+1j*rng.normal(size=(n,3))
            B=np.eye(n)[:,:2]
            u,p,_=frontier(A,H,B,C)
            # Full-port conjugate match attains available work exactly.
            full,V=evaluate(A,np.eye(n),C,A.conj().T)
            assert np.isclose(full,u); checks+=1
            assert np.allclose(V,np.linalg.solve(H,C)/2); checks+=1
            L=np.diag([1.,2.])
            actual,_=evaluate(A,B,C,L)
            assert actual>=-1e-10 and actual<=p+1e-9 and p<=u+1e-9; checks+=1
            assert np.max(stable_linear(J,H,np.eye(n),B,L).real)<0; checks+=1
    print(f"{checks}/{checks} synthetic loaded-port controls PASS")
if __name__=="__main__":selftest()
