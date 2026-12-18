"""Finite-dimensional indirect dissipation and neutral backreaction.
Numerical rank diagnostics only; no physical calibration or interval proof.
"""
import numpy as np
from scipy.linalg import expm, solve_continuous_lyapunov
from solar_earth_p0_material import material, cross_matrix

def invariant_modes(M,H,J,rtol=1e-10):
    M,H,J=map(lambda a:np.asarray(a,float),(M,H,J))
    if not 0<rtol<1 or not all(np.isfinite(a).all() for a in (M,H,J)):
        raise ValueError("invalid input")
    if not np.allclose(M,M.T) or not np.allclose(H,H.T) or not np.allclose(J,-J.T):
        raise ValueError("invalid energy geometry")
    d,V=np.linalg.eigh(M)
    if d.min()<=0: raise ValueError("storage not positive")
    S=(V/np.sqrt(d))@V.T
    K=S@J@S; D=S@H@S
    d,V=np.linalg.eigh(D)
    if d.min() < -rtol*max(1.,np.linalg.norm(D,2)):
        raise ValueError("negative dissipation")
    # Scale K before powers to avoid arbitrary units dominating rank.
    L=(V*np.sqrt(np.maximum(d,0)))@V.T
    A=K/max(1.,np.linalg.norm(K,2))
    blocks=[]; B=L
    for _ in range(len(M)):
        blocks.append(B); B=B@A
    O=np.vstack(blocks); _,s,Vh=np.linalg.svd(O,full_matrices=True)
    rank=int(np.sum(s>rtol*s[0])) if len(s) and s[0]>0 else 0
    N=Vh[rank:].T; Q=Vh[:rank].T
    F=K-D
    Fc=Q.T@F@Q
    result=dict(rank=rank,unresolved=N,resolved=Q,singular_values=s,
        invariant_residual=float(np.linalg.norm(F@N-N@(N.T@F@N))),
        loss_residual=float(np.linalg.norm(D@N)),normalized_generator=F,
        exact_rank_certified=False)
    if rank and np.max(np.linalg.eigvals(Fc).real)<0:
        P=solve_continuous_lyapunov(Fc.T,-np.eye(rank))
        result.update(lyapunov=P,lyapunov_residual=float(np.linalg.norm(Fc.T@P+P@Fc+np.eye(rank))),
            decay_candidate=float(1/np.linalg.eigvalsh(P).max()) if np.linalg.eigvalsh(P).min()>0 else None)
    return result

def neutral_cell(B,species,P,V,volume):
    # E=P e, u=V v, E'=P e+u cross B = P e - [B]_x V v.
    # Both generalized forces are negative adjoints of the SAME j.
    B,P,V=map(lambda a:np.asarray(a,float),(B,P,V))
    if not np.isfinite(volume) or volume<=0: raise ValueError("cell volume")
    S,*_=material(B,species)
    Q=np.hstack([P,-cross_matrix(B)@V])
    A=volume*Q.T@S@Q
    return (A+A.T)/2,-(A-A.T)/2,Q

def selftest():
    rng=np.random.default_rng(369); checks=0
    for _ in range(32):
        M=np.eye(3); H=np.diag([1.,0.,0.])
        J=np.array([[0.,1.,0.],[-1.,0.,0.],[0.,0.,0.]])
        r=invariant_modes(M,H,J)
        assert r["rank"]==2; checks+=1
        assert r["invariant_residual"]<1e-10 and r["loss_residual"]<1e-10; checks+=1
        assert r["decay_candidate"]>0 and r["lyapunov_residual"]<1e-10; checks+=1
        assert np.allclose(expm(r["normalized_generator"]*2)@r["unresolved"],r["unresolved"]); checks+=1
        B=rng.normal(size=3)*5e-5; q=1.602176634e-19
        sp=[[1e11,-q,9.109e-31,1000.],[1e11,q,2.656e-26,20.]]
        P=rng.normal(size=(3,3)); V=rng.normal(size=(3,2))
        H,J,Q=neutral_cell(B,sp,P,V,2.)
        x=rng.normal(size=5); S,*_=material(B,sp)
        E=Q@x; j=S@E
        assert np.allclose((H-J)@x,2*Q.T@j); checks+=1
        assert np.isclose(x@H@x,2*E@j); checks+=1
        assert np.allclose(J,-J.T); checks+=1
        assert np.linalg.eigvalsh(H).min()>=-1e-10; checks+=1
    print(f"{checks}/{checks} synthetic indirect dissipation and neutral coupling checks PASS")
if __name__=="__main__": selftest()
