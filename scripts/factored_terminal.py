"""Source-supported passive terminal quotient, including lossless state modes.
Floating calculations are diagnostics, not certified rank or physical admission.
"""
import numpy as np


def factored_terminal(A,B,G,c,rtol=1e-10):
    """Herm(A)=G G*, F=G c. Work = Re(<T* I,c>)-||T* I||².
    No numerical rank decision is used to certify an upper bound.
    """
    A,B,G,c=map(lambda x:np.asarray(x,complex),(A,B,G,c))
    n=len(A)
    if A.shape!=(n,n) or B.ndim!=2 or G.ndim!=2 or B.shape[0]!=n or G.shape[0]!=n or c.ndim!=2 or c.shape[0]!=G.shape[1] or not B.shape[1] or not G.shape[1]:
        raise ValueError('factor support')
    if not 0<rtol<1 or not all(np.isfinite(x).all() for x in (A,B,G,c)):
        raise ValueError('nonfinite factor or tolerance')
    H=(A+A.conj().T)/2; fact=G@G.conj().T
    if np.linalg.norm(H-fact)>rtol*max(np.linalg.norm(H),np.linalg.norm(fact),1e-300):
        raise ValueError('unpaid loss factor')
    sv=np.linalg.svd(A,compute_uv=False)
    if sv[-1]<=rtol*sv[0]:
        return dict(status='REOPEN_OPERATOR',physical_admission=False)
    F=G@c; W=np.linalg.solve(A,B); V0=np.linalg.solve(A,F)
    Z=B.conj().T@W; U=B.conj().T@V0
    T=B.conj().T@np.linalg.solve(A,G)
    R=T@T.conj().T
    Q,d,Vh=np.linalg.svd(T,full_matrices=False)
    keep=d>rtol*d[0] if len(d) and d[0]>0 else np.zeros(len(d),bool)
    I=Q[:,keep]@((Vh[keep]@c)/(2*d[keep,None]))
    x=V0-W@I; y=T.conj().T@I
    p=float(np.vdot(I,B.conj().T@x).real)
    candidate=float(np.vdot(y,c).real-np.vdot(y,y).real)
    cap=float(np.vdot(c,c).real/4)
    return dict(status='FACTORED_CONDITIONAL',Z=Z,U=U,R=R,T=T,I=I,state=x,
                source_cap=cap,candidate_work=p,projected_work=candidate,
                numerical_rank=int(keep.sum()),rank_certified=False,
                factor_residual=float(np.linalg.norm(H-fact)),
                terminal_residual=float(np.linalg.norm((Z+Z.conj().T)/2-R)),
                source_residual=float(np.linalg.norm(U-T@c)),physical_admission=False)


def wave_terminal(A,B,H,P,a,rtol=1e-10):
    """Natural incident a is power normalized. Never cap by an SVD truncation."""
    H,P,a=map(np.asarray,(H,P,a)); d,V=np.linalg.eigh(H)
    if np.min(d)<0 or not np.allclose(H,H.conj().T):
        raise ValueError('unpaid environmental loss')
    G=np.column_stack((V*np.sqrt(d),P))
    c=np.vstack((np.zeros((len(d),a.shape[1]),complex),2*a))
    return factored_terminal(A,B,G,c,rtol)


def witness(A,B,F,result,target):
    """Conditional unconstrained current witness, not a realizable load design.
    Distinguish failure to find a witness from exclusion by the source ceiling.
    """
    if not np.isfinite(target) or target<0: raise ValueError('target')
    if result['status']!='FACTORED_CONDITIONAL': return dict(status='REOPEN_OPERATOR')
    if target>result['source_cap']: return dict(status='ABOVE_SOURCE_CAP')
    I=result['I']; p=result['candidate_work']; R=result['R']
    # Use the actual linear and quadratic work on the selected ray.
    u=float(np.vdot(I,result['U']).real); q=float(np.vdot(I,R@I).real)
    if target==0: alpha=0.
    elif p<target or u<=0 or u*u<4*q*target: return dict(status='UNRESOLVED_TARGET')
    else: alpha=2*target/(u+np.sqrt(max(0.,u*u-4*q*target)))
    I=alpha*I; x=np.linalg.solve(A,F-B@I)
    return dict(status='CONDITIONAL_CURRENT_WITNESS',current=I,state=x,
                work=float(np.vdot(I,B.conj().T@x).real),physical_admission=False)
