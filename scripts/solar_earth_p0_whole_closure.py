"""Whole-system conditional receiving decision using existing branch network.
All arrays share declared power-wave coordinates; no inferred Earth boundary.
Numerical spectral extrema, not interval-certified proof or physical admission.
Energy-integrated second moments C (J) include coherent mean if present.
"""
import numpy as np
from scipy.linalg import block_diag
from solar_earth_p0_branch_network import network
from solar_earth_p0_global_receiving import herm

def matrix(A):
    A=np.asarray(A,complex)
    if A.ndim!=2 or not np.isfinite(A).all():raise ValueError("finite matrix")
    return A

def H(A,positive=False):
    A=matrix(A)
    if A.shape[0]!=A.shape[1] or not np.allclose(A,A.conj().T,rtol=1e-10,atol=1e-12):raise ValueError("Hermitian matrix")
    A=herm(A)
    if positive and np.linalg.eigvalsh(A).min()<-1e-10*max(1.,np.linalg.norm(A,2)):raise ValueError("nonpassive metric")
    return A

def norm(A):
    return float(np.linalg.norm(A,2)) if A.size else 0.

def admittance_component(A,trace,Y,R):
    """Common voltage wave convention: e=Y^-1/2(a+b), i=Y^1/2(a-b).
    trace maps retained effort to physical port effort. In spherical
    coordinates u=r E, caller supplies the corresponding SI face trace
    and area metric, not a unit artificial coupling.
    A includes receiver dissipation R and excludes exterior termination.
    """
    A,trace=map(matrix,(A,trace));Y,R=H(Y,True),H(R,True)
    n=len(A);k=len(Y)
    if A.shape!=(n,n) or trace.shape!=(k,n) or R.shape!=A.shape or not k:raise ValueError("trace dimensions")
    D=H(herm(A)-R,True)
    e,V=np.linalg.eigh(Y)
    if e.min()<=0:raise ValueError("positive reference admittance")
    K=trace.conj().T@(V*np.sqrt(e))@V.conj().T
    Q=A+K@K.conj().T
    if np.linalg.cond(Q)>1e12:raise ValueError("unresolved admittance inverse")
    X=2*np.linalg.solve(Q,K)
    # Previous global_receiving uses I-K*X; its power is unchanged
    # by sign, but branch_network.slab uses the opposite voltage wave.
    S=K.conj().T@X-np.eye(k)
    G=herm(X.conj().T@D@X);L=herm(X.conj().T@R@X)
    if norm(np.eye(k)-S.conj().T@S-G-L)>1e-7:raise ValueError("admittance work weld")
    return dict(S=S,G=G,L=L,trace_response=X)

def slab_component(S):
    S=matrix(S);n=len(S)
    if S.shape!=(n,n):raise ValueError("slab ports")
    return dict(S=S,G=H(herm(np.eye(n)-S.conj().T@S),True),L=np.zeros_like(S))

def weld_components(components,external,U):
    """Reuses original network lift; retain internal receiver vs environmental
    loss on the SAME reopened field, not an aggregate loss repartition.
    """
    if not components:raise ValueError("empty network")
    S=block_diag(*[matrix(c["S"]) for c in components])
    G=block_diag(*[H(c["G"],True) for c in components])
    L=block_diag(*[H(c["L"],True) for c in components])
    if S.shape!=G.shape or S.shape!=L.shape or norm(np.eye(len(S))-S.conj().T@S-G-L)>1e-7:raise ValueError("component work law")
    T,D,res,X=network(S,external,U,return_lift=True)
    G,L=herm(X.conj().T@G@X),herm(X.conj().T@L@X)
    if norm(D-G-L)>1e-7:raise ValueError("partition lift")
    return dict(S=T,G=G,L=L,lift=X,residual=max(res,norm(D-G-L)))

def indices(model,source,unresolved):
    n=len(model["S"]);s,u=np.asarray(source,int),np.asarray(unresolved,int)
    if s.ndim!=1 or u.ndim!=1 or not len(s) or sorted(np.r_[s,u].tolist())!=list(range(n)):raise ValueError("exterior source/unknown partition")
    return s,u

def return_closed(model,source,unresolved,R):
    """One supplied passive return. No external excitation on returned ports.
    Matched source-side reference; no change of common incident coordinates.
    """
    s,u=indices(model,source,unresolved);S=matrix(model["S"]);R=matrix(R)
    if R.shape!=(len(u),len(u)) or norm(R)>1+1e-10:raise ValueError("passive return")
    X=np.zeros((len(S),len(s)),complex);X[s]=np.eye(len(s))
    if len(u):
        A=np.eye(len(u))-R@S[np.ix_(u,u)]
        if np.linalg.cond(A)>1e12:raise ValueError("unresolved return resonance")
        X[u]=np.linalg.solve(A,R@S[np.ix_(u,s)])
    T=(S@X)[s];L=herm(X.conj().T@model["L"]@X);G=herm(X.conj().T@model["G"]@X)
    Z=(S@X)[u]
    exterior=herm(Z.conj().T@Z-X[u].conj().T@X[u])
    res=norm(np.eye(len(s))-T.conj().T@T-L-G-exterior)
    if res>1e-7:raise ValueError("return ledger")
    return dict(L=L,G=G,return_loss=exterior,S=T,residual=res)

def return_envelope(model,source,unresolved,r):
    """Uniform conditional receiver operator enclosure for all passive
    returns ||R||<=r with no independent incoming wave on unknown ports.
    If small gain fails use universal passive 0<=L<=I for well-posed returns.
    Neither missing exogenous forcing nor unbounded stored energy is covered.
    """
    s,u=indices(model,source,unresolved);S=matrix(model["S"]);L=H(model["L"],True)
    if not np.isfinite(r) or not 0<=r<=1:raise ValueError("return radius")
    W=L[np.ix_(s,s)];I=np.eye(len(s))
    gap=1-r*norm(S[np.ix_(u,u)])
    if gap<=1e-12:return dict(lower=np.zeros_like(W),upper=I,center=W,radius=None,status="PASSIVITY_ONLY")
    gain=r*norm(S[np.ix_(u,s)])/gap
    v=np.sqrt(max(0.,float(np.linalg.eigvalsh(W).max())))
    e=np.sqrt(max(0.,float(np.linalg.eigvalsh(L[np.ix_(u,u)]).max()))) *gain if len(u) else 0.
    delta=2*v*e+e*e
    # These are Loewner enclosures, not physical receiving matrices.
    lo=W-delta*I;hi=W+delta*I
    if np.linalg.eigvalsh(lo).max()<=0:lo=np.zeros_like(W)
    if np.linalg.eigvalsh(hi).min()>=1:hi=I
    return dict(lower=lo,upper=hi,center=W,radius=delta,status="SMALL_GAIN_REFERENCE")

def interval(x):
    a,b=map(float,x)
    if not np.isfinite([a,b]).all() or a>b:raise ValueError("interval")
    return a,b

def mul(a,b):
    a,b=interval(a),interval(b)
    v=[x*y for x in a for y in b];return min(v),max(v)

def moment_bounds(F,power,moments=(),multipliers=None):
    """Shared PSD source C, tr(C) in power, tr(H_i C) in supplied intervals.
    Every real multiplier vector is a valid dual candidate. Zero is the
    unconditional trace-cap fallback. No fictitious nullspace completion.
    Floating eigenvalues are not outward-rounded certificates.
    """
    F=H(F);p=interval(power)
    if p[0]<0:raise ValueError("source energy")
    moments=list(moments);hs=[H(m["H"]) for m in moments];bs=[interval(m["interval"]) for m in moments]
    if any(x.shape!=F.shape for x in hs):raise ValueError("source frame")
    def evaluate(lam):
        lam=np.asarray(lam,float)
        if lam.shape!=(len(hs),) or not np.isfinite(lam).all():raise ValueError("dual vector")
        Q=F.copy()
        for l,h in zip(lam,hs):Q-=l*h
        e=np.linalg.eigvalsh(herm(Q));lo,hi=mul((e[0],e[-1]),p)
        for l,b in zip(lam,bs):
            x,y=mul((l,l),b);lo+=x;hi+=y
        return lo,hi
    candidates=[np.zeros(len(hs))]+([] if multipliers is None else list(multipliers))
    vals=[evaluate(x) for x in candidates]
    lo=max(x[0] for x in vals);hi=min(x[1] for x in vals)
    if lo>hi+1e-8:raise ValueError("inconsistent source constraints or numerical failure")
    return lo,hi

def decision(blocks,cost0,cost1):
    """Spectral energy bins, disjoint support IDs, common source in each
    baseline/candidate pair. Inputs must include all restoration/control
    charges as interval bounds; no assumption of restored physical state.
    Returns conditional numerical discrimination, not physical verdict.
    """
    if not blocks:raise ValueError("empty energy partition")
    ids=set();absolute=np.zeros(2);increment=np.zeros(2)
    for b in blocks:
        key=b["support_id"]
        if not key or key in ids:raise ValueError("duplicate source support")
        ids.add(key)
        if not b.get("common_frame_receipt"):raise ValueError("unpaid common source frame")
        a,z=b["baseline"],b["candidate"];eta0,eta1=b["eta0"],b["eta1"]
        if not all(np.isfinite(x) and 0<=x<=1 for x in (eta0,eta1)):raise ValueError("efficiency")
        lo0,hi0=H(a["lower"]),H(a["upper"]);lo1,hi1=H(z["lower"]),H(z["upper"])
        H(hi0-lo0,True);H(hi1-lo1,True)
        if lo0.shape!=lo1.shape:raise ValueError("different source frames")
        def low(F):return moment_bounds(F,b["energy_J"],b.get("moments",()),b.get("multipliers"))[0]
        def high(F):return moment_bounds(F,b["energy_J"],b.get("moments",()),b.get("multipliers"))[1]
        absolute+=np.array([low(eta1*lo1),high(eta1*hi1)])
        # Same C in both arms, rather than independent maximizing sources.
        increment+=np.array([low(eta1*lo1-eta0*hi0),high(eta1*hi1-eta0*lo0)])
    c0,c1=interval(cost0),interval(cost1)
    if min(c0[0],c1[0])<0:raise ValueError("external charges")
    absolute-=np.array(c1[::-1]);increment-=np.array([c1[1]-c0[0],c1[0]-c0[1]])
    status="CONDITIONAL_POSITIVE" if min(absolute[0],increment[0])>0 else "CONDITIONAL_EXCLUDED" if min(absolute[1],increment[1])<=0 else "UNRESOLVED"
    return dict(absolute_J=absolute.tolist(),incremental_J=increment.tolist(),status=status,physical_net="UNKNOWN",physical_admission=False)

def reverse_required_energy(F,target):
    """Necessary common incident energy for positive target using most
    favourable source direction; does not assert attainable covariance."""
    F=H(F);target=float(target)
    if not np.isfinite(target) or target<0:raise ValueError("target")
    cap=float(np.linalg.eigvalsh(F).max())
    return dict(best_direction_gain=cap,necessary_energy_J=0. if target==0 else target/cap if cap>0 else None,
                impossible_positive_target=target>0 and cap<=0,physical_admission=False)

def selftest():
    from solar_earth_p0_branch_network import slab
    from scipy.constants import elementary_charge as q,electron_mass as me,proton_mass as mp
    # Matched positive admittance: no reflected voltage wave.
    a=admittance_component([[2]],[[1]],[[2]],[[1]])
    assert np.allclose(a["S"],0) and np.allclose(a["G"],.5) and np.allclose(a["L"],.5)
    # Open circuit and short limit signs. The old scattering convention
    # produces the opposite reflection phase for both.
    assert np.allclose(admittance_component([[0]],[[1]],[[1]],[[0]])["S"],1)
    assert np.allclose(admittance_component([[1e9]],[[1]],[[1]],[[0]])["S"],-1,atol=1e-8)
    rng=np.random.default_rng(369);count=3
    for _ in range(32):
        A=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4));D=A.conj().T@A+np.eye(4)
        v=admittance_component(D+1j*H(herm(A)),np.eye(4),np.eye(4),D*.3)
        # Physical slab and an admittance component now share voltage waves.
        S,_=slab(2e-5,[[1e8,-q,me,.1],[1e8,q,mp,.1]],2*np.pi,1000.,1.)
        z=weld_components([v,slab_component(S[0])],[0,1,2,5],np.array([[0,1],[1,0]]))
        bounds=return_envelope(z,[0,1],[2,3],.5)
        for _ in range(8):
            R=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2));R*=.5/max(norm(R),1e-300)
            w=return_closed(z,[0,1],[2,3],R)["L"]
            assert np.linalg.eigvalsh(w-bounds["lower"]).min()>-1e-8
            assert np.linalg.eigvalsh(bounds["upper"]-w).min()>-1e-8
            count+=2
    F=np.diag([1.,-1.]);mom=[dict(H=np.diag([1.,0.]),interval=[2.,2.])]
    assert np.allclose(moment_bounds(F,[3,3],mom,[[2.]]),[1,1]);count+=1
    b=dict(support_id="fixture",common_frame_receipt="manufactured",baseline=dict(lower=np.eye(2)*.1,upper=np.eye(2)*.1),candidate=dict(lower=np.eye(2)*.5,upper=np.eye(2)*.5),eta0=1.,eta1=1.,energy_J=[10,10])
    z=decision([b],[0,0],[1,1]);assert z["status"]=="CONDITIONAL_POSITIVE" and np.allclose(z["incremental_J"],[3,3]);count+=1
    assert reverse_required_energy(F,2)["necessary_energy_J"]==2;count+=1
    print(count,"whole-closure manufactured checks PASS")
if __name__=="__main__":selftest()
