"""Semidefinite terminal frontier and charge-compatible causal Maxwell load.
Numerical diagnostic, not an interval certificate or calibrated Earth model.
"""
import numpy as np
from solar_earth_p0_terminal import herm
from solar_earth_p0_maxwell import maxwell
from solar_earth_p0_causal import midpoint

def frontier(A,B,C,rtol=1e-10):
    A,B,C=map(np.asarray,(A,B,C))
    if not 0<rtol<1 or not all(np.isfinite(x).all() for x in (A,B,C)):
        raise ValueError("invalid inputs")
    H=herm(A)
    if np.linalg.eigvalsh(H).min() < -rtol*np.linalg.norm(H,2):
        raise ValueError("active operator")
    s=np.linalg.svd(A,compute_uv=False)
    if s[-1]<=rtol*s[0]:
        return dict(status="REOPEN_OPERATOR",singular_values=s)
    W=np.linalg.solve(A,B); V=np.linalg.solve(A,C)
    Z=B.conj().T@W; U=B.conj().T@V; R=herm(Z)
    d,Q=np.linalg.eigh(R)
    scale=max(np.max(np.abs(d)),np.linalg.norm(Z,2))
    if d.min() < -rtol*scale: raise ValueError("active terminal")
    if np.any(d<=rtol*scale):
        # No numerical rank truncation may certify a finite upper bound.
        return dict(status="REOPEN_TERMINAL",Z=Z,U=U,R=R,
                    unresolved=Q[:,d<=rtol*scale],eigenvalues=d)
    I=np.linalg.solve(R,U)/2
    return dict(status="STRICT_TERMINAL",Z=Z,U=U,R=R,I=I,
                upper=float(np.vdot(I,R@I).real))

def loaded_step(Me,He,Je,W,C,D,G,e,b,q,z,B,T,L,K,f,dt):
    """Electric-only receiver port. L is direct useful+parasitic conductance;
    T,K define causal internal storage. No magnetic injection.
    Returned receiver dissipation is an optimistic useful-work ceiling."""
    M,H,J=maxwell(Me,He,Je,W,C,D,G)
    B,T,L,K=map(lambda a:np.asarray(a,float),(B,T,L,K))
    n=len(e); m=len(b); p=len(z)
    if B.shape[0]!=n or T.shape!=(B.shape[1],p) or L.shape!=(B.shape[1],)*2 or K.shape!=(p,p):
        raise ValueError("receiver shape")
    for a in (L,K):
        if not np.isfinite(a).all() or not np.allclose(a,a.T) or np.linalg.eigvalsh(a).min()<=0:
            raise ValueError("receiver metric")
    if not all(np.isfinite(a).all() for a in (B,T,e,b,q,z,f)) or not np.isfinite(dt) or dt<=0:
        raise ValueError("invalid state")
    P=np.vstack([B,np.zeros((m,B.shape[1]))])
    S=np.block([[M,np.zeros((n+m,p))],[np.zeros((p,n+m)),K]])
    loss=np.block([[H+P@L@P.T,np.zeros((n+m,p))],[np.zeros((p,n+m)),np.eye(p)]])
    Q=np.block([[J,-P@T],[T.T@P.T,np.zeros((p,p))]])
    x=np.r_[e,W@b,z]; source=np.r_[f,np.zeros(m+p)]
    y,work,diss=midpoint(S,loss,Q,x,source,dt)
    en=y[:n]; bn=np.linalg.solve(W,y[n:n+m]); zn=y[n+m:]
    em=(e+en)/2; zm=(z+zn)/2; v=B.T@em
    I=L@v+T@zm
    qn=q-dt*G.T@((He-Je)@em+B@I-f)
    env=dt*em@He@em; receiver=dt*(v@L@v+zm@zm)
    return dict(e=en,b=bn,q=qn,z=zn,source_work=work,
                environmental_loss=env,receiver_dissipation=receiver,
                receiver_input_work=dt*v@I,
                storage_change=(y@S@y-x@S@x)/2,
                receiver_storage_change=(zn@K@zn-z@K@z)/2,
                loss_residual=diss-env-receiver)

def selftest():
    from itertools import combinations
    def inc(high,low):
        a=np.zeros((len(high),len(low)),int)
        for i,s in enumerate(high):
            for j in range(len(s)): a[i,low.index(s[:j]+s[j+1:])]=(-1)**j
        return a
    v=list(range(4)); edges=list(combinations(v,2)); faces=list(combinations(v,3))
    G=inc(edges,[(i,) for i in v]); C=inc(faces,edges); D=inc([tuple(v)],faces)
    rng=np.random.default_rng(369); checks=0
    for k in range(64):
        n,m=6,4; Me=np.eye(n); He=np.eye(n); Je=np.zeros((n,n)); W=np.eye(m)
        B=rng.normal(size=(n,2)); T=rng.normal(size=(2,2)); L=np.eye(2); K=np.eye(2)
        e=rng.normal(size=n); b=C@rng.normal(size=n); q=G.T@Me@e
        z=rng.normal(size=2); f=rng.normal(size=n)
        a=loaded_step(Me,He,Je,W,C,D,G,e,b,q,z,B,T,L,K,f,.1)
        assert np.allclose(D@a["b"],D@b); checks+=1
        assert np.allclose(G.T@Me@a["e"],a["q"]); checks+=1
        assert np.isclose(a["storage_change"],a["source_work"]-a["environmental_loss"]-a["receiver_dissipation"]); checks+=1
        assert np.isclose(a["receiver_input_work"],a["receiver_storage_change"]+a["receiver_dissipation"]); checks+=1
        assert np.isclose(a["loss_residual"],0); checks+=1
        M,H,J=maxwell(Me,He,Je,W,C,D,G)
        P=np.vstack([B,np.zeros((m,2))]); F=np.r_[f,np.zeros(m)][:,None]
        A=H-J+1j*M
        t=frontier(A,P,F); assert t["status"]=="STRICT_TERMINAL"; checks+=1
        Z,U,R=t["Z"],t["U"],t["R"]
        I=np.linalg.solve(Z+L,U)
        power=np.vdot(I,L@I).real
        gap=np.vdot(I-t["I"],R@(I-t["I"])).real
        assert np.isclose(power+gap,t["upper"]); checks+=1
        assert frontier(H-J,P,F)["status"]=="REOPEN_OPERATOR"; checks+=1
    assert frontier(np.diag([1.,1j]),np.eye(2),np.ones((2,1)))["status"]=="REOPEN_TERMINAL"; checks+=1
    print(f"{checks}/{checks} synthetic loaded Maxwell controls PASS")
if __name__=="__main__": selftest()
