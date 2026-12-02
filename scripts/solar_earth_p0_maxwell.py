"""Compatible finite Maxwell cochain comparator; calibrated inputs required.
Electric effort e, magnetic flux b, magnetic effort h=W b.
No physical source or planetary mesh is inferred from these matrices.
"""
import numpy as np
from solar_earth_p0_physical_assembly import assemble_cells
from solar_earth_p0_causal import assemble, midpoint

def maxwell(Me,He,Je,W,C,D,G):
    Me,He,Je,W,C,D,G=map(lambda x:np.asarray(x,float),(Me,He,Je,W,C,D,G))
    if not all(np.isfinite(x).all() for x in (Me,He,Je,W,C,D,G)):
        raise ValueError("nonfinite")
    n=len(Me); m=len(W)
    if any(a.shape!=(n,n) for a in (Me,He,Je)) or W.shape!=(m,m) or C.shape!=(m,n) or D.ndim!=2 or D.shape[1]!=m or G.ndim!=2 or G.shape[0]!=n:
        raise ValueError("incompatible cochain dimensions")
    for a in (Me,W):
        if not np.allclose(a,a.T) or np.linalg.eigvalsh(a).min()<=0:
            raise ValueError("storage metric")
    if not np.allclose(He,He.T) or np.linalg.eigvalsh(He).min() < -1e-12 or not np.allclose(Je,-Je.T):
        raise ValueError("material energy")
    if not np.array_equal(D@C,np.zeros((len(D),n))) or not np.array_equal(C@G,np.zeros((m,G.shape[1]))):
        raise ValueError("incidence does not form a complex")
    # State (e,h), not (e,b). b=W^-1 h.
    M=np.block([[Me,np.zeros((n,m))],[np.zeros((m,n)),np.linalg.inv(W)]])
    H=np.block([[He,np.zeros((n,m))],[np.zeros((m,n)),np.zeros((m,m))]])
    J=np.block([[Je,C.T],[-C,np.zeros((m,m))]])
    return M,H,J

def step(Me,He,Je,W,C,D,G,e,b,q,f,dt):
    """Electric source f is a signed current cochain, including boundary
    injection. Charge updated by the SAME total current, not independently.
    No magnetic source is allowed in this restricted comparator."""
    M,H,J=maxwell(Me,He,Je,W,C,D,G)
    n=len(e); x=np.r_[e,W@b]; source=np.r_[f,np.zeros(len(b))]
    y,supply,loss=midpoint(M,H,J,x,source,dt)
    en=y[:n]; bn=np.linalg.solve(W,y[n:]); em=(e+en)/2
    current=(He-Je)@em-f
    qn=q-dt*G.T@current
    return en,bn,qn,supply,loss

def selftest():
    # Oriented tetrahedron: vertices, edges, faces, volume.
    from itertools import combinations
    vertices=list(range(4)); edges=list(combinations(vertices,2)); faces=list(combinations(vertices,3))
    def incidence(high,low):
        a=np.zeros((len(high),len(low)),dtype=int)
        for i,s in enumerate(high):
            for j in range(len(s)):
                a[i,low.index(s[:j]+s[j+1:])]=(-1)**j
        return a
    G=incidence(edges,[(v,) for v in vertices]); C=incidence(faces,edges); D=incidence([tuple(vertices)],faces)
    rng=np.random.default_rng(369); checks=0
    for k in range(64):
        n=len(edges); m=len(faces)
        X=rng.normal(size=(n,n)); Me=X.T@X+np.eye(n); He=np.eye(n); Je=X-X.T
        X=rng.normal(size=(m,m)); W=X.T@X+np.eye(m)
        e=rng.normal(size=n); b=C@rng.normal(size=n); q=G.T@Me@e; f=rng.normal(size=n)
        en,bn,qn,s,l=step(Me,He,Je,W,C,D,G,e,b,q,f,.1)
        assert np.allclose(D@bn,D@b); checks+=1
        assert np.allclose(G.T@Me@en,qn); checks+=1
        E=lambda e,b:(e@Me@e+b@W@b)/2
        assert np.isclose(E(en,bn)-E(e,b),s-l); checks+=1
        assert l>=0; checks+=1
        assert np.allclose((bn-b)/.1,-C@((e+en)/2)); checks+=1
        try: maxwell(Me,He,Je,W,C+1,D,G)
        except ValueError: checks+=1
        else: raise AssertionError("bad incidence admitted")
    print(f"{checks}/{checks} synthetic compatible Maxwell controls PASS")
if __name__=="__main__": selftest()
