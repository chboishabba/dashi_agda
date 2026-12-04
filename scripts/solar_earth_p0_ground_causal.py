"""Causal finite ground DtN from the original Maxwell cochain owner.
A supplied physical trace identifies ground boundary electric cochains
with the SAME atmospheric spherical effort. No local MT impedance is
silently promoted to a full-domain DtN, nor is absent exterior filled.
"""
import numpy as np
from solar_earth_p0_maxwell import maxwell


def validate(model,n):
    if not model.get("geometry_receipt"):raise ValueError("ground trace provenance")
    S,D,J=[np.asarray(model[k],float) for k in ("S","D","J")]
    N=len(S)
    if n<1 or N<n or any(a.shape!=(N,N) or not np.isfinite(a).all() for a in (S,D,J)):
        raise ValueError("ground state support")
    for a in (S,D):
        scale=max(np.linalg.norm(a,2),1e-300)
        if np.linalg.norm(a-a.T,2)>1e-12*scale:raise ValueError("ground symmetric metric")
        if np.linalg.eigvalsh((a+a.T)/2).min()<-1e-12*scale:raise ValueError("nonpassive ground metric")
    if np.linalg.eigvalsh((S+S.T)/2).min()<=0:raise ValueError("ground storage not positive")
    if np.linalg.norm(J+J.T,2)>1e-12*max(np.linalg.norm(J,2),1e-300):
        raise ValueError("ground exchange")
    return S,D,J


def from_cochains(Me,He,Je,W,C,D,G,boundary_edges,trace,geometry_receipt):
    """Retain original Maxwell incidence and material matrices; restrict
    only the boundary electric coordinates by the declared trace.
    All other electric and magnetic coordinates are reopened exactly
    in this finite subspace. trace maps u=r*E coefficients into edge
    voltage integrals; orientations and metric require independent proof.
    """
    M,H,J=maxwell(Me,He,Je,W,C,D,G)
    ne=len(Me);nm=len(W);edges=np.asarray(boundary_edges)
    T=np.asarray(trace,float)
    if edges.ndim!=1 or not np.issubdtype(edges.dtype,np.integer) or not len(edges) or len(set(edges))!=len(edges) or np.any(edges<0) or np.any(edges>=ne):
        raise ValueError("ground boundary edge support")
    if T.ndim!=2 or T.shape[0]!=len(edges) or not T.shape[1] or not np.isfinite(T).all():raise ValueError("boundary trace")
    n=T.shape[1]; interior=np.setdiff1d(np.arange(ne),edges)
    lift=np.zeros((ne+nm,n+len(interior)+nm))
    lift[edges,:n]=T
    lift[interior,n+np.arange(len(interior))]=1.
    lift[ne:,n+len(interior):]=np.eye(nm)
    model=dict(S=lift.T@M@lift,D=lift.T@H@lift,J=lift.T@J@lift,
               lift=lift,geometry_receipt=geometry_receipt,
               boundary_edges=edges,interior_edges=interior,
               trace=T,surface_dimension=n,physical_admission=False)
    validate(model,n)
    return model


def response(model,n,omega):
    """Schur response of the actual causal matrices. Reopen every
    internal field, including magnetic storage; no fitting of Y(omega).
    """
    if not np.isfinite(omega) or omega<=0:raise ValueError("ground frequency")
    S,D,J=validate(model,n)
    Q=D-J+1j*omega*S
    if len(S)==n:X=np.empty((0,n),complex)
    else:
        Qi=Q[n:,n:];si=1/np.sqrt(np.diag(S)[n:])
        A=si[:,None]*Qi*si[None,:]
        F=si[:,None]*Q[n:,:n]
        X=-si[:,None]*np.linalg.solve(A,F)
    U=np.vstack((np.eye(n),X));Y=Q[:n]@U
    work=U.conj().T@D@U
    h=lambda a:(a+a.conj().T)/2
    interior=float(np.linalg.norm((Q@U)[n:])/max(np.linalg.norm(Q@U),np.linalg.norm(Q[n:,:n]),1e-300))
    loss=float(np.linalg.norm(h(Y)-h(work))/max(np.linalg.norm(h(Y)),np.linalg.norm(work),1e-300))
    if max(interior,loss)>1e-7:raise ValueError("unresolved ground DtN")
    return dict(admittance=Y,reopen=U,dissipation=h(work),interior_residual=interior,
                work_residual=loss,physical_admission=False,outward_enclosure=False)


def conductive_cells(cells,n):
    """SI cell conductivity/permittivity pullback on actual supplied
    electric cochains. Use the SAME trace for storage and Joule work.
    Conductivity must be symmetric PSD, not a fitted frequency matrix.
    """
    M=np.zeros((n,n));H=M.copy();seen=set()
    for cell in cells:
        key=cell["cell_id"]
        if key in seen:raise ValueError("duplicate cell")
        seen.add(key)
        P=np.asarray(cell["electric_trace"],float);sigma=np.asarray(cell["sigma_S_m"],float)
        eps=np.asarray(cell["epsilon_F_m"],float);V=float(cell["volume_m3"])
        if P.shape!=(3,n) or sigma.shape!=(3,3) or eps.shape!=(3,3) or not np.isfinite(V) or V<=0 or not all(np.isfinite(a).all() for a in (P,sigma,eps)):
            raise ValueError("ground cell support")
        for a in (sigma,eps):
            if not np.allclose(a,a.T,rtol=1e-12,atol=0) or np.linalg.eigvalsh(a).min()<0:raise ValueError("ground material passivity")
        if np.linalg.eigvalsh(eps).min()<=0:raise ValueError("ground permittivity")
        M+=V*P.T@eps@P;H+=V*P.T@sigma@P
    if not seen:raise ValueError("empty ground")
    return M,H


def selftest():
    from itertools import combinations
    edges=list(combinations(range(4),2));faces=list(combinations(range(4),3))
    def incidence(high,low):
        A=np.zeros((len(high),len(low)),int)
        for i,t in enumerate(high):
            for j in range(len(t)):A[i,low.index(t[:j]+t[j+1:])]=(-1)**j
        return A
    G=incidence(edges,[(i,) for i in range(4)]);C=incidence(faces,edges);D=incidence([(0,1,2,3)],faces)
    m=from_cochains(np.eye(6),np.eye(6),np.zeros((6,6)),np.eye(4),C,D,G,[0,1,2],[[1,0],[0,1],[1,1]],"manufactured tetrahedron")
    for w in (.1,1.,10.):
        z=response(m,2,w)
        assert z["work_residual"]<1e-10 and z["interior_residual"]<1e-10
        assert np.linalg.eigvalsh(z["dissipation"]).min()>=-1e-10
        assert np.allclose(m["lift"][[0,1,2],:2],m["trace"])
    print("causal ground cochain controls PASS (manufactured only)")
if __name__=="__main__":selftest()
