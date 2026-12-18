"""Physical cell-to-cochain assembly, conditional on calibrated SI inputs.
No scalar OMNI proxy is promoted into an excitation vector.
"""
import numpy as np
from solar_earth_p0_material import material, cross_matrix
from solar_earth_p0_terminal import terminal

def assemble_cells(cells,n):
    H=np.zeros((n,n)); J=H.copy(); M=H.copy(); f=np.zeros(n)
    ids=set()
    for c in cells:
        key=c["cell_id"]
        if key in ids: raise ValueError("duplicate physical cell")
        ids.add(key)
        P=np.asarray(c["electric_trace"],float)
        B=np.asarray(c["B_T"],float); u=np.asarray(c["neutral_m_s"],float)
        V=float(c["volume_m3"]); eps=float(c["permittivity_F_m"])
        if P.shape!=(3,n) or u.shape!=(3,) or not np.isfinite(P).all() or not np.isfinite(u).all() or not np.isfinite([V,eps]).all() or min(V,eps)<=0:
            raise ValueError("invalid cell support")
        S,*_=material(B,c["species"])
        A=V*P.T@S@P
        H+=(A+A.T)/2; J-=(A-A.T)/2
        M+=V*eps*P.T@P
        f-=V*P.T@S@np.cross(u,B)
    return M,H,J,f

def interface(Q,Ga,Gb,T):
    # Q is the power-coordinate generator, not the state-coordinate generator.
    T,Ga,Gb=map(np.asarray,(T,Ga,Gb))
    for G in (Ga,Gb):
        if not np.allclose(G,G.T) or np.linalg.eigvalsh(G).min()<=0:
            raise ValueError("invalid interface metric")
    adj=np.linalg.solve(Ga,T.T@Gb)
    W=Gb@T
    Q=np.asarray(Q)
    if Q.shape!=(len(Ga)+len(Gb),)*2 or not np.allclose(Q,-Q.T):
        raise ValueError("invalid exchange generator")
    return Q+np.block([[np.zeros_like(Ga),-W.T],[W,np.zeros_like(Gb)]]),adj

def observation_fibre(A,y,radius,rtol=1e-10):
    A,y=np.asarray(A,float),np.asarray(y,float)
    if A.ndim!=2 or y.shape!=(A.shape[0],) or not len(y) or not np.isfinite(A).all() or not np.isfinite(y).all() or not np.isfinite(radius) or radius<0 or not 0<rtol<1:
        raise ValueError("invalid whitened observation")
    U,s,Vh=np.linalg.svd(A,full_matrices=True)
    rank=int(np.sum(s>rtol*s[0])) if len(s) else 0
    E=Vh[:rank].T@((U[:,:rank].T@y)/s[:rank])
    residual=np.linalg.norm(A@E-y)
    # Discarded nonzero singular directions are not exact null directions.
    return dict(center=E,unresolved_basis=Vh[rank:].T,rank=rank,
                singular_values=s,residual=residual,
                truncated_model_feasible=residual<=radius,
                resolved_radius=np.sqrt(max(0,radius**2-residual**2))/s[rank-1] if rank and residual<=radius else None,
                exact_nullspace_certified=False)

def selftest():
    rng=np.random.default_rng(369); checks=0
    for k in range(32):
        n=3; P=rng.normal(size=(3,n)); B=rng.normal(size=3)*5e-5
        u=rng.normal(size=3)*100; e=rng.normal(size=n)*.01
        q=1.602176634e-19; sp=[[1e11,-q,9.109e-31,1000],[1e11,q,2.656e-26,20]]
        c=dict(cell_id=k,electric_trace=P,B_T=B,neutral_m_s=u,volume_m3=2.,permittivity_F_m=8.854e-12,species=sp)
        M,H,J,f=assemble_cells([c],n)
        S,*_=material(B,sp); E=P@e; wind=np.cross(u,B)
        assert np.allclose((H-J)@e-f,2*P.T@S@(E+wind)); checks+=1
        assert np.isclose(e@H@e,2*E@S@E); checks+=1
        assert np.allclose(J,-J.T); checks+=1
        # Lab electric work = neutral-frame friction minus wind work.
        j=S@(E+wind)
        assert np.isclose(e@((H-J)@e-f),2*((E+wind)@j-wind@j)); checks+=1
        T=rng.normal(size=(2,3)); Ga=np.diag([1.,2.,3.]); Gb=np.diag([4.,5.])
        Q,adj=interface(np.zeros((5,5)),Ga,Gb,T)
        x=rng.normal(size=3); y=rng.normal(size=2)
        assert np.isclose((T@x)@Gb@y,x@Ga@adj@y); checks+=1
        assert np.allclose(Q,-Q.T); checks+=1
        A=np.array([[1.,0.,0.],[0.,1.,0.]])
        o=observation_fibre(A,A@x,.1)
        assert o["rank"]==2 and np.allclose(A@o["unresolved_basis"],0); checks+=1
        assert np.isclose(o["resolved_radius"],.1); checks+=1
    print(f"{checks}/{checks} conditional physical assembly controls PASS")
if __name__=="__main__": selftest()
