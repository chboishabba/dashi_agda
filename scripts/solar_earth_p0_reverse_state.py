"""Reverse actual inertial/entropy midpoint, not independent state resets.
Conditional finite chart; no physical actuator or reservoir inferred.
"""
import numpy as np
from scipy.sparse import csr_matrix,kron,diags
from scipy.sparse.linalg import splu
from scipy.optimize import linprog
from solar_earth_p0_path_inertial import advance,velocity_trace
from solar_earth_p0_entropy import gradient,reverse_heat


def inventory_fibre(G,W,N,target,dt,velocity_limit):
    """Necessary one-step inventory reachability in the SAME flux chart.
    Linear feasibility in midpoint velocities with donor-positive split
    fluxes. A split solution can include canceling counterflows; their
    removal only relaxes donor bounds. No force or momentum sufficiency.
    """
    G=np.asarray(G,float);N=np.asarray(N,float);target=np.asarray(target,float)
    W=csr_matrix(W);nv,k=N.shape;ne=len(G);d=W.shape[1];nf=ne*k
    cap=np.broadcast_to(np.asarray(velocity_limit,float),(d,))
    if target.shape!=N.shape or np.any(N<=0) or np.any(target<=0) or dt<=0 or not np.isfinite(dt) or not np.isfinite(cap).all() or np.any(cap<0):
        raise ValueError("inventory support")
    if not np.isfinite(N).all() or not np.isfinite(target).all() or W.shape!=(nf,3*nv*k) or G.shape!=(ne,nv):raise ValueError("flux chart")
    if not np.array_equal(G,np.sign(G)) or np.any((G==1).sum(axis=1)!=1) or np.any((G==-1).sum(axis=1)!=1):raise ValueError('oriented graph')
    from scipy.sparse import hstack,vstack,eye,coo_matrix
    Z=kron(csr_matrix(G.T),eye(k),format="csr")
    # f+ - f- = dt W v; inventory increment = Z(f+-f-)
    Aeq=vstack([hstack([-dt*W,eye(nf),-eye(nf)]),
                hstack([csr_matrix((nv*k,d)),Z,-Z])],format="csr")
    ii=[];jj=[]
    for e,g in enumerate(G):
        for s in range(k):
            ii.extend([int(np.argmin(g))*k+s,int(np.argmax(g))*k+s])
            jj.extend([e*k+s,nf+e*k+s])
    donor=coo_matrix((np.ones(len(ii)),(ii,jj)),shape=(nv*k,2*nf)).tocsr()
    Aub=hstack([csr_matrix((nv*k,d)),donor],format="csr")
    sol=linprog(np.r_[np.zeros(d),np.ones(2*nf)],A_ub=Aub,b_ub=N.ravel(),
                A_eq=Aeq,b_eq=np.r_[np.zeros(nf),(target-N).ravel()],
                bounds=[(-c,c) for c in cap]+[(0,None)]*(2*nf),method="highs")
    if not sol.success:
        return dict(status="NUMERICAL_INFEASIBILITY_OR_FAILURE",solver_status=int(sol.status),certified=False)
    v=sol.x[:d];F=(dt*(W@v)).reshape(ne,k)
    return dict(status="INVENTORY_CANDIDATE",midpoint_velocity=v.reshape(nv,k,3),
                transfer=F,residual=float(np.linalg.norm(N+G.T@F-target)),
                certified=False)


def reverse_step(args,wave,entropy,midpoint_velocity,entropy_target=None):
    """Given midpoint species velocity, derive field, transport, and
    necessary physical force using exactly the existing midpoint pencil.
    Then replay the forward nonlinear owner, not a new simulator.
    args matches path_inertial.advance positional arguments.
    """
    base,K,L,G,C,x,N,P,U,m,charge,form,el,vol,ta,tb,area,B,nu,dt,other=args
    N=np.asarray(N,float);P=np.asarray(P,float);x=np.asarray(x,float);G=np.asarray(G,float)
    E,c,theta,ref=map(lambda a:np.asarray(a,float),entropy)
    nv,k=N.shape;n=len(x)
    v=np.asarray(midpoint_velocity,float).reshape(-1)
    if v.shape!=(3*nv*k,) or not np.isfinite(v).all():raise ValueError("midpoint velocity")
    z=advance(*args,wave=wave,frozen_only=True)
    M,A=z["M"],z["A"];W=z["velocity_trace"]
    Mx=M[:n,:n];Mv=z["material_storage"]
    Axx=A[:n,:n];Axv=A[:n,n:];Avx=A[n:,:n];Avv=A[n:,n:]
    # xmid solves the actual field row; x1=2*xmid-x0.
    Cx=diags(1/np.sqrt(Mx.diagonal()))
    lhs=(Cx@(2*Mx/dt-Axx)@Cx).tocsc()
    xm=Cx@splu(lhs).solve(Cx@(2*(Mx@x)/dt+Axv@v+z["force"][:n]))
    # Same entropy flux and secant discrete gradient as entropy.midpoint.
    Z=kron(csr_matrix(G.T),csr_matrix(np.eye(k)),format="csr")@W
    s=E/N;se=(s[np.argmin(G,axis=1)]+s[np.argmax(G,axis=1)])/2
    Zs=kron(csr_matrix(G.T),csr_matrix(np.eye(k)),format="csr")@diags(se.ravel())@W
    dn=dt*(Z@v).reshape(nv,k);de=dt*(Zs@v).reshape(nv,k)
    mu,t,_=gradient(N,E,vol,c,theta,ref,dn,de)
    thermo=-Z.T@mu.ravel()-Zs.T@t.ravel()
    v0=(P/(N[:,:,None]*np.asarray(m)[None,:,None])).ravel()
    force=(2*(Mv@(v-v0))/dt-Avx@xm-Avv@v-thermo).reshape(nv,k,3)
    first=advance(*args,wave=wave,entropy=entropy,material_force=force)
    q=np.zeros_like(E)
    if entropy_target is not None:
        q=reverse_heat(first["N"],first["entropy_data"]["entropy"],entropy_target,vol,c,theta,ref)
        first=advance(*args,wave=wave,entropy=entropy,material_force=force,external_heat=q)
    actual=first["midpoint_velocity"].ravel()
    scale=max(np.linalg.norm(v),np.linalg.norm(actual),1e-30)
    return dict(force=force,heat=q,result=first,field_endpoint_target=2*xm-x,
                inventory_endpoint_target=N+dn,
                midpoint_replay_relative=float(np.linalg.norm(actual-v)/scale),
                field_replay_error=float(np.linalg.norm(first["state"]-(2*xm-x))),
                inventory_replay_error=float(np.linalg.norm(first["N"]-(N+dn))),
                physically_admitted=False)


def reverse_history(args, waves, dt, entropy, velocities, entropy_targets=None):
    """Whole prescribed velocity path, solved backward locally into forces
    and then forward through the same evolving state. No source selection.
    The resulting control schedule is a candidate for independent replay,
    not a robust policy over unknown histories.
    """
    dt=np.asarray(dt,float)
    if dt.ndim!=1 or not len(dt) or len(waves)!=len(dt) or len(velocities)!=len(dt):raise ValueError("history support")
    targets=[None]*len(dt) if entropy_targets is None else entropy_targets
    if len(targets)!=len(dt):raise ValueError("entropy target schedule")
    a=list(args);E,*eos=entropy
    start=[np.array(a[i],copy=True) for i in (5,6,7,8,20)]+[np.array(E,copy=True)]
    forces=[];heats=[];checks=[]
    for j,h in enumerate(dt):
        a[19]=float(h)
        z=reverse_step(tuple(a),waves[j],(E,*eos),velocities[j],targets[j])
        v=z["result"]
        for i,key in zip((5,6,7,8,20),("state","N","P","U","other")):a[i]=v[key]
        E=v["entropy_data"]["entropy"]
        forces.append(z["force"]);heats.append(z["heat"])
        checks.append({k:z[k] for k in ("midpoint_replay_relative","field_replay_error","inventory_replay_error")})
    end=[a[i] for i in (5,6,7,8,20)]+[E]
    residual={k:float(np.linalg.norm(x-y)) for k,x,y in zip(
        ("field","inventory","momentum","thermal_pool","boundary_charge","entropy"),end,start)}
    return dict(material_force_schedule=np.asarray(forces),heat_schedule=np.asarray(heats),
                restoration_residuals=residual,replay_checks=checks,physically_admitted=False)




def shoot_restoration(args,waves,dt,entropy,velocity_origin,velocity_basis,
                      coefficient_bounds,coordinate_scales,entropy_targets=None,max_evaluations=40):
    """Coarse full-history shooting on a supplied geometry basis.
    Every evaluation solves the entire target trajectory on the
    actual nonlinear owner. Never optimize the incident source.
    Componentwise positive coordinate scales define the residual metric.
    Finite numerical candidate search, no global feasibility guarantee.
    """
    from scipy.optimize import least_squares
    dt=np.asarray(dt,float);origin=np.asarray(velocity_origin,float);basis=np.asarray(velocity_basis,float)
    shape=(len(dt),*np.asarray(args[7]).shape)
    if origin.shape!=shape or basis.ndim!=2 or basis.shape[0]!=origin.size or not basis.shape[1]:
        raise ValueError("history geometry")
    if not np.isfinite(origin).all() or not np.isfinite(basis).all():raise ValueError("finite history geometry")
    bounds=np.asarray(coefficient_bounds,float)
    if bounds.shape!=(basis.shape[1],2) or not np.isfinite(bounds).all() or np.any(bounds[:,0]>=bounds[:,1]):
        raise ValueError("finite coefficient box")
    names=("field","inventory","momentum","thermal_pool","boundary_charge","entropy")
    scale=np.asarray([coordinate_scales[k] for k in names],float)
    if not np.isfinite(scale).all() or np.any(scale<=0) or type(max_evaluations)!=int or max_evaluations<=0:
        raise ValueError("residual scales or budget")
    def produce(c):
        velocities=(origin.ravel()+basis@c).reshape(shape)
        return reverse_history(args,waves,dt,entropy,velocities,entropy_targets)
    best=None;failures=0
    def residual(c):
        nonlocal best,failures
        try:
            z=produce(c)
            r=np.array([z["restoration_residuals"][k] for k in names])/scale
            if not np.isfinite(r).all():raise ValueError("nonfinite endpoint")
            if best is None or np.linalg.norm(r)<best[0]:best=(float(np.linalg.norm(r)),np.array(c),z)
            return r
        except (ValueError,RuntimeError,np.linalg.LinAlgError,FloatingPointError):
            failures+=1
            # A failed evaluation is not an infeasibility certificate.
            return np.full(len(names),1e12)
    start=(bounds[:,0]+bounds[:,1])/2
    sol=least_squares(residual,start,bounds=(bounds[:,0],bounds[:,1]),max_nfev=max_evaluations)
    if best is None:return dict(status="NO_NUMERICAL_CANDIDATE",failed_evaluations=failures,physical_admission=False)
    score,c,z=best
    return dict(status="NUMERICAL_CANDIDATE",coefficients=c,scaled_restoration_residual=score,
                optimizer_status=int(sol.status),failed_evaluations=failures,
                history=z,physical_admission=False,restoration_certified=False)


def selftest():
    from check_path_inertial import graph,fixture
    from solar_earth_p0_path_current import chart
    rows,S,J,K=fixture(1);n=len(S);vertices,edges,ta,tb=graph()
    L,G,C0,C1=chart(rows,1,vertices,edges,n);C=np.r_[C0,C1];nv=len(vertices)
    N=np.full((nv,3),10.);E=N*.01;m=np.array([1.,2.,3.])*1e-8
    q=np.array([-1.,1.,0.])*1e-4;el=np.array([[1,0,1],[0,1,1]])
    vol=np.ones(nv);area=np.ones(len(edges));B=np.tile([0.,0.,1e-5],(nv,1));nu=np.full((nv,2),1e4)
    eos=(np.full(3,1.5),np.full(3,1e-8),np.full(3,10.));dt=1e-5
    args=((S,np.zeros_like(S),J),K,L,G,C,np.zeros(n),N,np.zeros((nv,3,3)),np.zeros(nv),m,q,np.zeros(3),el,vol,ta,tb,area,B,nu,dt,np.zeros(K.shape[1]))
    W=velocity_trace(N,vol,G,ta,tb,area)
    f=inventory_fibre(G,W,N,N,dt,1.)
    assert f["status"]=="INVENTORY_CANDIDATE" and f["residual"]<1e-10
    assert inventory_fibre(G,W,N,N+1,dt,1.)["status"]!="INVENTORY_CANDIDATE"
    V=csr_matrix((n,1));wave=dict(P=V,R=V@V.T,receiver_factor=V,incident=np.zeros(1),eta=1.)
    v=np.zeros((nv,3,3));z=reverse_step(args,wave,(E,*eos),v,entropy_target=E)
    assert z["midpoint_replay_relative"]<1e-6 or np.linalg.norm(z["result"]["midpoint_velocity"])<1e-12
    assert np.allclose(z["result"]["N"],N) and np.allclose(z["result"]["entropy_data"]["entropy"],E)
    h=reverse_history(args,[wave,wave],[dt,dt],(E,*eos),[v,v],[E,E])
    assert h["material_force_schedule"].shape==(2,nv,3,3)
    assert h["restoration_residuals"]["inventory"]<1e-10
    print("reverse state controls PASS (manufactured, not physical admission)")


if __name__=="__main__":selftest()
