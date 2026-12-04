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
    names=("field","inventory","momentum","thermal_pool","boundary_charge","entropy")
    differences={k:np.asarray(x)-np.asarray(y) for k,x,y in zip(names,end,start)}
    residual={k:float(np.linalg.norm(d)) for k,d in differences.items()}
    return dict(material_force_schedule=np.asarray(forces),heat_schedule=np.asarray(heats),
                restoration_residuals=residual,restoration_differences=differences,
                replay_checks=checks,physically_admitted=False)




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



def restored_work_search(common,arm,incident,dt,velocity_origin,velocity_basis,
                         coefficient_bounds,coordinate_tolerances,force_limit,
                         heat_limit,best_passive_net_J=None,seeds=(),max_evaluations=40):
    """Finite joint search in the ACTUAL nonlinear reverse material chart.

    Fixed independent incident samples, same initial state and receiver.
    For each coefficient vector, infer forces/heat using reverse_history,
    then independently forward-replay those schedules using same_state.
    All six return coordinates are constrained separately; finite search
    and tolerance are numerical only. No physical reachability from a
    supplied coefficient chart or force/heat box is inferred.
    best_passive_net_J is an independently justified interval over the
    entire declared passive class, not a single weak reference.
    """
    from solar_earth_p0_same_state import paired_history
    a,dt,origin,B,box=map(lambda x:np.asarray(x,float),
                         (incident,dt,velocity_origin,velocity_basis,coefficient_bounds))
    P=np.asarray(common["momentum"],float); E=np.asarray(common["entropy"],float)
    names=("field","inventory","momentum","thermal_pool","boundary_charge","entropy")
    tol=np.array([coordinate_tolerances[k] for k in names],float)
    if dt.ndim!=1 or not len(dt) or a.ndim!=2 or len(a)!=len(dt) or origin.shape!=(len(dt),*P.shape) or B.ndim!=2 or B.shape[0]!=origin.size or not B.shape[1] or box.shape!=(B.shape[1],2) or not all(np.isfinite(x).all() for x in (a,dt,origin,B,box,tol)) or np.any(dt<=0) or np.any(tol<=0) or np.any(box[:,0]>box[:,1]) or type(max_evaluations)!=int or max_evaluations<1:
        raise ValueError("whole history chart and separate return tolerances")
    Fmax=np.broadcast_to(np.asarray(force_limit,float),origin.shape)
    Qmax=np.broadcast_to(np.asarray(heat_limit,float),(len(dt),*E.shape))
    if not np.isfinite(Fmax).all() or not np.isfinite(Qmax).all() or np.any(Fmax<0) or np.any(Qmax<0):
        raise ValueError("explicit finite force and heat support")
    passive=None if best_passive_net_J is None else np.asarray(best_passive_net_J,float)
    if passive is not None and (passive.shape!=(2,) or not np.isfinite(passive).all() or passive[0]>passive[1]):
        raise ValueError("best passive interval")
    fields=("base","K","L","G","C","x","N","momentum","U","mass","charge","formation",
            "elements","volumes","tails","heads","area","fields","nu")
    args=tuple(common[k] for k in fields)+(float(dt[0]),common["other"])
    V=csr_matrix(arm["receiver_factor"]);Pw=csr_matrix(common["source_ports"])
    waves=[dict(P=Pw,R=V@V.T,receiver_factor=V,incident=row,eta=arm["eta"]) for row in a]
    # Only terminal entropy return is requested, not intermediate free resets.
    targets=[None]*(len(dt)-1)+[E]
    zero=dict(arm,material_force_schedule=np.zeros_like(origin),heat_schedule=np.zeros_like(Qmax))
    cache={};best=None;nearest=None;best_natural=None;failures=0
    def evaluate(c):
        nonlocal best,nearest,best_natural,failures
        c=np.asarray(c,float)
        if c.shape!=(B.shape[1],) or not np.isfinite(c).all() or np.any(c<box[:,0]) or np.any(c>box[:,1]):return None
        key=tuple(c)
        if key in cache:return cache[key]
        if len(cache)>=max_evaluations:return None
        try:
            vel=(origin.ravel()+B@c).reshape(origin.shape)
            z=reverse_history(args,waves,dt,(E,*common["eos"]),vel,targets)
            F=z["material_force_schedule"];Q=z["heat_schedule"]
            # Force and heat must both fit the supplied support. Exceeding
            # it is not a proof of physical infeasibility of another path.
            if np.any(abs(F)>Fmax) or np.any(abs(Q)>Qmax):raise ValueError("outside supplied actuator support")
            candidate=dict(arm,material_force_schedule=F,heat_schedule=Q)
            replay=paired_history(common,[zero,candidate],a,dt)
            result=replay["candidate"]
            r=np.array([result["restoration_residuals"][k] for k in names])/tol
            reverse_r=np.array([z["restoration_residuals"][k] for k in names])/tol
            if not np.isfinite(r).all() or not np.isfinite(reverse_r).all():
                raise ValueError("nonfinite restoration")
            closure=max(float(np.max(r)),float(np.max(reverse_r)))
            net=np.array(result["net_diagnostic_J"],float)
            if not np.isfinite(net).all():raise ValueError("nonfinite net")
            inc=None if passive is None else [float(net[0]-passive[1]),float(net[1]-passive[0])]
            # Ledger scale includes independently metered work, not only
            # the possibly tiny net difference.
            scale=max(abs(result["natural_J"]),abs(result["receiver_J"]),
                      abs(result["signed_material_work_J"]),abs(result["external_heat_J"]),1e-30)
            balance=max(abs(result["energy_balance_J"]),abs(result["leakage_identity_error_J"]),
                        abs(result["max_step_energy_error"]))/scale
            if not np.isfinite(balance):raise ValueError("nonfinite work residual")
            gauss=float(result["max_gauss_error"])/tol[names.index("boundary_charge")]
            entropy_balance=abs(float(result["entropy_balance"]))/tol[names.index("entropy")]
            if not np.isfinite([gauss,entropy_balance]).all():raise ValueError("nonfinite charge/entropy ledger")
            eligible=closure<=1 and balance<=1e-7 and gauss<=1 and entropy_balance<=1
            score=float(net[0]) if inc is None else min(float(net[0]),inc[0])
            item=dict(coefficients=c.tolist(),scaled_return=closure,work_relative_residual=balance,
                      scaled_gauss_error=gauss,scaled_entropy_balance=entropy_balance,
                      eligible_numerical_return=bool(eligible),net_J=net.tolist(),incremental_J=inc,
                      score=score,forward=result,reverse=z,zero_reference=replay["baseline"],
                      matched_work_contrast=replay["matched_work_contrast"])
            if nearest is None or (closure,-score)<(nearest["scaled_return"],-nearest["score"]):nearest=item
            if eligible and (best is None or score>best["score"]):best=item
            if eligible and (best_natural is None or item["matched_work_contrast"]["natural_J"]>best_natural["matched_work_contrast"]["natural_J"]):best_natural=item
        except (ValueError,RuntimeError,np.linalg.LinAlgError,FloatingPointError) as exc:
            failures+=1;item=dict(failure=str(exc))
        cache[key]=item
        return item
    center=np.clip(np.zeros(len(box)),box[:,0],box[:,1])
    for c in (center,box.mean(axis=1),*seeds):evaluate(c)
    stride=(box[:,1]-box[:,0])/4
    while len(cache)<max_evaluations and np.max(stride)>1e-10:
        before=len(cache);old=best if best is not None else nearest
        c=center.copy() if old is None else np.array(old["coefficients"])
        for j in range(len(c)):
            for sign in (-1,1):
                d=c.copy();d[j]=np.clip(d[j]+sign*stride[j],*box[j]);evaluate(d)
        now=best if best is not None else nearest
        if now is old or len(cache)==before:stride/=2
    return dict(status="NUMERICAL_RESTORED_CANDIDATE" if best is not None else "NO_EVALUATED_RESTORED_CANDIDATE",
                best=best,nearest_return=nearest,best_admission_diagnostic=best_natural,
                evaluations=len(cache),failed_evaluations=failures,
                best_passive_unresolved=passive is None,
                positive_joint_reference=bool(best is not None and passive is not None and best["score"]>0),
                search_complete=False,physical_admission=False,restoration_certified=False)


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
    common=dict(zip(("base","K","L","G","C","x","N","momentum","U","mass","charge","formation",
        "elements","volumes","tails","heads","area","fields","nu"),args[:19]))
    common.update(other=args[20],entropy=E,eos=eos,source_ports=V,
        source_frame_receipt="fixture",state_frame_receipt="fixture")
    arm=dict(receiver_factor=V,eta=1.,cost_J={k:[0.,0.] for k in
        ("pump","maintenance","heat_handling","other")})
    zz=restored_work_search(common,arm,np.zeros((2,1)),[dt,dt],np.zeros((2,*v.shape)),
        np.zeros((2*v.size,1)),[[0.,0.]],{k:1e-8 for k in h["restoration_residuals"]},
        1.,1.,max_evaluations=1)
    assert zz["evaluations"]==1 and not zz["positive_joint_reference"] and zz["best_passive_unresolved"]
    print("reverse state and whole-work search controls PASS (manufactured, not physical admission)")


if __name__=="__main__":selftest()
