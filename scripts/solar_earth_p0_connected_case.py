"""Coarse whole-system case: one fixed geometry, paired arms and source.
Frequency reference and time-domain restoration are distinct products.
No physical admission from a supplied receipt or numerical sign.
"""
import numpy as np
from solar_earth_p0_tensor_interface import tensor_slab,assemble_faces
from solar_earth_p0_whole_closure import H,norm,return_envelope,decision,moment_bounds,interval
from solar_earth_p0_receiver_geometry import ports,causal_admittance
from solar_earth_p0_material_path import check,replay


def receiver_metric(spec,omega,n):
    # Geometry-derived path/loop columns; supplied trace maps shell effort
    # to the same oriented edge efforts. This trace needs a mesh proof.
    B,_=ports(spec["G"],spec["C"],spec["regions"],spec["specs"])
    P=np.asarray(spec["edge_trace"],float)
    if P.shape!=(len(B),n) or not np.isfinite(P).all():
        raise ValueError("shell to edge trace")
    L=causal_admittance(spec["load_G"],spec["load_T"],spec["load_K"],omega)
    T=B.T@P
    if L.shape!=(len(T),len(T)):raise ValueError("receiver port count")
    return T.T@H((L+L.conj().T)/2,True)@T, T.T@L@T


def build(geometry,arm,f):
    # Shared patch/branch geometry; only constitutive inputs and fixed load
    # may change. No fabricated exterior continuation or fitted port power.
    n=4*geometry["lmax"]*(geometry["lmax"]+2)
    w=2*np.pi*f
    if arm.get("receiver") is None:
        R=np.zeros((n,n));Yreceiver=R
    else:
        R,Yreceiver=receiver_metric(arm["receiver"],w,n)
    # open_shell incorporates R only; retain the reactive load on the
    # actual admittance rather than discarding it.
    from solar_earth_p0_vector_trace import radial,radial_ground
    from solar_earth_p0_tensor_interface import spherical_trace
    from solar_earth_p0_whole_closure import admittance_component
    from scipy.linalg import block_diag
    table=np.asarray(arm["table"],float)
    ground_keys=("ground_cochain_model","ground_admittance_by_frequency","ground_admittance")
    if sum(k in arm for k in ground_keys)>1:raise ValueError("ambiguous ground model")
    if "ground_cochain_model" in arm:
        from solar_earth_p0_ground_causal import response
        gresp=response(arm["ground_cochain_model"],n//2,w)
        ground=radial_ground(table,geometry["lmax"],f,geometry["step_m"],gresp["admittance"])
        A=ground["admittance"];ground_kind="SAME_CAUSAL_GROUND_PENCIL"
    elif "ground_admittance_by_frequency" in arm:
        records=[v for v in arm["ground_admittance_by_frequency"] if v["frequency_Hz"]==f]
        if len(records)!=1:raise ValueError("unpaid ground frequency support")
        z=records[0]
        if not z.get("model_receipt"):raise ValueError("ground model provenance")
        Yground=np.asarray(z["real"],float)+1j*np.asarray(z["imag"],float)
        ground=radial_ground(table,geometry["lmax"],f,geometry["step_m"],Yground)
        A=ground["admittance"];ground_kind="SUPPLIED_FREQUENCY_ADMITTANCE"
    elif "ground_admittance" in arm:
        ground=radial_ground(table,geometry["lmax"],f,geometry["step_m"],arm["ground_admittance"])
        A=ground["admittance"];ground_kind="FIXED_ADMITTANCE_REFERENCE"
    else:
        ground=None
        A=radial(table,geometry["lmax"],f,geometry["step_m"],upper_gap=False)
    C,ps=spherical_trace(geometry["patches"],geometry["lmax"],2,[60000.,98000.])
    shell=dict(**admittance_component(A+Yreceiver,C,block_diag(*[p["Yref"] for p in ps]),R),ports=ps)
    components=[shell]
    if len(geometry["branches"])!=len(arm["branch_material"]):raise ValueError("branch material coverage")
    for g,m in zip(geometry["branches"],arm["branch_material"]):
        if g["branch_id"]!=m["branch_id"]:raise ValueError("branch identity")
        if len(g["ports"])!=2:raise ValueError("two physical faces per slab")
        Q=np.asarray(g["frame"],float)
        for p,sgn in zip(g["ports"],(-1,1)):
            if not np.allclose(p["normal"],sgn*Q[:,2]) or not np.allclose(p["axes"],Q[:,:2]):
                raise ValueError("slab frame mismatch")
            if not np.allclose(p["Yref"],g["Yref"]):raise ValueError("slab reference mismatch")
        if not np.isclose(g["ports"][0]["area_m2"],g["ports"][1]["area_m2"],rtol=1e-10,atol=0):
            raise ValueError("variable-area slab not paid")
        z=tensor_slab(m["B_T"],m["species"],Q,w,g["length_m"],g["Yref"])
        components.append(dict(z,ports=g["ports"]))
    out=assemble_faces(components,geometry["links"])
    out["ground_boundary"]=ground_kind if ground is not None else "PEC_REFERENCE"
    return out


def spectral_case(case):
    """Disjoint frequency-time bins in one common power frame.
    Conditional frozen-state screening only: no summing with transient work.
    """
    g=case["geometry"];base=case["baseline"];cand=case["candidate"]
    bins=[];used=[];reverse=[]
    for b in case["bins"]:
        t0,t1=map(float,b["utc_seconds"]);f0,f1=map(float,b["frequency_band_Hz"]);f=float(b["frequency_Hz"])
        if not np.isfinite([t0,t1,f0,f1,f]).all() or not t0<t1 or not (0<=f0<=f<f1 and f>0):
            raise ValueError("bin support")
        # Conservative: overlapping time/frequency support rejected even
        # if source IDs differ, unless a future orthogonal partition pays it.
        if any(max(t0,a)<min(t1,z) and max(f0,c)<min(f1,d) for a,z,c,d in used):
            raise ValueError("overlapping source measure")
        used.append((t0,t1,f0,f1))
        if not b.get("source_frame_receipt"):raise ValueError("unpaid source frame")
        a,z=build(g,base,f),build(g,cand,f)
        keys=lambda m:[(p["face_id"],p["support_id"]) for p in m["ports"]]
        if keys(a)!=keys(z) or len(set(keys(a)))!=len(keys(a)):raise ValueError("exterior identity")
        src=[tuple(x) for x in b["source_faces"]]
        if len(set(src))!=len(src) or not src or not set(src)<=set(keys(a)):
            raise ValueError("source faces")
        s=[2*keys(a).index(k)+i for k in src for i in (0,1)]
        u=[i for i in range(len(a["S"])) if i not in s]
        l0,l1=[return_envelope(m,s,u,b["return_radius"]) for m in (a,z)]
        bins.append(dict(support_id=b["support_id"],common_frame_receipt=b["source_frame_receipt"],
                         baseline=l0,candidate=l1,eta0=base["eta"],eta1=cand["eta"],
                         energy_J=b["energy_J"],moments=b.get("moments",[]),multipliers=b.get("multipliers")))
        cap=float(np.linalg.eigvalsh(cand["eta"]*l1["upper"]-base["eta"]*l0["lower"]).max())
        reverse.append(dict(support_id=b["support_id"],increment_gain_cap=cap,
                            absolute_gain_cap=float(np.linalg.eigvalsh(cand["eta"]*l1["upper"]).max()),
                            baseline_return=l0["status"],candidate_return=l1["status"],
                            baseline_ground=a["ground_boundary"],candidate_ground=z["ground_boundary"]))
    out=decision(bins,base["cost_J"],cand["cost_J"])
    out.update(reverse=reverse,reference_only=True,restoration_certified=False,
               bin_frequency_error_included=False,source_measure_certified=False)
    return out


def history_lift(path,dt,model,potential,drag,eta,recovery,channels):
    """Lift existing prescribed material-path midpoint law to one common
    finite incident history y_j=sqrt(dt_j)*a_j, zero initial field.
    Returns quadratic useful work, step controller forms and terminal map.
    Time dependence couples bins: no independent frequency approximation.
    """
    q=np.asarray(path,float);dt=np.asarray(dt,float);drag=np.asarray(drag,float)
    if q.ndim!=2 or dt.ndim!=1 or len(q)!=len(dt)+1 or not len(dt) or np.any(dt<=0) or not np.isfinite(dt).all() or not np.isfinite(q).all():
        raise ValueError("history support")
    if not np.array_equal(q[0],q[-1]):raise ValueError("material coordinates not returned")
    if drag.shape!=(q.shape[1],)*2 or not np.isfinite(drag).all() or not np.allclose(drag,drag.T) or np.linalg.eigvalsh(drag).min()<0:
        raise ValueError("drag")
    if not 0<=eta<=1 or not 0<=recovery<=1 or channels<1:raise ValueError("history efficiency")
    M,*_=check(*model(q[0]));n=len(M);d=len(dt)*channels
    P=np.zeros((n,d));L=np.zeros((d,d));controls=[]
    for j,h in enumerate(dt):
        M0,*_=check(*model(q[j]));M1,*_=check(*model(q[j+1]))
        _,D,J,R,K=check(*model((q[j]+q[j+1])/2))
        if M0.shape!=(n,n) or M1.shape!=(n,n) or K.shape!=(n,channels):raise ValueError("history frame")
        N0,N1=np.linalg.inv(M0),np.linalg.inv(M1);N=(N0+N1)/2
        A=J-D-R-K@K.T
        E=np.zeros((channels,d));E[:,j*channels:(j+1)*channels]=np.eye(channels)/np.sqrt(h)
        P1=np.linalg.solve(np.eye(n)-h*A@N/2,(np.eye(n)+h*A@N/2)@P+2*h*K@E)
        X=N@(P+P1)/2;L+=eta*h*X.T@R@X
        Q=(P.T@(N1-N0)@P+P1.T@(N1-N0)@P1)/4
        dq=q[j+1]-q[j];c=float(potential(q[j+1])-potential(q[j])+dq@drag@dq/h)
        if not np.isfinite(c):raise ValueError("controller constant")
        controls.append((H(Q),c));P=P1
    return dict(useful=H(L,True),controls=controls,terminal=P,recovery=recovery)


def history_case(dt,arms,energy,moments=(),multipliers=None,channels=1,source_support=None):
    """Common zero-initial-state event, supplied source history moments.
    Full controller charge nonlinear in work: bound each step without
    treating a changing material as a passive frozen transfer.
    source_support: optional orthonormal basis of independently supported
    incident history subspace, NOT chosen separately for each arm.
    """
    if len(arms)!=2:raise ValueError("paired history")
    if not arms[0].get("state_frame_receipt") or arms[0]["state_frame_receipt"]!=arms[1].get("state_frame_receipt"):
        raise ValueError("unpaid common state frame")
    if not arms[0].get("source_frame_receipt") or arms[0]["source_frame_receipt"]!=arms[1].get("source_frame_receipt"):
        raise ValueError("unpaid common history frame")
    if not np.array_equal(np.asarray(arms[0]["path_model"]["path"])[0],np.asarray(arms[1]["path_model"]["path"])[0]):
        raise ValueError("different initial material coordinates")
    lifts=[history_lift(dt=dt,channels=channels,**a["path_model"]) for a in arms]
    d=len(dt)*channels
    U=np.eye(d) if source_support is None else np.asarray(source_support,float)
    if U.ndim!=2 or U.shape[0]!=d or not U.shape[1] or not np.isfinite(U).all() or not np.allclose(U.T@U,np.eye(U.shape[1])):
        raise ValueError("source subspace")
    def pull(F):return H(U.T@F@U)
    def bounds(F):return moment_bounds(pull(F),energy,moments,multipliers)
    def charge(x,r):return max(x,0)-r*max(-x,0)
    costs=[];restore=[]
    for a,l in zip(arms,lifts):
        lo,hi=interval(a["other_cost_J"])
        if lo<0:raise ValueError("external cost")
        # For deterministic histories this is exact per quadratic value.
        # For random histories lower bound uses Jensen; upper uses the
        # pointwise quadratic cap with energy bound, NOT Jensen backwards.
        for Q,c in l["controls"]:
            qlo,_=bounds(Q)
            # pointwise energy cap is not implied by mean covariance.
            # convex charge = r*x+(1-r)*max(x,0); max <= positive
            # spectral part quadratic + positive constant.
            W=pull(Q);e,V=np.linalg.eigh(W)
            Qpos=(V*np.maximum(e,0))@V.conj().T
            _,up=moment_bounds(Qpos,energy,moments,multipliers)
            _,qhi=bounds(Q)
            r=l["recovery"]
            lo+=charge(qlo+c,r)
            hi+=r*(qhi+c)+(1-r)*(up+max(c,0))
        costs.append((lo,hi))
        restore.append(norm(l["terminal"]@U))
    a,z=lifts;c0,c1=costs
    # Reverse necessary compatibility: a single history must return both
    # arms. Compute a numerical candidate joint kernel, never substitute it
    # for independently observed source support or certify rank by tolerance.
    joint=np.vstack([a["terminal"]@U,z["terminal"]@U])
    _,sing,Vh=np.linalg.svd(joint,full_matrices=True)
    rank=int(np.sum(sing>max(joint.shape)*np.finfo(float).eps*(sing[0] if len(sing) else 0)))
    kernel=Vh[rank:].T
    restore_candidate=dict(rank_estimate=rank,nullity_estimate=kernel.shape[1],
                           residual=norm(joint@kernel),basis_in_source_support=kernel.tolist(),
                           rank_certified=False)
    p,q=bounds(z["useful"]);i,j=bounds(z["useful"]-a["useful"])
    ab=(p-c1[1],q-c1[0]);inc=(i-c1[1]+c0[0],j-c1[0]+c0[1])
    # Numeric residual is not restoration certification. No external
    # material/neutral storage omitted from the physical claim.
    status="CONDITIONAL_EXCLUDED" if min(ab[1],inc[1])<=0 else "UNRESOLVED"
    return dict(absolute_J=ab,incremental_J=inc,controller_and_other_cost_J=costs,
                terminal_map_norm=restore,joint_return_candidate=restore_candidate,status=status,physical_net="UNKNOWN",
                physical_admission=False,restoration_certified=False)


def selftest():
    # Independent original step replay vs full-history quadratic lift.
    q=np.array([[0.],[.2],[0.]])
    dt=np.array([.4,.6]);a=np.array([[.3],[-.1]])
    def model(q):
        return np.array([[1+q[0]**2]]),np.array([[.2]]),np.zeros((1,1)),np.array([[.4]]),np.ones((1,1))
    U=lambda q:float(q@q)/2
    drag=np.array([[.1]])
    kw=dict(path=q,model=model,potential=U,drag=drag,eta=.7,recovery=.3)
    z=history_lift(dt=dt,channels=1,**kw)
    r=replay(np.zeros(1),q,dt,a,model,U,drag,.7,.3)
    y=(np.sqrt(dt)[:,None]*a).ravel()
    assert np.allclose(z["terminal"]@y,r["p"])
    assert np.isclose(y@z["useful"]@y,r["useful"])
    c=[float((y@F@y).real)+v for F,v in z["controls"]]
    assert np.isclose(sum(max(x,0)-.3*max(-x,0) for x in c),r["charged"])
    out=history_case(dt,[dict(path_model=kw,other_cost_J=[0,0],state_frame_receipt='fixture',source_frame_receipt='fixture')]*2,[float(y@y)]*2,
                     source_support=(y/np.linalg.norm(y))[:,None])
    assert out["physical_net"]=="UNKNOWN" and not out["restoration_certified"]
    assert out["absolute_J"][0]-1e-10<=r["net_diagnostic"]<=out["absolute_J"][1]+1e-10
    print("whole-system history controls PASS (manufactured, not Earth admission)")


if __name__=="__main__":selftest()
