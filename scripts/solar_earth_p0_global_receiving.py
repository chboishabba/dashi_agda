"""Coarse global passive reference: all retained angular ports, same incidence.
No calibrated Earth source, intervention design, or physical feasibility claim.
Run from repository root; each completed frequency is atomically checkpointed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import splu, eigs, LinearOperator

def herm(x):
    return (x+x.conj().T)/2

def norm(x):
    return float(np.linalg.norm(x))

def ports(N, ids):
    ids=np.asarray(ids,int)
    return csr_matrix((np.ones(len(ids)),(ids,np.arange(len(ids)))),shape=(N,len(ids)))

def transfer(S,D,J,P,B,f,load=True):
    """All columns simultaneously; P power-wave ports, B fixed reference load.
    RMS phasor convention, unit reference impedances. No matched-load search.
    """
    if not np.isfinite(f) or f<=0 or min(S.diagonal())<=0:
        raise ValueError("frequency/storage")
    R=B@B.T if load else csr_matrix(S.shape)
    C=diags(1/np.sqrt(S.diagonal()))
    A=(C@(D+R+P@P.T-J+2j*np.pi*f*S)@C).tocsc()
    F=2*(C@P).toarray()
    Z=splu(A).solve(F)
    X=C@Z
    W=np.eye(P.shape[1])-P.T@X
    E=herm(X.conj().T@(D@X))
    V=B.T@X
    L=herm(V.conj().T@V) if load else np.zeros_like(E)
    admitted=herm(np.eye(len(W))-W.conj().T@W)
    residual=norm(A@Z-F)/max(norm(F),1e-300)
    ledger=norm(admitted-E-L)
    if residual>1e-7 or ledger>1e-6 or min(np.linalg.eigvalsh(E))<-1e-7 or min(np.linalg.eigvalsh(admitted))<-1e-7:
        raise ValueError(f"unresolved transfer: {residual=} {ledger=}")
    return dict(X=X,scattering=W,environment=E,receiver=L,admitted=admitted,
                residual=residual,ledger=ledger)

def bounds(G):
    # Numerical eigenvalues, not interval-certified extrema.
    e=np.linalg.eigvalsh(herm(G))
    return [float(e[0]),float(e[-1])]

def encode_matrix(x):
    return {"real":x.real.tolist(),"imag":x.imag.tolist()}

def covariance_work(matrices,C):
    """Evaluate a supplied, independently supported covariance in the same
    power-wave coordinates. No inference of covariance from scalar drivers.
    The caller owns source provenance and spectral normalization.
    """
    C=np.asarray(C,complex)
    if C.shape!=matrices["receiver"].shape or not np.isfinite(C).all():
        raise ValueError("covariance coordinates")
    scale=max(norm(C),1e-300)
    if norm(C-C.conj().T)>1e-10*scale or min(np.linalg.eigvalsh(herm(C)))<-1e-10*scale:
        raise ValueError("non-PSD covariance")
    out={k:float(np.trace(matrices[k]@C).real) for k in ("receiver","environment","admitted")}
    out["incident"]=float(np.trace(C).real)
    return out

def summarize(t,n):
    # Unit-trace isotropic incident covariance, separately on each boundary.
    # Not observed source spectra or physical watts.
    groups={"lower":slice(0,n),"upper":slice(n,2*n),"joint":slice(0,2*n)}
    out={}
    for name,sl in groups.items():
        out[name]={k:{"isotropic_fraction":float(np.trace(t[k][sl,sl]).real/len(t[k][sl,sl])),
                      "numerical_range":bounds(t[k][sl,sl])}
                   for k in ("environment","receiver","admitted")}
    out["residual"]=t["residual"];out["ledger"]=t["ledger"]
    out["matrices"]={k:encode_matrix(t[k]) for k in ("receiver","environment","admitted","scattering")}
    return out

def field_atlas(X,n,lmax):
    from solar_earth_p0_vector_trace import vector_basis, RE
    # Fixed latitude/longitude grid, not location/receiver selection.
    # Field variance from unit-trace isotropic reference covariance.
    result=[]
    for k,h in enumerate((60000.,98000.,150000.)):
        V=X[k*n:(k+1)*n]
        for lat in (-60.,-30.,0.,30.,60.):
            for lon in range(0,360,60):
                p,q=np.radians([lat,lon]);x=np.array([np.cos(p)*np.cos(q),np.cos(p)*np.sin(q),np.sin(p)])
                E=vector_basis(x,lmax)@V/(RE+h)
                result.append([h,lat,lon,float(norm(E[:,:n])/np.sqrt(n)),float(norm(E[:,n:])/np.sqrt(n))])
    return result

def poles(S,D,J,P,f,k):
    # Open reference, no receiving load. Natural poles depend on boundary termination,
    # not on incident covariance. Shift-invert returns a local subset, not completeness.
    C=diags(1/np.sqrt(S.diagonal()))
    M=(C@S@C).tocsc();K=(C@(J-D-P@P.T)@C).tocsc()
    shift=2j*np.pi*f
    fac=splu((K-shift*M).tocsc())
    op=LinearOperator(M.shape,matvec=fac.solve,dtype=np.complex128)
    v0=np.random.default_rng(369).normal(size=M.shape[0])
    val,vec=eigs(K.astype(complex),M=M.astype(complex),sigma=shift,OPinv=op,k=k,v0=v0,maxiter=300)
    out=[]
    for a,v in zip(val,vec.T):
        res=norm(K@v-a*(M@v))/max(norm(K@v)+abs(a)*norm(M@v),1e-300)
        if res>1e-6 or a.real>1e-7:
            raise ValueError("unresolved pole")
        out.append(dict(f_Hz=float(a.imag/(2*np.pi)),decay_per_s=float(-a.real),
                        Q=float(abs(a.imag)/(-2*a.real)) if a.real<0 else None,residual=res))
    return sorted(out,key=lambda a:a["f_Hz"])

def difference(a,b,n):
    # Same exogenous incidence in both arms; no covariance switching.
    G=herm(b["receiver"]-a["receiver"])
    return {name:{"isotropic_delta":float(np.trace(G[s,s]).real/len(G[s,s])),
                  "numerical_delta_range":bounds(G[s,s])}
            for name,s in (("lower",slice(0,n)),("upper",slice(n,2*n)),("joint",slice(0,2*n)))}

def selftest():
    # Scalar passive analytic controls, independent of Earth.
    P=B=ports(1,[0]); S=csr_matrix([[1.]]); J=csr_matrix((1,1))
    for d in (0.,.5,2.):
        D=csr_matrix([[d]])
        for f in (.01,1.,3.):
            a=transfer(S,D,J,P,B,f)
            expected=4/((d+2)**2+(2*np.pi*f)**2)
            assert np.isclose(a["receiver"][0,0],expected)
            assert np.isclose(a["environment"][0,0],d*expected)
            assert np.isclose(a["admitted"][0,0],(1+d)*expected)
            b=transfer(S,D,J,P,B,f,False)
            assert np.all(b["receiver"]==0)
    # Noncommuting two-coordinate passive reference; verify full matrix identity.
    S=csr_matrix([[2.,.1],[.1,1.]])
    D=csr_matrix([[.3,.1],[.1,.2]])
    J=csr_matrix([[0.,-1.],[1.,0.]])
    P=ports(2,[0,1]); B=ports(2,[1])
    a=transfer(S,D,J,P,B,.5)
    assert bounds(a["receiver"])[1]<=1+1e-8
    assert difference(a,a,1)["joint"]["numerical_delta_range"]==[0.,0.]
    C=np.array([[1.,.3j],[-.3j,2.]])
    w=covariance_work(a,C)
    assert np.isclose(w["receiver"]+w["environment"],w["admitted"])
    assert w["admitted"]<=w["incident"]+1e-8
    # Exact common-rank reference: same full and projected scalar history.
    P=B=ports(1,[0]);S=csr_matrix([[1.]]);J=csr_matrix((1,1))
    models={k:(S,csr_matrix([[d]]),J,P,B) for k,d in
            zip(("median","day","night"),(.3,.6,.9))}
    model,admit,audit=common_history_projection(models,[1.],1)
    assert audit["rank"]==1 and max(x["receiver_operator_error"] for x in audit["spectral_audit"])<1e-10
    path=np.array([[0.,0.],[.1,.1],[0.,0.]])
    dt=np.array([.5,.5]);incident=np.ones((2,1))
    z=full_reference_periodic(models,path,dt,incident)
    from solar_earth_p0_material_path import periodic
    y=periodic(path,dt,incident,model,lambda q:0.,np.zeros((2,2)),1.,1.)
    assert z["resolved"] and np.isclose(z["receiver"],y["receiver"]) and np.isclose(z["natural"],y["natural"])
    cy=paired_gauge_reference_replay(models,path,dt,incident)
    assert cy["resolved"] and np.isclose(cy["receiver"],z["receiver"]) and cy["numerical_work_comparison_only"]
    print("43 scalar/matrix and full-reference history controls PASS",flush=True)

def save(p,data):
    p.parent.mkdir(parents=True,exist_ok=True)
    tmp=p.with_suffix(p.suffix+".tmp")
    tmp.write_text(json.dumps(data,indent=2,allow_nan=False)+"\n");tmp.replace(p)


def common_history_projection(models, frequencies, max_rank):
    """Common Galerkin energy chart from the EXISTING assembled reference.

    Profile alternatives differ only in D. Retain original S,J,P,B and
    one basis for every state and source history. A convex D interpolation
    is a mathematical reference family, NOT physical control reachability.
    Frequency snapshots propose a reduced basis; no dynamic error bound.
    """
    if len(models)!=3 or not frequencies or type(max_rank)!=int or max_rank<1:
        raise ValueError("three profile references and rank")
    keys=("median","day","night")
    S,D,J,P,B=models[keys[0]]
    def same(A,B):
        if A.shape!=B.shape:return False
        X=(A-B).tocoo()
        return not X.nnz or np.max(np.abs(X.data))==0
    snapshots=[]
    for key in keys:
        s,d,j,p,b=models[key]
        if not all(same(a,z) for a,z in ((S,s),(J,j),(P,p),(B,b))):
            raise ValueError("profile changes other than dissipation")
        for f in frequencies:
            x=transfer(s,d,j,p,b,f)["X"]
            snapshots.extend((x.real,x.imag))
    Z=np.column_stack(snapshots)
    gram=herm(Z.T@(S@Z))
    eig,V=np.linalg.eigh(gram)
    if eig[-1]<=0:raise ValueError("empty snapshot energy")
    ix=np.flatnonzero(eig>eig[-1]*1e-12)[-max_rank:]
    Q=Z@V[:,ix]/np.sqrt(eig[ix])
    # Re-orthogonalize the retained snapshot span in the same energy metric.
    m=herm(Q.T@(S@Q));root=np.linalg.cholesky(m)
    Q=np.linalg.solve(root,Q.T).T
    M=herm(Q.T@(S@Q));Jr=Q.T@(J@Q);Jr=(Jr-Jr.T)/2
    Kr=Q.T@P;Br=Q.T@B;R=herm(Br@Br.T)
    Dall=[herm(Q.T@(models[k][1]@Q)) for k in keys]
    from solar_earth_p0_material_path import check
    # Fail closed on unresolved numerical energy metric: never add
    # artificial damping or receiver power to pass a factorization.
    for Dk in Dall:check(M,Dk,Jr,R,Kr,allow_roundoff=True)
    def admissible(q):
        q=np.asarray(q,float)
        return q.shape==(2,) and np.isfinite(q).all() and np.min(q)>=0 and np.sum(q)<=1
    def model(q):
        if not admissible(q):raise ValueError("reference simplex")
        return M,(1-q.sum())*Dall[0]+q[0]*Dall[1]+q[1]*Dall[2],Jr,R,Kr
    model.reference_gram_roundoff=True
    # Frequency accuracy of the same reduction: compare full and
    # projected receiver/admission operators, not just retained energy.
    audit=[]
    from solar_earth_p0_source_backreaction import solve
    for k,q in zip(keys,(np.zeros(2),np.array([1.,0.]),np.array([0.,1.]))):
        for f in frequencies:
            full=transfer(*models[k],f)
            zz=solve(*model(q),np.eye(P.shape[1]),2*np.pi*f,allow_roundoff=True)
            audit.append(dict(profile=k,f_Hz=f,
                receiver_operator_error=norm(zz["transfer"]-full["receiver"]),
                admission_operator_error=norm(np.eye(P.shape[1])-zz["scattering"].conj().T@zz["scattering"]-full["admitted"])))
    return model,admissible,dict(rank=len(ix),full_states=S.shape[0],
        energy_orthogonality_error=norm(M-np.eye(len(ix))),spectral_audit=audit,
        dynamic_error_certified=False,physical_admission=False)



def full_reference_periodic(models,path,dt,incident,max_iterations=80):
    """Replay on original sparse causal geometry, not projected coordinates.
    Fixed S,J,ports and convex D family paid by common_history_projection.
    Normalized reference work only, zero-cost material chart. Numerical
    periodic fixed point with residual check, not physical restoration.
    """
    from scipy.sparse.linalg import gmres
    path,dt,a=map(lambda x:np.asarray(x,float),(path,dt,incident))
    S,D,J,P,B=models["median"]
    if path.shape!=(len(dt)+1,2) or a.shape!=(len(dt),P.shape[1]) or not np.array_equal(path[0],path[-1]) or not all(np.isfinite(x).all() for x in (path,dt,a)) or np.any(dt<=0) or np.any(path<0) or np.any(path.sum(axis=1)>1) or type(max_iterations)!=int or max_iterations<1:
        raise ValueError("full reference support")
    C=diags(1/np.sqrt(S.diagonal()))
    M=(C@S@C).tocsc();Jr=(C@J@C).tocsc()
    K=C@P;V=C@B;R=V@V.T;portloss=K@K.T
    Ds=[(C@models[k][1]@C).tocsc() for k in ("median","day","night")]
    factors=[];cached={}
    for i,h in enumerate(dt):
        q=(path[i]+path[i+1])/2;key=(float(h),*map(float,q))
        if key not in cached:
            H=(1-q.sum())*Ds[0]+q[0]*Ds[1]+q[1]*Ds[2]
            A=Jr-H-R-portloss
            cached[key]=(splu((M-h*A/2).tocsc()),(M+h*A/2).tocsr(),H)
        factors.append(cached[key])
    def advance(y,forced,ledger=False):
        y=y.copy();start=y.copy()
        work=dict(incident=0.,outgoing=0.,natural=0.,environment=0.,receiver=0.)
        for i,(fac,right,H) in enumerate(factors):
            h=dt[i];rhs=right@y
            if forced:rhs=rhs+2*h*(K@a[i])
            z=fac.solve(rhs)
            if ledger:
                x=(y+z)/2;b=a[i]-K.T@x
                incoming=float(h*(a[i]@a[i]));outgoing=float(h*(b@b))
                work["incident"]+=incoming;work["outgoing"]+=outgoing
                work["natural"]+=incoming-outgoing
                work["environment"]+=float(h*x@(H@x))
                r=V.T@x;work["receiver"]+=float(h*(r@r))
            y=z
        if ledger:
            work["storage"]=float((y@(M@y)-start@(M@start))/2)
            work["residual"]=work["natural"]-work["environment"]-work["receiver"]-work["storage"]
            work["field_return_energy_norm"]=float(np.sqrt(max(0.,(y-start)@(M@(y-start)))))
            work["initial_energy_norm"]=float(np.sqrt(max(0.,start@(M@start))))
            return work
        return y
    N=M.shape[0];offset=advance(np.zeros(N),True)
    op=LinearOperator((N,N),matvec=lambda x:x-advance(x,False),dtype=float)
    p,info=gmres(op,offset,rtol=1e-10,atol=1e-12,restart=min(30,N),
                 maxiter=max_iterations,callback=lambda r:None,callback_type="legacy")
    work=advance(p,True,True)
    work["gmres_info"]=int(info)
    work["resolved"]=bool(info==0 and all(np.isfinite(x).all() for x in (p,offset)) and
        abs(work["residual"])<=1e-7*max(1.,work["incident"]) and
        abs(work["storage"])<=1e-7*max(1.,work["incident"]) and
        work["field_return_energy_norm"]<=1e-7*max(1.,work["initial_energy_norm"]))
    if not all(np.isfinite(x) for x in work.values()):raise ValueError("nonfinite full replay ledger")
    work["physical_admission"]=False
    return work



def cyclic_reference_replay(models,path,dt,incident,loss_threshold=0.,max_unknowns=100000):
    """Bounded full sparse cyclic solve with numerical common-null gauge.

    Remove only redundant coordinates of a candidate stationary subspace.
    The zero-loss test is exact on the supplied numerical diagonal; the
    SVD rank and gauge are NOT exact certificates. Positive threshold is
    a separately labeled weak-loss sensitivity, never exact gauge.
    Check ALL original cyclic equations after pinning, not just retained
    rows. No damping or physical intervention model introduced.
    """
    from scipy.sparse import bmat
    from scipy.linalg import qr
    path,dt,a=map(lambda x:np.asarray(x,float),(path,dt,incident))
    S,D,J,P,B=models["median"];N=S.shape[0];n=len(dt)
    if n<2 or n*N>max_unknowns or path.shape!=(n+1,2) or a.shape!=(n,P.shape[1]) or not np.array_equal(path[0],path[-1]) or not all(np.isfinite(x).all() for x in (path,dt,a)) or np.any(dt<=0) or np.any(path<0) or np.any(path.sum(axis=1)>1) or not np.isfinite(loss_threshold) or loss_threshold<0:
        raise ValueError("bounded cyclic reference support")
    C=diags(1/np.sqrt(S.diagonal()))
    M=(C@S@C).tocsc();Jr=(C@J@C).tocsc()
    K=C@P;V=C@B;R=V@V.T;portloss=K@K.T
    Ds=[(C@models[k][1]@C).tocsc() for k in ("median","day","night")]
    loss=sum((H.diagonal() for H in Ds))+R.diagonal()+portloss.diagonal()
    if np.any(loss<0):raise ValueError("negative common loss diagonal")
    ix=np.flatnonzero(loss==0 if loss_threshold==0 else loss<loss_threshold)
    W=np.empty((len(ix),0));gap=None;null_residual=0.;pins=np.array([],int)
    if len(ix):
        _,sv,vt=np.linalg.svd(Jr[:,ix].toarray(),full_matrices=False)
        selected=sv<=1e-10*sv[0] if sv[0]>0 else np.ones(len(sv),bool)
        W=vt[selected].T
        if W.shape[1]:
            null_residual=float(np.max(np.abs(Jr[:,ix]@W)))
            gap=float(np.min(sv[~selected])) if np.any(~selected) else None
            _,_,piv=qr(W.T,pivoting=True,mode="economic");pins=ix[piv[:W.shape[1]]]
            # Check common source, load and dissipative compatibility,
            # even if a rounded zero diagonal was misleading.
            other=max(norm(X[:,ix]@W) for X in [*Ds,R,portloss])
            if other>max(1e-12,loss_threshold*max(1,len(ix))):
                raise ValueError("unpaid common stationary gauge")
    blocks=[[None]*n for _ in range(n)];Hs=[]
    for i,h in enumerate(dt):
        q=(path[i]+path[i+1])/2
        H=(1-q.sum())*Ds[0]+q[0]*Ds[1]+q[1]*Ds[2];A=Jr-H-R-portloss
        blocks[i][i]=-(M+h*A/2);blocks[i][(i+1)%n]=(M-h*A/2);Hs.append(H)
    L=bmat(blocks,format="csc");rhs=np.concatenate([2*h*(K@a[i]) for i,h in enumerate(dt)])
    keep=np.setdiff1d(np.arange(n*N),pins)
    y=np.zeros(n*N);y[keep]=splu(L[keep,:][:,keep].tocsc()).solve(rhs[keep])
    Y=y.reshape(n,N)
    if W.shape[1]:
        # Canonical M-orthogonal representative of numerical gauge.
        gauge=np.linalg.solve(W.T@(M[ix,:][:,ix]@W),W.T@(M[ix,:]@Y[0]))
        Y[:,ix]-=(W@gauge)[None,:]
    rr=L@y-rhs;relative=norm(rr)/max(norm(rhs),1e-300)
    work=dict(incident=0.,outgoing=0.,natural=0.,environment=0.,receiver=0.)
    for i,h in enumerate(dt):
        x=(Y[i]+Y[(i+1)%n])/2;b=a[i]-K.T@x
        incoming=float(h*(a[i]@a[i]));outgoing=float(h*(b@b))
        work["incident"]+=incoming;work["outgoing"]+=outgoing
        work["natural"]+=incoming-outgoing;work["environment"]+=float(h*x@(Hs[i]@x))
        v=V.T@x;work["receiver"]+=float(h*(v@v))
    work.update(storage=0.,residual=work["natural"]-work["environment"]-work["receiver"],
        original_cyclic_relative_residual=relative,max_stored_energy=max(float(x@(M@x)/2) for x in Y),
        numerical_stationary_count=W.shape[1],null_exchange_residual=null_residual,
        loss_threshold=loss_threshold,next_singular_value=gap,
        field_return_energy_norm=0.,physical_admission=False,restoration_certified=False)
    if not all(np.isfinite(x) for k,x in work.items() if x is not None):
        raise ValueError("nonfinite cyclic ledger")
    work["work_residual_resolved"]=bool(relative<=1e-7 and abs(work["residual"])<=1e-7*max(1.,work["incident"]))
    return work


def paired_gauge_reference_replay(models,path,dt,incident):
    """Work robustness, not certified field-state return or uniqueness."""
    a=cyclic_reference_replay(models,path,dt,incident,0.)
    b=cyclic_reference_replay(models,path,dt,incident,1e-250)
    diff=max(abs(a[k]-b[k]) for k in ("natural","receiver","environment"))
    ok=a["work_residual_resolved"] and b["work_residual_resolved"] and diff<=1e-7*max(1.,a["incident"])
    return dict(**a,resolved=bool(ok),numerical_work_comparison_only=True,
                weak_loss_sensitivity=b,gauge_work_difference=diff,
                stored_field_conditioning_unresolved=True)


def reference_history_search(models,case,checkpoint=None,resume=None):
    """Actual global REFERENCE matrix history search, no physical actuator.

    One unit incident WORK per scenario, fixed artificial source columns,
    no inference of planetary input power or controller expenditure.
    Solve zero-cost relaxation first, report break-even reference
    drag scale for returned path. No physical trajectory inferred.
    """
    from solar_earth_p0_path_frontier import joint_periodic_search
    f=float(case["reference_frequency_Hz"]);steps=case["steps"]
    channels=case["reference_source_columns"]
    if case.get("scope")!="NORMALIZED_GLOBAL_REFERENCE_ONLY_NOT_PHYSICAL_CONTROL" or not np.isfinite(f) or f<=0 or type(steps)!=int or steps<8 or not channels or len(set(channels))!=len(channels):
        raise ValueError("reference history support")
    model,admit,audit=common_history_projection(models,case["snapshot_frequencies_Hz"],case["rank"]) if resume is None else (None,None,resume["projection"])
    n=models["median"][3].shape[1];T=1/f;dt=np.full(steps,T/steps)
    # Dimensionless closed reference simplex basis, not an intervention
    # schedule in calibrated atmosphere coordinates.
    u=np.sin(np.pi*np.arange(steps+1)/steps)**2;u[0]=u[-1]=0
    origin=np.zeros((steps+1,2));basis=np.zeros((steps+1,2,2))
    basis[:,0,0]=u;basis[:,1,1]=u
    scenarios=[]
    for channel in case["reference_source_columns"]:
        if type(channel)!=int or not 0<=channel<n:raise ValueError("reference channel")
        a=np.zeros((steps,n));a[:,channel]=np.cos(2*np.pi*(np.arange(steps)+.5)/steps)
        a/=np.sqrt(dt@np.sum(a*a,axis=1))
        scenarios.append(dict(incident=a,model=model,potential=lambda q:0.,
            drag=np.zeros((2,2)),efficiency=1.,recovery=1.,other_cost=lambda path:0.))
    if resume is None:
        gate=case.get("max_snapshot_operator_error")
        if gate is not None and (not np.isfinite(gate) or gate<=0):raise ValueError("snapshot audit tolerance")
        if gate is not None and max(max(x["receiver_operator_error"],x["admission_operator_error"]) for x in audit["spectral_audit"])>gate:
            return dict(scope="ACTUAL_ASSEMBLED_REFERENCE_HISTORY_NOT_PHYSICAL_TRAJECTORY",case=case,projection=audit,
                search=dict(status="UNRESOLVED_PROJECTION_ACCURACY"),full_replay=dict(status="NOT_RUN",rows=[]),physical_admission=False)
        z=joint_periodic_search(origin,basis.reshape(-1,2),[[0.,1.],[0.,1.]],
            [[0.,0.],[1.,0.],[0.,1.]],dt,scenarios,admit,
            seeds=([1.,0.],[0.,1.],[.5,.5]),max_evaluations=case["max_evaluations"])
        if z.get("best") is not None:
            p=np.asarray(z["best"]["path"])
            drag_action=float(np.sum(np.sum(np.diff(p,axis=0)**2,axis=1)/dt))
            margin=min(a["incremental"] for a in z["best"]["arms"])
            z["best"]["reference_drag_action"]=drag_action
            z["best"]["break_even_identity_drag_scale"]=margin/drag_action if drag_action>0 and margin>0 else None
            z["best"]["positive_zero_cost_margin"]=margin>0
        result=dict(scope="ACTUAL_ASSEMBLED_REFERENCE_HISTORY_NOT_PHYSICAL_TRAJECTORY",
                    projection=audit,search=z,case=case,unit_incident_work_per_scenario=1,
                    actual_source_covariance=None,actual_control_metric=None,
                    actual_restored_physical_trajectory=None,physical_admission=False,
                    full_replay=dict(status="PENDING" if z.get("best") is not None else "NO_REDUCED_CANDIDATE",rows=[]))
    else:
        if resume.get("case")!=case:raise ValueError("trajectory case differs")
        result=resume;z=result["search"]
    if checkpoint is not None:checkpoint(result)
    if z.get("best") is not None:
        p=np.asarray(z["best"]["path"])
        for i,sc in enumerate(scenarios):
            if any(row["scenario"]==i for row in result["full_replay"]["rows"]):continue
            print(json.dumps({"stage":"full_reference_replay","scenario":i,"total":len(scenarios)}),flush=True)
            try:
                def run(path):
                    if case.get("full_solver")=="paired_cyclic":
                        return paired_gauge_reference_replay(models,path,dt,sc["incident"])
                    return full_reference_periodic(models,path,dt,sc["incident"],case.get("max_full_iterations",80))
                arms=[run(np.tile(q,(steps+1,1))) for q in ([0.,0.],[1.,0.],[0.,1.])]
                candidate=run(p)
                ok=all(x["resolved"] for x in [*arms,candidate])
                base=max(x["receiver"] for x in arms) if ok else None
                row=dict(scenario=i,static=arms,candidate=candidate,resolved=ok,
                         incremental_zero_cost=None if not ok else candidate["receiver"]-base)
            except (ValueError,RuntimeError,np.linalg.LinAlgError) as e:
                row=dict(scenario=i,resolved=False,reason=str(e))
            result["full_replay"]["rows"].append(row)
            if checkpoint is not None:checkpoint(result)
        rows=result["full_replay"]["rows"]
        complete=all(row["resolved"] for row in rows)
        margin=min(row["incremental_zero_cost"] for row in rows) if complete else None
        action=z["best"]["reference_drag_action"]
        result["full_replay"].update(status=("NUMERICAL_WORK_COMPARISON_ONLY" if case.get("full_solver")=="paired_cyclic" else "NUMERICAL_REPLAY") if complete else "UNRESOLVED",
            robust_zero_cost_incremental_J=margin,
            break_even_identity_drag_scale=margin/action if margin is not None and margin>0 and action>0 else None,
            physical_admission=False,restoration_certified=False)
    return result


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--selftest",action="store_true")
    p.add_argument("--input",type=Path);p.add_argument("--profile",type=Path);p.add_argument("--out",type=Path)
    p.add_argument("--lmax",type=int,default=2);p.add_argument("--step",type=float,default=2000.)
    p.add_argument("--segments",type=int,default=24);p.add_argument("--nlat",type=int,default=3)
    p.add_argument("--nlon",type=int,default=12)
    p.add_argument("--frequencies",nargs="+",type=float,default=[.01,.1,1.,5.,7.83,10.,14.3,20.,26.,32.])
    p.add_argument("--pole-count",type=int,default=0)
    p.add_argument("--trajectory-case",type=Path,help="optional normalized reference history search")
    a=p.parse_args()
    if a.selftest: selftest();return
    if not all((a.input,a.profile,a.out)) or min(a.lmax,a.segments,a.nlat,a.nlon)<1 or a.step<=0 or a.step>38000 or a.pole_count<0:
        p.error("input/profile/out and positive resolution required")
    from solar_earth_p0_causal_vector import assemble,flight_profile,SPEED_CEILING_M_S
    from solar_earth_p0_integrated_trace import samples
    hashes={str(x):hashlib.sha256(x.read_bytes()).hexdigest() for x in (a.input,a.profile)}
    owners=[Path(__file__),Path(__file__).with_name("solar_earth_p0_causal_vector.py"),
            Path(__file__).with_name("solar_earth_p0_integrated_trace.py"),
            Path(__file__).with_name("solar_earth_p0_vector_trace.py")]
    owners.extend(Path(__file__).with_name(name) for name in ("solar_earth_p0_igrf_mapping.py","solar_earth_p0_mapped_transport.py","elf_layer_ports.py"))
    hashes.update({str(x.name):hashlib.sha256(x.read_bytes()).hexdigest() for x in owners})
    config=dict(hashes=hashes,lmax=a.lmax,step=a.step,segments=a.segments,nlat=a.nlat,nlon=a.nlon,
                frequencies=a.frequencies,pole_count=a.pole_count)
    data=dict(scope="CONDITIONAL_REFERENCE_NOT_PHYSICAL_ADMISSION",config=config,rows=[],
              physical_admission=False,physical_net="UNKNOWN",observed_source_covariance=None,
              costs_and_restoration=None,field_columns=["height_m","latitude_deg","longitude_deg","lower_E_rms_per_sqrt_reference_W","upper_E_rms_per_sqrt_reference_W"],
              limitations=["restricted IGRF return band","PEC ground","near-vacuum 98–150 km",
              "reference c line speed and impedance","unit artificial source and receiver ports",
              "no observed external wave covariance or reachability","no full restored cycle"])
    resume=None
    if a.trajectory_case is not None:
        hashes[str(a.trajectory_case)]=hashlib.sha256(a.trajectory_case.read_bytes()).hexdigest()
        for name in ("solar_earth_p0_path_frontier.py","solar_earth_p0_material_path.py","solar_earth_p0_source_backreaction.py","solar_earth_p0_boundary_weld.py"):
            hashes[name]=hashlib.sha256(Path(__file__).with_name(name).read_bytes()).hexdigest()
    if a.out.exists():
        old=json.loads(a.out.read_text())
        if old.get("config")!=config: raise ValueError("checkpoint configuration differs")
        if a.trajectory_case is None:data=old
        else:resume=old
    inp=json.loads(a.input.read_text());table=np.loadtxt(a.profile,delimiter=",",skiprows=1)
    rows=samples(inp["coeffs"] if isinstance(inp,dict) else inp,a.nlat,a.nlon,a.segments)
    _,times=flight_profile(rows,SPEED_CEILING_M_S)
    data["flight_time_range_s"]=[float(times.sum(1).min()),float(times.sum(1).max())]
    # Whole-profile published alternatives, NOT localized intervention or
    # observed day/night assignment. No optimization or fabricated source.
    models={}
    for name,col in (("median",1),("day",2),("night",3)):
        t=table.copy();t[:,1]=table[:,col]
        (S,D,J),n=assemble(rows,t,a.lmax,a.step)
        N=S.shape[0];P=ports(N,np.r_[0:n,2*n:3*n]);B=ports(N,np.arange(n,2*n))
        models[name]=(S,D,J,P,B)
    data.update(states=N,angular_channels_per_boundary=n,return_labels=len(rows))
    if a.trajectory_case is not None:
        case=json.loads(a.trajectory_case.read_text())
        def checkpoint(result):
            result["input_hashes"]=hashes;result["config"]=config
            save(a.out,result)
        result=reference_history_search(models,case,checkpoint,resume)
        result["input_hashes"]=hashes;result["config"]=config
        save(a.out,result)
        print(json.dumps({"scope":result["scope"],"status":result["search"]["status"]}),flush=True)
        return
    for f in a.frequencies:
        if any(row["f_Hz"]==f for row in data["rows"]):continue
        row=dict(f_Hz=f,profiles={},comparisons={}); sol={}
        for name,(S,D,J,P,B) in models.items():
            try:
                z=transfer(S,D,J,P,B,f);sol[name]=z
                unloaded=transfer(S,D,J,P,B,f,False)
                row["profiles"][name]=dict(status="NUMERICAL_REFERENCE",loaded=summarize(z,n),
                    unloaded=summarize(unloaded,n),field_atlas=field_atlas(z["X"],n,a.lmax))
            except (ValueError,RuntimeError) as e:
                row["profiles"][name]=dict(status="UNRESOLVED",reason=str(e))
        if "median" in sol:
            for name in ("day","night"):
                if name in sol:row["comparisons"][name]=difference(sol["median"],sol[name],n)
        if a.pole_count:
            try:row["median_open_poles"]=poles(*models["median"][:4],f,a.pole_count)
            except (ValueError,RuntimeError) as e:row["pole_status"]="UNRESOLVED: "+str(e)
        data["rows"].append(row);save(a.out,data)
        print(json.dumps({"f_Hz":f,"profiles":{k:v["status"] for k,v in row["profiles"].items()}}),flush=True)

if __name__=="__main__": main()
