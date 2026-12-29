"""Whole-cut conditional calibration, aligned source and loaded-cycle comparator.
No model output or synthetic fixture is promoted to original observations.
All numerical bounds are floating diagnostics, not interval certificates.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from solar_earth_p0_material import material
from solar_earth_p0_event_calibration import radar_rows, RADAR_SHA
from solar_earth_p0_loaded_maxwell import loaded_step
from solar_earth_p0_physical_assembly import assemble_cells

def finite(x):
    a=np.asarray(x,float)
    if not np.isfinite(a).all(): raise ValueError("nonfinite input")
    return a

# W1. WGS84 geometric candidate only: require independent convention receipt.
a=6378137.
f=1/298.257223563
e2=f*(2-f)

def enu(lat,lon):
    p,l=np.radians([lat,lon])
    return np.array([[-np.sin(l),-np.sin(p)*np.cos(l),np.cos(p)*np.cos(l)],
                     [np.cos(l),-np.sin(p)*np.sin(l),np.cos(p)*np.sin(l)],
                     [0,np.cos(p),np.sin(p)]])

def ecef(lat,lon,h):
    p,l=np.radians([lat,lon]); N=a/np.sqrt(1-e2*np.sin(p)**2)
    return np.array([(N+h)*np.cos(p)*np.cos(l),(N+h)*np.cos(p)*np.sin(l),
                     (N*(1-e2)+h)*np.sin(p)])

def geodetic(x):
    X,Y,Z=finite(x); r=np.hypot(X,Y); l=np.arctan2(Y,X)
    if r<1e-6: return np.array([np.sign(Z)*90,0,abs(Z)-a*(1-f)])
    p=np.arctan2(Z,r*(1-e2))
    for _ in range(20):
        N=a/np.sqrt(1-e2*np.sin(p)**2)
        p=np.arctan2(Z+e2*N*np.sin(p),r)
    N=a/np.sqrt(1-e2*np.sin(p)**2)
    h=r/np.cos(p)-N
    return np.array([np.degrees(p),np.degrees(l),h])

def ray(site,row,convention,alt_tolerance_m):
    if convention!="monostatic_geodetic_slant_range": raise ValueError("unpaid ray convention")
    site=finite(site); az,el,r,h=finite([row[k] for k in ("azm","elm","range","gdalt")])
    if site.shape!=(3,) or abs(site[0])>90 or not -90<=el<=90 or r<=0 or not np.isfinite(alt_tolerance_m) or alt_tolerance_m<0:
        raise ValueError("ray geometry")
    az,el=np.radians([az,el])
    d=enu(*site[:2])@np.array([np.cos(el)*np.sin(az),np.cos(el)*np.cos(az),np.sin(el)])
    x=ecef(*site)+1000*r*d; geo=geodetic(x)
    residual=geo[2]-1000*h
    return dict(ecef_m=x,geodetic_deg_m=geo,direction_ecef=d,altitude_residual_m=float(residual),
                altitude_agrees=bool(abs(residual)<=alt_tolerance_m),physical_admission=False)

# W2-W4. All model fields must be independently joined to the same row.
# NED nT input is main field plus any independently supplied perturbation.
def calibrate(row,site,model):
    if row["original_row"]!=model["original_row"]: raise ValueError("row join")
    if not model.get("provenance") or not model.get("convention_receipt"): raise ValueError("missing model receipts")
    g=ray(site,row,model["convention"],model["alt_tolerance_m"])
    if not g["altitude_agrees"]: raise ValueError("altitude mismatch")
    target=finite(model["ecef_m"])
    tol=float(model["position_tolerance_m"])
    if target.shape!=(3,) or not np.isfinite(tol) or tol<0 or np.linalg.norm(target-g["ecef_m"])>tol:
        raise ValueError("model position mismatch")
    if list(model["utc_support"])!=[row["ut1_unix"],row["ut2_unix"]]: raise ValueError("model time mismatch")
    lat,lon=g["geodetic_deg_m"][:2]; R=enu(lat,lon)
    N,E,D=finite(model["B_ned_nT"])
    B=1e-9*(R@np.array([E,N,-D]))
    u=R@finite(model["wind_enu_m_s"])
    sp=finite(model["species"])
    q=1.602176634e-19
    # singly charged positive ions and electrons only in this model
    if sp.ndim!=2 or sp.shape[1]!=4 or np.any(np.abs(np.abs(sp[:,1])/q-1)>1e-10):
        raise ValueError("unpaid charge-state closure")
    ne=float(row["ne"]); dne=float(row["dne"])
    if not np.isfinite([ne,dne]).all() or ne<=0 or dne<0: raise ValueError("density")
    for mask in (sp[:,1]<0,sp[:,1]>0):
        if abs(sp[mask,0].sum()-ne)>dne: raise ValueError("density closure")
    # Source-specific effective collision definition must be supplied, not guessed.
    # Mass numbers identify the original composition bins, not a molecular split.
    amu=1.66053906660e-27
    ions=sp[:,1]>0; mass=sp[:,2]/amu
    for key,mask in (("pm",ions&(mass>=27.5)&(mass<=32.5)),
                     ("po+",ions&(mass>=15.5)&(mass<=16.5))):
        observed,error=finite([row[key],row["d"+key]])
        if error<0 or not 0<=observed<=1 or abs(sp[mask,0].sum()/ne-observed)>error:
            raise ValueError("composition closure "+key)
    co,dco=finite([row["co"],row["dco"]])
    effective=float(model["radar_effective_collision_s"])
    if dco<0 or co<=0 or not np.isfinite(effective) or effective<=0 or abs(effective-co)>dco or not model.get("collision_operator_receipt"):
        raise ValueError("collision closure")
    if not model.get("quality_receipt"): raise ValueError("quality admission unpaid")
    sigma,mu,*_=material(B,sp)
    weights=finite(model["los_species_weights"])
    if weights.shape!=(len(sp),) or np.any(weights<0) or not np.isclose(weights.sum(),1) or np.any(weights[sp[:,1]<0]!=0):
        raise ValueError("LOS species weights")
    d=g["direction_ecef"]*model["los_sign"]
    if abs(model["los_sign"])!=1: raise ValueError("LOS sign")
    err=float(row["dvo"]); v=float(row["vo"])
    if not np.isfinite([err,v]).all() or err<=0: raise ValueError("LOS uncertainty")
    A=(d@np.einsum("s,sij->ij",weights,mu))[None,:]/err
    y=np.array([(v-d@u)/err])
    return dict(geometry=g,B_T=B,wind_ecef_m_s=u,species=sp,sigma=sigma,A=A,y=y,
                heating=heating_bounds(A,y,(sigma+sigma.T)/2,model["whitened_radius"]),
                physical_admission=False)

def heating_bounds(A,y,S,radius,rtol=1e-10):
    A,y,S=map(finite,(A,y,S))
    if not 0<rtol<1: raise ValueError("rank tolerance")
    if A.ndim!=2 or not len(A) or y.shape!=(len(A),) or S.shape!=(A.shape[1],)*2 or not np.allclose(S,S.T) or not np.isfinite(radius) or radius<0:
        raise ValueError("heating geometry")
    d,V=np.linalg.eigh(S)
    if d.min()<=0: raise ValueError("reopen semidefinite heating")
    T=(V/np.sqrt(d))@V.T
    C=A@T; U,s,Vh=np.linalg.svd(C,full_matrices=True)
    rank=int(np.sum(s>rtol*s[0])) if len(s) and s[0]>0 else 0
    # dual certificate: each lambda >=0 gives lower bound even if rank uncertain.
    # inf_x ||x||² + lambda (||Cx-y||²-radius²).
    p=U[:,:len(s)].T@y
    orth=float(np.linalg.norm(y-U[:,:len(s)]@p)**2)
    def dual(lam):
        return float(lam*(orth-radius**2)+np.sum(lam*p*p/(1+lam*s*s)))
    scale=float(np.max(s*s))
    if scale<1e-200: raise ValueError("zero or unresolved observation operator")
    grid=np.r_[0.,np.logspace(-12,12,97)/scale]
    lo=max(0.,max(dual(l) for l in grid))
    x=Vh[:rank].T@(p[:rank]/s[:rank])
    residual=float(np.linalg.norm(C@x-y))
    # Bounds in exact arithmetic conditional on full column rank; numerical only.
    hi=None
    if rank==A.shape[1] and residual<=radius:
        hi=float((np.linalg.norm(x)+radius/s[rank-1])**2)
    return dict(lower_W_m3=lo,upper_W_m3=hi,rank=rank,least_residual=residual,
                center_E=T@x,unresolved_basis=T@Vh[rank:].T,
                exact_rank_certified=False,physical_admission=False)

# W5. Explicit disjoint cell/time weights; no slanted ray integration as volume.
def regional(cells):
    groups={}; lo=0.; hi=0.; volume_time=0.
    for c in cells:
        start,end,V=finite([c["start"],c["end"],c["volume_m3"]])
        if end<=start or V<=0: raise ValueError("quadrature support")
        g=groups.setdefault(c["cell_id"],[])
        if any(start<b and a<end for a,b in g): raise ValueError("overlap")
        g.append((start,end))
        w=V*(end-start); l=float(c["lower_W_m3"]); h=c["upper_W_m3"]
        if not np.isfinite(l) or l<0 or (h is not None and (not np.isfinite(h) or h<l)):
            raise ValueError("invalid heating bounds")
        lo+=w*l; hi=None if hi is None or h is None else hi+w*h
        volume_time+=w
    if not groups: raise ValueError("no support")
    return dict(lower_J=lo,upper_J=hi,volume_time_m3_s=volume_time,
                complete_region_certified=False,published_J=[1.24e13,7.3e12])

def paper_heating(cells):
    # Separate paper Eq. 2 and Eq. 4 reproduction inputs.
    # Mapped field and neutral/ion thermal model are independent of W4.
    # Thermal pair rows: n_i [m^-3], m_i [kg], nu_in [s^-1],
    # T_i [K], m_n [kg], T_n [K]. Sum specified neutral-pair terms.
    kb=1.380649e-23
    totals={"joule_J":0., "friction_J":0.}; seen={}
    for c in cells:
        if not c.get("field_mapping_receipt") or not c.get("thermal_model_receipt") or not c.get("support_receipt"):
            raise ValueError("paper reproduction provenance")
        a,b,V=finite([c["start"],c["end"],c["volume_m3"]])
        z=seen.setdefault(c["cell_id"],[])
        if b<=a or V<=0 or any(a<d and e<b for e,d in z): raise ValueError("paper support")
        z.append((a,b))
        B=finite(c["B_T"]); E=finite(c["mapped_neutral_E_V_m"])
        if B.shape!=(3,) or E.shape!=(3,) or np.linalg.norm(B)==0: raise ValueError("paper field")
        bhat=B/np.linalg.norm(B); perp=E-bhat*(bhat@E)
        _,_,ped,_,_,_=material(B,c["species"])
        pairs=finite(c["thermal_pairs"])
        if pairs.ndim!=2 or pairs.shape[1]!=6 or not len(pairs) or np.any(pairs[:,0]<0) or np.any(pairs[:,1:]<=0):
            raise ValueError("thermal pair inputs")
        n,m,nu,ti,mn,tn=pairs.T
        joule=ped*(perp@perp)
        friction=3*kb*np.sum(n*m*nu*(ti-tn)/mn)
        totals["joule_J"]+=float(V*(b-a)*joule)
        totals["friction_J"]+=float(V*(b-a)*friction)
    if not seen: raise ValueError("empty paper support")
    totals.update(published_joule_J=1.24e13,published_friction_J=7.3e12,
                  full_region_certified=False,physical_admission=False)
    return totals

# W6. Exact overlap averages of explicitly supported vector samples;
# no scalar OMNI proxy, gaps, interpolated phase or hidden independent samples.
def aligned(windows,samples,trace):
    P=finite(trace); windows=finite(windows)
    if P.ndim!=2 or windows.ndim!=2 or windows.shape[1]!=2 or not len(windows):
        raise ValueError("alignment dimensions")
    rows=sorted(samples,key=lambda x:x["start"])
    if not rows or any(not s.get("source_id") for s in rows): raise ValueError("missing source")
    intervals=finite([[s["start"],s["end"]] for s in rows])
    if np.any(intervals[:,1]<=intervals[:,0]) or np.any(intervals[1:,0]<intervals[:-1,1]):
        raise ValueError("overlapping source support")
    if np.any(windows[:,1]<=windows[:,0]) or np.any(windows[1:,0]<windows[:-1,1]):
        raise ValueError("overlapping target support")
    F=[]; ids=[]; within=[]; piecewise=[]
    for a,b in windows:
        weights=np.maximum(0,np.minimum(b,intervals[:,1])-np.maximum(a,intervals[:,0]))
        if not np.isclose(weights.sum(),b-a,rtol=0,atol=1e-8): raise ValueError("source gap")
        ix=np.flatnonzero(weights)
        vectors=finite([rows[i]["vector"] for i in ix])
        projected=vectors@P.T
        mean=weights[ix]@projected/(b-a)
        F.append(mean)
        # Exact-in-algebra variance split of the declared piecewise-constant
        # reference samples. No sub-sample energy inferred from averaged data.
        residual=projected-mean
        within.append(residual.T@(weights[ix,None]*residual))
        piecewise.append(projected.T@(weights[ix,None]*projected))
        ids.append([rows[i]["source_id"] for i in ix])
    F=np.asarray(F); w=np.diff(windows,axis=1).ravel(); w=w/w.sum()
    mean=w@F; X=F-mean
    dt=np.diff(windows,axis=1).ravel()
    resolved=F.T@(dt[:,None]*F)
    unresolved=sum(within)
    reference=sum(piecewise)
    if not np.allclose(reference,resolved+unresolved,rtol=1e-9,atol=1e-12*max(np.linalg.norm(reference),1e-300)):
        raise ValueError("unresolved temporal moment split")
    return dict(force=F,mean=mean,covariance=X.T@(w[:,None]*X),
                resolved_energy_second_moment=resolved,within_window_reference_moment=unresolved,
                piecewise_reference_energy_second_moment=reference,
                physical_subsample_covariance=None,physical_source_admission=False,
                sources=ids,statistical_confidence_certified=False)

# W7-W8. Frozen material per arm, same natural source and integration
# windows. Independent external cost channels; all receiver losses are
# optimistic unless a useful fraction is explicitly supplied.
def cycle(arm,F,dt):
    n=len(arm["e"])
    Me,He,Je,wind=assemble_cells(arm["cells"],n)
    W,C,D,G,B,T,L,K=map(lambda k:finite(arm[k]),("W","C","D","G","B","T","L","K"))
    e,b,z=map(lambda k:finite(arm[k]),("e","b","z"))
    q=G.T@Me@e; start=np.r_[e,b,z]; total=dict(natural=0.,wind=0.,wind_charge=0.,loss=0.,receiver=0.,storage=0.)
    eta=float(arm["useful_fraction"])
    if not np.isfinite(eta) or not 0<=eta<=1: raise ValueError("useful fraction")
    for force,h in zip(F,dt):
        r=loaded_step(Me,He,Je,W,C,D,G,e,b,q,z,B,T,L,K,force+wind,h)
        em=(e+r["e"])/2
        total["natural"]+=float(h*em@force); total["wind"]+=float(h*em@wind)
        total["wind_charge"]+=max(0.,float(h*em@wind))
        total["loss"]+=float(r["environmental_loss"])
        total["receiver"]+=float(r["receiver_dissipation"])
        total["storage"]+=float(r["storage_change"])
        e,b,q,z=(r[k] for k in ("e","b","q","z"))
    cost=arm["external_cost_J"]
    if set(cost)!={"pump","maintenance","restoration","other"}: raise ValueError("cost partition")
    c=finite(list(cost.values()))
    if np.any(c<0): raise ValueError("negative costs")
    # Charge positive prescribed-wind input, no credit for exported wind work.
    # Wind replenishment beyond this charge belongs in independent costs.
    # Not a restored cycle certificate: full material and neutral state absent.
    total["residual"]=total["natural"]+total["wind"]-total["loss"]-total["receiver"]-total["storage"]
    total["state_return_norm"]=float(np.linalg.norm(np.r_[e,b,z]-start))
    total["net_diagnostic_J"]=eta*total["receiver"]-float(c.sum())-total["wind_charge"]
    total["receiver_ceiling_J"]=total["receiver"]
    total["physical_admission"]=False
    return total

def event_calibration(case):
    # Join source identity to every calibrated observation; no arbitrary
    # per-cell interpolation or coverage promotion.
    rows={r["original_row"]:r for r in case["radar_rows"]}
    if len(rows)!=len(case["radar_rows"]): raise ValueError("duplicate original row")
    cal={}
    for m in case["model_rows"]:
        k=m["original_row"]
        if k in cal or k not in rows: raise ValueError("model join")
        cal[k]=calibrate(rows[k],case["site_deg_m"],m)
    quad=[]
    for c in case["quadrature"]:
        k=c["original_row"]; row=rows[k]; h=cal[k]["heating"]
        if c["start"]<row["ut1_unix"] or c["end"]>row["ut2_unix"] or not c.get("support_receipt"):
            raise ValueError("quadrature outside observation or missing support")
        quad.append(dict(c,lower_W_m3=h["lower_W_m3"],upper_W_m3=h["upper_W_m3"]))
    return cal,regional(quad)

def compare(case):
    if not case.get("radar_source_sha256") or not case.get("boundary_receipt"):
        raise ValueError("source provenance")
    cal,region=event_calibration(case)
    # Baseline operator must pull back the calibrated species and wind, rather
    # than accept a disconnected arbitrary conductivity. Frozen support is
    # an explicit model assumption. Candidate is counterfactual only.
    baseline=dict(case["baseline"])
    cells=[]
    for c in baseline["cells"]:
        g=cal[c["original_row"]]
        if not c.get("support_receipt"): raise ValueError("unpaid cell trace")
        cells.append(dict(c,B_T=g["B_T"],neutral_m_s=g["wind_ecef_m_s"],species=g["species"]))
    baseline["cells"]=cells
    if not case["candidate"].get("counterfactual_receipt"): raise ValueError("unpaid candidate model")
    # Shared physical coordinate support, not merely equal array lengths.
    for k in ("W","C","D","G"):
        if not np.array_equal(finite(baseline[k]),finite(case["candidate"][k])):
            raise ValueError("unpaid common cochain basis "+k)
    windows=finite(case["windows"])
    if len(windows)>1 and not np.array_equal(windows[1:,0],windows[:-1,1]):
        raise ValueError("dynamic window gap")
    source=aligned(case["windows"],case["samples"],case["boundary_trace"])
    dt=np.diff(finite(case["windows"]),axis=1).ravel()
    base=cycle(baseline,source["force"],dt)
    candidate=cycle(case["candidate"],source["force"],dt)
    return dict(baseline=base,candidate=candidate,
                incremental_diagnostic_J=candidate["net_diagnostic_J"]-base["net_diagnostic_J"],
                calibrated_rows=cal,regional_heating=region,
                paper_reproduction=paper_heating(case["paper_cells"]) if "paper_cells" in case else None,
                source_covariance=source["covariance"],source_ids=source["sources"],
                resolved_energy_second_moment=source["resolved_energy_second_moment"],
                within_window_reference_moment=source["within_window_reference_moment"],
                physical_subsample_covariance=None,
                decision="INDETERMINATE",physical_admission=False)

def family(scenarios):
    # Finite, shared uncertainty ensemble only. Do not maximize each
    # candidate over a different forcing or pick a different load per scenario.
    if not scenarios: raise ValueError("empty scenario family")
    names=set(scenarios[0]["candidates"])
    if not names: raise ValueError("empty candidate family")
    by_name={k:[] for k in sorted(names)}
    designs={k:[finite(scenarios[0]["candidates"][k][p]) for p in ("B","T","L","K")] for k in names}
    for scene in scenarios:
        if set(scene["candidates"])!=names: raise ValueError("incomplete candidate cross product")
        if not scene.get("scenario_id"): raise ValueError("missing scenario identity")
        common=scene["common"]
        for k in by_name:
            if not all(np.array_equal(x,finite(scene["candidates"][k][p])) for x,p in zip(designs[k],("B","T","L","K"))):
                raise ValueError("scenario-dependent receiver choice "+k)
            result=compare(dict(common,candidate=scene["candidates"][k]))
            by_name[k].append(dict(scenario_id=scene["scenario_id"],result=result))
    if len(set(s["scenario_id"] for s in scenarios))!=len(scenarios):
        raise ValueError("duplicate scenario")
    score={}
    for k,results in by_name.items():
        absolute=[r["result"]["candidate"]["net_diagnostic_J"] for r in results]
        incremental=[r["result"]["incremental_diagnostic_J"] for r in results]
        score[k]=dict(worst_absolute_J=min(absolute),worst_incremental_J=min(incremental),
                      best_incremental_J=max(incremental),score_J=min(min(absolute),min(incremental)))
    return dict(scores=score,diagnostic_choice=max(score,key=lambda k:score[k]["score_J"]),
                results=by_name,decision="INDETERMINATE",
                exhaustive_physical_coverage=False)

def selftest():
    rng=np.random.default_rng(369); checks=0
    for _ in range(64):
        site=np.array([69.58,19.23,100.])
        az,el,r=rng.uniform(0,360),rng.uniform(10,80),rng.uniform(100,500)
        p=np.radians([az,el]); d=enu(*site[:2])@np.array([np.cos(p[1])*np.sin(p[0]),np.cos(p[1])*np.cos(p[0]),np.sin(p[1])])
        x=ecef(*site)+r*1000*d; g=geodetic(x)
        out=ray(site,dict(azm=az,elm=el,range=r,gdalt=g[2]/1000),"monostatic_geodetic_slant_range",.01)
        assert out["altitude_agrees"] and np.allclose(ecef(*g),x,atol=1e-5); checks+=1
        Z=rng.normal(size=(3,3)); S=Z.T@Z+np.eye(3); A=rng.normal(size=(1,3))
        E=rng.normal(size=3); y=A@E
        o=heating_bounds(A,y,S,0.)
        exact=float(y@y/(A@np.linalg.solve(S,A.T))[0,0])
        assert np.isclose(o["lower_W_m3"],exact,rtol=1e-7) and o["upper_W_m3"] is None; checks+=1
        o=heating_bounds(np.eye(3),E,S,.1)
        assert o["lower_W_m3"]<=E@S@E<=o["upper_W_m3"]; checks+=1
    s=aligned([[0,2],[2,4]],[dict(start=0,end=1,vector=[1,2],source_id="a"),dict(start=1,end=4,vector=[3,4],source_id="b")],np.eye(2))
    assert np.allclose(s["force"],[[2,3],[3,4]]) and np.allclose(s["covariance"],np.ones((2,2))*.25); checks+=1
    assert regional([dict(cell_id="x",start=0,end=2,volume_m3=3,lower_W_m3=4,upper_W_m3=None)])["lower_J"]==24; checks+=1
    # Whole cycle fixture: real donor loaded_step, not a scalar proxy.
    q=1.602176634e-19
    species=[[1e11,-q,9.109e-31,1000.],[1e11,q,16*1.66053906660e-27,20.]]
    arm=dict(cells=[dict(cell_id="a",B_T=[0,0,5e-5],neutral_m_s=[0,0,0],
                        species=species,electric_trace=np.eye(3),volume_m3=1.,
                        permittivity_F_m=1.)],
             W=np.eye(1),C=np.zeros((1,3)),D=np.zeros((1,1)),G=np.zeros((3,1)),
             B=np.array([[1.],[0.],[0.]]),T=np.zeros((1,1)),L=np.eye(1),K=np.eye(1),
             e=np.zeros(3),b=np.zeros(1),z=np.zeros(1),useful_fraction=.8,
             external_cost_J=dict(pump=0,maintenance=0,restoration=0,other=0))
    paper=paper_heating([dict(cell_id="a",start=0,end=1,volume_m3=1,
            field_mapping_receipt="synthetic",thermal_model_receipt="synthetic",support_receipt="synthetic",
            B_T=[0,0,5e-5],mapped_neutral_E_V_m=[1,0,0],species=species,
            thermal_pairs=[[1e11,16*1.66053906660e-27,20,1000,16*1.66053906660e-27,900]])])
    assert np.isclose(paper["friction_J"],3*1.380649e-23*1e11*20*100,rtol=1e-12,atol=0); checks+=1
    assert paper["joule_J"]>0 and not paper["full_region_certified"]; checks+=1
    t=cycle(arm,np.array([[1.,0,0],[1.,0,0]]),np.array([.1,.1]))
    assert abs(t["residual"])<1e-9 and t["receiver"]>0; checks+=1
    assert np.isclose(t["net_diagnostic_J"],.8*t["receiver"]); checks+=1
    # Real conditional W1-W8 and max-min cross product, synthetic source only.
    site=[69.58,19.23,100.]
    x=ecef(*site)+100000*enu(*site[:2])[:,2]
    row=dict(original_row=1,azm=0,elm=90,range=100,gdalt=geodetic(x)[2]/1000,
             ut1_unix=0,ut2_unix=.2,ne=1e11,dne=1e6,pm=0,dpm=.01,
             **{"po+":1,"dpo+":.01},co=20,dco=1,vo=0,dvo=1)
    model=dict(original_row=1,provenance="synthetic",convention_receipt="synthetic",
               convention="monostatic_geodetic_slant_range",alt_tolerance_m=.01,
               ecef_m=x,position_tolerance_m=.01,utc_support=[0,.2],
               B_ned_nT=[0,0,-50000],wind_enu_m_s=[0,0,0],species=species,
               radar_effective_collision_s=20,collision_operator_receipt="synthetic",
               quality_receipt="synthetic",los_species_weights=[0,1],los_sign=1,
               whitened_radius=1)
    base=dict(arm,cells=[dict(arm["cells"][0],original_row=1,support_receipt="synthetic")])
    candidate=dict(arm,counterfactual_receipt="synthetic")
    case=dict(radar_rows=[row],model_rows=[model],site_deg_m=site,
              radar_source_sha256="synthetic",boundary_receipt="synthetic",
              quadrature=[dict(original_row=1,cell_id="a",start=0,end=.2,volume_m3=1,
                               support_receipt="synthetic")],
              baseline=base,windows=[[0,.1],[.1,.2]],
              samples=[dict(start=0,end=.2,vector=[1,0,0],source_id="synthetic")],
              boundary_trace=np.eye(3))
    result=compare(dict(case,candidate=candidate))
    assert result["decision"]=="INDETERMINATE" and result["regional_heating"]["upper_J"] is None; checks+=1
    costly=dict(candidate,external_cost_J=dict(pump=1,maintenance=0,restoration=0,other=0))
    result=family([dict(scenario_id="one",common=case,candidates={"a":candidate,"b":costly}),
                   dict(scenario_id="two",common=case,candidates={"a":candidate,"b":costly})])
    assert result["diagnostic_choice"]=="a" and not result["exhaustive_physical_coverage"]; checks+=1
    print(f"{checks}/{checks} synthetic whole-cut geometry controls PASS")

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--selftest",action="store_true")
    p.add_argument("--case",type=Path)
    p.add_argument("--out",type=Path)
    p.add_argument("--radar",type=Path,help="authenticated original radar binary")
    args=p.parse_args()
    if args.selftest: selftest(); return
    if args.case is None or args.out is None: p.error("case and output required")
    case=json.loads(args.case.read_text())
    if args.radar is not None:
        raw=radar_rows(args.radar)
        targets=[s["common"] for s in case["scenarios"]] if "scenarios" in case else [case]
        for target in targets:
            target.update(radar_rows=raw["rows"],radar_source_sha256=RADAR_SHA)
    result=family(case["scenarios"]) if "scenarios" in case else compare(case)
    result["raw_radar_replayed"]=args.radar is not None
    args.out.write_text(json.dumps(result,default=lambda x:x.tolist(),allow_nan=False))
if __name__=="__main__": main()
