"""Same-object causal/spectral/entropy receiving terminal.
Consumes the existing path_inertial owner, not separately fitted operators.
All geometric, material, source, reservoir and cost data are supplied;
numerical diagnostics are not physical certificates.
"""
import numpy as np
from scipy.sparse import csr_matrix,diags,vstack,block_diag
from scipy.sparse.linalg import splu
from solar_earth_p0_path_inertial import advance
from solar_earth_p0_entropy import energy, reverse_heat
from solar_earth_p0_conservative_transport import kinetic
from solar_earth_p0_global_receiving import herm
from solar_earth_p0_whole_closure import norm


def frozen_transfer(args, wave, omega, retain=None, potential=None):
    """Same actual midpoint pencil, all incident columns.
    Optional exact-in-algebra Schur reopening, including interior forcing.
    Frozen inventory/coefficients; not linearization of nonlinear entropy.
    """
    if not np.isfinite(omega) or omega<=0:raise ValueError("positive frequency")
    if wave is None:raise ValueError('explicit source and receiver ports')
    z=advance(*args,wave=wave,potential=potential,frozen_only=True)
    M,A=z["M"],z["A"];n=z["n"];N=M.shape[0]
    P=vstack([z["source"],csr_matrix((N-n,z["source"].shape[1]))],format="csr")
    D=block_diag([z["environment"],z["material_drag"],csr_matrix((N-n-z["material_drag"].shape[0],)*2)],format="csr")
    R=block_diag([z["receiver"],csr_matrix((N-n,N-n))],format="csr")
    scale=diags(1/np.sqrt(M.diagonal()))
    Q=(scale@(1j*omega*M-A)@scale).tocsc()
    F=2*(scale@P).toarray()
    if retain is None:
        X=splu(Q).solve(F)
    else:
        e=np.asarray(retain,int)
        if e.ndim!=1 or not len(e) or len(np.unique(e))!=len(e) or np.any(e<0) or np.any(e>=N):
            raise ValueError("retained support")
        i=np.setdiff1d(np.arange(N),e)
        if not len(i):X=splu(Q).solve(F)
        else:
            # Keep the same eliminated interior source and field; do not
            # discard its receiving work or assume it has zero source.
            Aee=Q[e,:][:,e].toarray();Aei=Q[e,:][:,i];Aie=Q[i,:][:,e].toarray()
            fac=splu(Q[i,:][:,i].tocsc());V=fac.solve(Aie);W=fac.solve(F[i])
            Xe=np.linalg.solve(Aee-Aei@V,F[e]-Aei@W)
            X=np.zeros_like(F);X[e]=Xe;X[i]=W-V@Xe
    residual=norm(Q@X-F)/max(norm(F),1e-300)
    X=scale@X;S=np.eye(P.shape[1])-P.T@X
    G=herm(X.conj().T@(D@X));L=herm(X.conj().T@(R@X))
    ledger=norm(np.eye(len(S))-S.conj().T@S-G-L)
    if max(residual,ledger)>1e-7:raise ValueError("unresolved pencil or work partition")
    return dict(X=X,scattering=S,voltage_scattering=-S,environment=G,receiver=L,
                residual=residual,ledger=ledger,physical_admission=False,
                outward_enclosure=False,entropy_linearization=False)



def frozen_inventory_leverage(args,wave,omega,source_columns,directions):
    """Actual inventory pullback of the frozen inertial source response.

    M,A are affine in inventory on this fixed geometry/collision chart;
    B(N), Mv(N), Hv(N), Jv(N) are built by advance, not free tensors.
    Common external incident and receiver factors remain fixed.
    Directions conserve each species total, not a claim of dynamic
    reachability or Gauss-compatible endpoint. No entropy linearization.
    """
    N=np.asarray(args[6],float);directions=np.asarray(directions,float)
    a=np.asarray(source_columns,complex)
    if not np.isfinite(omega) or omega<=0 or directions.ndim!=3 or directions.shape[1:]!=N.shape or not len(directions) or not np.isfinite(directions).all() or not np.isfinite(a).all() or a.ndim!=2:
        raise ValueError("inventory direction support")
    z=advance(*args,wave=wave,frozen_only=True)
    M,A=z["M"],z["A"];n=z["n"];d=M.shape[0]
    P=vstack([z["source"],csr_matrix((d-n,z["source"].shape[1]))],format="csr")
    R=block_diag([z["receiver"],csr_matrix((d-n,d-n))],format="csr")
    if a.shape[0]!=P.shape[1] or not a.shape[1]:raise ValueError("common source columns")
    scale=diags(1/np.sqrt(M.diagonal()))
    Q=(scale@(1j*omega*M-A)@scale).tocsc()
    fac=splu(Q);F=2*(scale@P)@a
    X=fac.solve(F);x=scale@X;b=a-P.T@x
    zu=fac.solve(scale@(R@x),trans="H")
    zn=fac.solve(scale@(P@b),trans="H")
    eta=float(wave["eta"]);rows=[]
    for dn in directions:
        if np.max(abs(dn.sum(axis=0)))>1e-12*max(1.,np.sum(abs(dn))):
            raise ValueError("species total not conserved")
        nz=abs(dn)>0
        if not np.any(nz):
            rows.append(dict(natural=0.,useful=0.,receiver=0.,affine_error=0.));continue
        h=min(1.,float(np.min(N[nz]/abs(dn[nz])))/4)
        if h<=0:raise ValueError("positive inventory support")
        arms=[]
        for sign in (-1,1):
            t=list(args);t[6]=N+sign*h*dn
            arms.append(advance(*t,wave=wave,frozen_only=True))
        lo,hi=arms
        dM=(hi["M"]-lo["M"])/(2*h);dA=(hi["A"]-lo["A"])/(2*h)
        def snorm(x):return float(np.linalg.norm(x.data))
        err=max(snorm(hi["M"]+lo["M"]-2*M)/max(snorm(M),1e-300),
                snorm(hi["A"]+lo["A"]-2*A)/max(snorm(A),1e-300))
        if err>1e-10:raise ValueError("nonaffine inventory pencil")
        rhs=scale@((dA-1j*omega*dM)@x)
        recv=float(2*np.vdot(zu,rhs).real)
        natural=float(2*np.vdot(zn,rhs).real)
        rows.append(dict(natural=natural,receiver=recv,useful=eta*recv,
                         affine_error=err,inventory_step=h))
    return dict(rows=rows,base_natural=float(np.vdot(a,a).real-np.vdot(b,b).real),
                base_receiver=float(np.vdot(x,R@x).real),
                base_residual=norm(Q@X-F)/max(norm(F),1e-300),
                physical_admission=False,reachability_certified=False,
                scope="FROZEN_ACTUAL_INVENTORY_PENCIL_NOT_RESTORED_HISTORY")


def initial_store(base,x,N,P,U,E,mass,formation,volumes,eos):
    c,theta,ref=eos
    return float(.5*x@(base[0]@x)+kinetic(N,P,mass).sum()+U.sum()+
                 energy(N,E,volumes,c,theta,ref).sum()+np.sum(N@formation))


def paired_history(common, arms, incident, dt, retain_history=False, retain_pencils=False):
    """One fixed physical/reference chart and shared incident history.
    Loads fixed within each arm. Heat exchange is an explicit prescribed
    schedule, not a physically validated actuator. No implicit entropy sink.
    """
    if len(arms)!=2:raise ValueError("baseline and candidate")
    if retain_pencils and (common.get("polarization") is not None or "controller_ports" in common):
        raise ValueError("material pencil alone omits dynamic polarization")
    a=np.asarray(incident,float);dt=np.asarray(dt,float)
    if dt.ndim!=1 or not len(dt) or a.ndim!=2 or len(a)!=len(dt) or np.any(dt<=0) or not np.isfinite(dt).all() or not np.isfinite(a).all():
        raise ValueError("common incident history")
    base,K,L,G,C=(common[k] for k in ("base","K","L","G","C"))
    x0,N0,P0,U0,o0,E0=[np.asarray(common[k],float) for k in ("x","N","momentum","U","other","entropy")]
    m,q,form,el,vol,ta,tb,area,B,nu=[common[k] for k in ("mass","charge","formation","elements","volumes","tails","heads","area","fields","nu")]
    eos=common["eos"];Pwave=csr_matrix(common["source_ports"])
    RF=csr_matrix(common["controller_ports"]) if "controller_ports" in common else None
    if RF is not None and (RF.shape[0]!=len(x0) or RF.shape[1]<1):
        raise ValueError("fixed controller source frame")
    if Pwave.shape!=(len(x0),a.shape[1]) or not common.get("source_frame_receipt") or not common.get("state_frame_receipt"):
        raise ValueError("common source/state frame")
    start=initial_store(base,x0,N0,P0,U0,E0,m,form,vol,eos)
    polar0=common.get("polarization")
    if polar0 is not None:
        p0=np.asarray(polar0["state"],float)
        aa=np.asarray(polar0["a0"],float)
        beta=np.asarray(polar0["beta"],float)
        trace=csr_matrix(polar0["trace"])
        if trace.shape!=(len(x0),len(p0)) or aa.shape!=p0.shape or beta.shape!=p0.shape:
            raise ValueError("shared polarization chart")
        polar_start=float(np.sum(aa*p0*p0/2+beta*p0**4/4))
        start+=polar_start
    results=[]
    for arm in arms:
        x,N,P,U,o,E=[v.copy() for v in (x0,N0,P0,U0,o0,E0)]
        V=csr_matrix(arm["receiver_factor"]);R=V@V.T
        Qheat=np.asarray(arm["heat_schedule"],float)
        if Qheat.shape!=(len(dt),*E.shape) or not np.isfinite(Qheat).all():raise ValueError("explicit heat support")
        force=np.asarray(arm.get("material_force_schedule",np.zeros((len(dt),*P.shape))),float)
        if force.shape!=(len(dt),*P.shape) or not np.isfinite(force).all():raise ValueError("explicit material force schedule")
        recovery=float(arm.get("material_recovery",0.))
        if not np.isfinite(recovery) or not 0<=recovery<=1:raise ValueError("material recovery")
        eta=float(arm["eta"])
        rf_schedule=None
        if RF is not None:
            rf_schedule=np.asarray(arm["rf_schedule"],float)
            if (rf_schedule.shape!=(len(dt),RF.shape[1]) or
                not np.isfinite(rf_schedule).all()):
                raise ValueError("explicit controller RF drive history")
        elif "rf_schedule" in arm:
            raise ValueError("controller schedule without common port geometry")
        rf_recovery=float(arm.get("rf_recovery",0.))
        if not np.isfinite(rf_recovery) or not 0<=rf_recovery<=1:
            raise ValueError("RF recovery fraction")
        pschedule=None
        pstate=None
        pinitial=None
        plast=None
        precovery=float(arm.get("polarization_recovery",0.))
        if not np.isfinite(precovery) or not 0<=precovery<=1:
            raise ValueError("polarization recovery")
        if polar0 is not None:
            pschedule=np.asarray(arm["polarization_schedule"],float)
            if (pschedule.shape!=(len(dt)+1,len(p0)) or
                not np.isfinite(pschedule).all() or np.any(pschedule<=0) or
                not np.array_equal(pschedule[0],aa)):
                raise ValueError("common initial constitutive parameter and full schedule")
            pstate=p0.copy();pinitial=pstate.copy();plast=pschedule[0].copy()
        elif "polarization_schedule" in arm:
            raise ValueError("polarization schedule without common shared material chart")
        # Explicit independent cost lower/upper; includes pump,
        # maintenance, heat handling and all other external charges.
        costs=arm["cost_J"]
        if set(costs)!={"pump","maintenance","heat_handling","other"}:raise ValueError("cost partition")
        bounds=np.array(list(costs.values()),float)
        if bounds.shape!=(4,2) or np.any(bounds[:,0]<0) or np.any(bounds[:,0]>bounds[:,1]) or not np.isfinite(bounds).all():raise ValueError("cost interval")
        sums=dict.fromkeys(("natural_J","controller_J","receiver_J","useful_J","parasitic_J","external_heat_J","external_entropy","loss","signed_material_work_J","modulation_work_J","polarization_relaxation_J"),0.)
        prod=0.;max_energy=0.;max_gauss=0.;rows=[];actuator_charge=0.;outgoing_energy=0.;unrecovered=0.
        modulation_charge=0.;unrecovered_modulation=0.;max_polarization_identity=0.
        controller_charge=0.;unrecovered_rf=0.
        max_inventory_excursion=0.;max_momentum_excursion=0.
        history=[];pencils=[]
        def snapshot(t):
            return dict(time_s=float(t),field=x.copy().tolist(),inventory=N.copy().tolist(),
                        momentum=P.copy().tolist(),thermal_pool=U.copy().tolist(),
                        boundary_charge=o.copy().tolist(),entropy=E.copy().tolist(),
                        **({"polarization_state":pstate.copy().tolist(),
                            "constitutive_parameter":plast.copy().tolist()}
                           if pstate is not None else {}))
        if retain_history:history.append(snapshot(0.))
        elapsed=0.
        for j,h in enumerate(dt):
            wave=dict(P=Pwave,R=R,receiver_factor=V,incident=a[j],eta=eta)
            controller_step=(dict(P=RF,incident=rf_schedule[j])
                             if RF is not None else None)
            polar_step=(dict(polar0,state=pstate,a0=pschedule[j],
                             a1=pschedule[j+1]) if pstate is not None else None)
            z=advance(base,K,L,G,C,x,N,P,U,m,q,form,el,vol,ta,tb,area,B,nu,h,o,
                      entropy=(E,*eos),wave=wave,external_heat=Qheat[j],
                      material_force=force[j],retain_pencil=retain_pencils,
                      polarization=polar_step,controller=controller_step)
            if retain_pencils:pencils.append(z['pencil'])
            for k in sums:
                sums[k]+=(z["polarization"]["modulation_work_J"] if k=="modulation_work_J" and polar_step is not None else
                          z["polarization"]["relaxation_J"] if k=="polarization_relaxation_J" and polar_step is not None else
                          0. if k in ("modulation_work_J","polarization_relaxation_J") else z[k])
            if controller_step is not None:
                cw=z["controller_J"]
                controller_charge+=max(0.,cw)-rf_recovery*max(0.,-cw)
                unrecovered_rf+=(1-rf_recovery)*max(0.,-cw)
            if polar_step is not None:
                pm=z["polarization"]
                pstate=np.asarray(pm["state"],float)
                plast=pschedule[j+1].copy()
                signed=pm["modulation_work_J"]
                modulation_charge+=max(0.,signed)-precovery*max(0.,-signed)
                unrecovered_modulation+=(1-precovery)*max(0.,-signed)
                max_polarization_identity=max(max_polarization_identity,
                       abs(pm["energy_identity_error_J"]))
            w=z["material_work_by_species_J"]
            # No free cross-channel recovery through an unspecified bus.
            positive=float(np.maximum(w,0).sum());negative=float(np.maximum(-w,0).sum())
            actuator_charge+=positive-recovery*negative
            unrecovered+=(1-recovery)*negative
            outgoing_energy+=float(h*(z["outgoing"]@z["outgoing"]))
            t=z["entropy_data"];prod+=t["entropy_production"]
            max_energy=max(max_energy,abs(z["energy_error"]));max_gauss=max(max_gauss,z["gauss_error"])
            if retain_history:
                xm=(x+z["state"])/2
            x,N,P,U,o=[z[k] for k in ("state","N","P","U","other")];E=t["entropy"]
            elapsed+=h
            if retain_history:
                frame=snapshot(elapsed)
                frame.update(incident=a[j].tolist(),outgoing=np.asarray(z["outgoing"]).tolist(),
                    natural_J=float(z["natural_J"]),receiver_J=float(z["receiver_J"]),
                    loss_J=float(z["loss"]),material_work_J=float(z["signed_material_work_J"]),
                    external_heat_J=float(z["external_heat_J"]),
                    controller_J=float(z["controller_J"]),
                    rf_incident=(rf_schedule[j].tolist() if RF is not None else []),
                    rf_outgoing=(np.asarray(z["controller_outgoing"]).tolist()
                                 if RF is not None else []),
                    modulation_work_J=(float(z["polarization"]["modulation_work_J"])
                        if polar_step is not None else 0.),
                    polarization_relaxation_J=(float(z["polarization"]["relaxation_J"])
                        if polar_step is not None else 0.))
                port=Pwave.T@xm; receiver_trace=V.T@xm
                path_voltage=np.asarray(L.T@xm);edge_charge=z["transfer"]@q
                edge_work=path_voltage*edge_charge
                frame.update(source_trace=port.tolist(),receiver_trace=receiver_trace.tolist(),
                    edge_voltage_midpoint=path_voltage.tolist(),edge_charge=edge_charge.tolist(),
                    edge_work=edge_work.tolist(),transfer=z["transfer"].tolist(),
                    field_to_material_J=float(z["work"]),
                    path_work_error_J=float(edge_work.sum()-z["work"]),
                    material_work_by_species_J=w.tolist())
                history.append(frame)
            max_inventory_excursion=max(max_inventory_excursion,float(np.linalg.norm(N-N0)))
            max_momentum_excursion=max(max_momentum_excursion,float(np.linalg.norm(P-P0)))
            rows.append(dict(step=j,energy_error=z["energy_error"],gauss_error=z["gauss_error"],
                             natural_J=z["natural_J"],useful_J=z["useful_J"],loss_J=z["loss"],
                             signed_material_work_J=z["signed_material_work_J"],external_heat_J=z["external_heat_J"],
                             entropy_production=t["entropy_production"],
                             external_entropy=t["external_entropy"],
                             controller_J=z["controller_J"],
                             modulation_work_J=(z["polarization"]["modulation_work_J"]
                                 if polar_step is not None else 0.),
                             polarization_relaxation_J=(z["polarization"]["relaxation_J"]
                                 if polar_step is not None else 0.)))
        finish=initial_store(base,x,N,P,U,E,m,form,vol,eos)
        if pstate is not None:
            finish+=float(np.sum(plast*pstate*pstate/2+beta*pstate**4/4))
        # Each returned coordinate remains visible; not replace by a single
        # scalar store residual (equal energy does not imply restoration).
        residuals={k:float(np.linalg.norm(v-w)) for k,v,w in zip(
          ("field","inventory","momentum","thermal_pool","boundary_charge","entropy"),
          (x,N,P,U,o,E),(x0,N0,P0,U0,o0,E0))}
        if pstate is not None:
            residuals["polarization_state"]=float(np.linalg.norm(pstate-pinitial))
            residuals["constitutive_parameter"]=float(np.linalg.norm(plast-aa))
        req=reverse_heat(N,E,E0,vol,*eos)
        supplied_energy=float(np.maximum(Qheat,0).sum())
        # Charge at least positive injected thermal energy; heat handling
        # interval must represent additional expenditure, no export credit.
        c=bounds.sum(axis=0)+supplied_energy+actuator_charge+modulation_charge+controller_charge
        net=(sums["useful_J"]-c[1],sums["useful_J"]-c[0])
        results.append(dict(**sums,net_diagnostic_J=net,external_cost_J=c.tolist(),
                    material_actuator_charge_J=actuator_charge,
                    controller_actuator_charge_J=controller_charge,
                    unrecovered_rf_work_J=unrecovered_rf,
                    modulation_actuator_charge_J=modulation_charge,
                    unrecovered_modulation_work_J=unrecovered_modulation,
                    max_polarization_identity_error_J=max_polarization_identity,
                    outgoing_energy_J=outgoing_energy,
                    unrecovered_material_work_J=unrecovered, exported_heat_J=float(np.maximum(-Qheat,0).sum()),
                    independent_cost_J=bounds.sum(axis=0).tolist(),storage_change_J=finish-start,
                    energy_balance_J=finish-start+sums["receiver_J"]+sums["loss"]
                       +sums["polarization_relaxation_J"]-sums["natural_J"]
                       -sums["controller_J"]
                       -sums["external_heat_J"]-sums["signed_material_work_J"]
                       -sums["modulation_work_J"],
                    max_step_energy_error=max_energy,max_gauss_error=max_gauss,
                    entropy_balance=float(E.sum()-E0.sum()-prod-sums["external_entropy"]),
                    entropy_production=prod,restoration_residuals=residuals,
                    max_inventory_excursion=max_inventory_excursion,max_momentum_excursion=max_momentum_excursion,
                    reverse_heat_at_final_inventory_J=req.tolist(),
                    required_entropy_export_if_restored=prod,
                    numerical_closed_entropy_obstruction_indicator=bool(not np.any(Qheat) and prod>0),
                    rows=rows,**({'history':history} if retain_history else {}),**({'pencils':pencils} if retain_pencils else {})))
    b,z=results
    incident_energy=float(np.sum(dt[:,None]*a*a))
    for result in results:
        leak=result["outgoing_energy_J"]+result["loss"]+result["parasitic_J"]
        leak+=result["polarization_relaxation_J"]+result["exported_heat_J"]
        leak+=result["unrecovered_material_work_J"]+result["unrecovered_modulation_work_J"]
        leak+=result["unrecovered_rf_work_J"]
        # Retain storage difference until actual restoration. Same incident
        # energy in both arms; difference of leakage is the restored contrast.
        ledger=[incident_energy-leak-result["storage_change_J"]-c for c in result["independent_cost_J"][::-1]]
        result["leakage_net_J"]=ledger
        result["leakage_identity_error_J"]=float(np.max(np.abs(np.asarray(ledger)-result["net_diagnostic_J"])))
    lo=z["net_diagnostic_J"][0]-b["net_diagnostic_J"][1]
    hi=z["net_diagnostic_J"][1]-b["net_diagnostic_J"][0]
    contrast={k:float(z[k]-b[k]) for k in ("natural_J","receiver_J","useful_J","loss",
        "parasitic_J","exported_heat_J","unrecovered_material_work_J",
        "modulation_work_J","polarization_relaxation_J",
        "unrecovered_modulation_work_J","storage_change_J")}
    return dict(baseline=b,candidate=z,absolute_J=z["net_diagnostic_J"],incremental_J=(lo,hi),
                matched_work_contrast=contrast,
                incident_reference_energy_J=float(np.sum(dt[:,None]*a*a)),
                decision="UNKNOWN",physical_admission=False,restoration_certified=False,
                source_admission=False,outward_enclosure=False)



def matched_pumping_history(common, arm, incident, dt, pump_off_step, off_cost_J):
    """Replay supplied reference controls, never infer physical actuation.

    Same initial state, receiver, operator chart, natural incident history.
    No free resets. The source-off port remains connected (zero incident).
    Force/heat are existing material controls, not an invented RF pump.
    Independent external costs for pump-off are supplied, not prorated.
    All contrasts are finite-history diagnostics including storage change.
    """
    a=np.asarray(incident,float);dt=np.asarray(dt,float)
    if dt.ndim!=1 or not len(dt) or type(pump_off_step)!=int or not 0<pump_off_step<len(dt):
        raise ValueError("interior pump-off index")
    force=np.asarray(arm["material_force_schedule"],float)
    heat=np.asarray(arm["heat_schedule"],float)
    if force.shape!=(len(dt),*np.shape(common["momentum"])) or heat.shape!=(len(dt),*np.shape(common["entropy"])):
        raise ValueError("full control schedules")
    zero=dict(arm,material_force_schedule=np.zeros_like(force),heat_schedule=np.zeros_like(heat))
    if "controller_ports" in common:
        rf=np.asarray(arm["rf_schedule"],float)
        if rf.shape[0]!=len(dt):
            raise ValueError("full RF schedule support")
        zero["rf_schedule"]=np.zeros_like(rf)
    if common.get("polarization") is not None:
        schedule=np.asarray(arm["polarization_schedule"],float)
        if schedule.shape!=(len(dt)+1,len(common["polarization"]["state"])):
            raise ValueError("polarization schedule support")
        initial=np.asarray(common["polarization"]["a0"],float)
        zero["polarization_schedule"]=np.tile(initial,(len(dt)+1,1))
    # Non-pump charges are not silently removed from control arms.
    # Pump cost alone is absent in zero-control arms.
    zero["cost_J"]=dict(arm["cost_J"],pump=[0.,0.])
    f=force.copy();q=heat.copy();f[pump_off_step:]=0.;q[pump_off_step:]=0.
    off=dict(arm,material_force_schedule=f,heat_schedule=q,cost_J=off_cost_J)
    if "controller_ports" in common:
        rfoff=rf.copy();rfoff[pump_off_step:]=0.
        off["rf_schedule"]=rfoff
    if common.get("polarization") is not None:
        switched=schedule.copy()
        switched[pump_off_step+1:]=switched[pump_off_step]
        off["polarization_schedule"]=switched
    ab=paired_history(common,[zero,arm],np.zeros_like(a),dt,retain_history=True)
    cd=paired_history(common,[zero,arm],a,dt,retain_history=True)
    ef=paired_history(common,[zero,off],a,dt,retain_history=True)
    arms=dict(neither=ab["baseline"],controller_only=ab["candidate"],
              natural_only=cd["baseline"],both=cd["candidate"],pump_off=ef["candidate"])
    if ef["baseline"]["history"]!=arms["natural_only"]["history"]:
        raise ValueError("common baseline replay mismatch")
    A,B,C,D=(arms[k] for k in ("neither","natural_only","controller_only","both"))
    names=("field","inventory","momentum","thermal_pool","boundary_charge","entropy")
    if common.get("polarization") is not None:
        names=names+("polarization_state","constitutive_parameter")
    residuals=[]
    for frames in zip(*(x["history"] for x in (A,B,C,D))):
        residuals.append(dict(time_s=frames[0]["time_s"],**{
            k:(np.asarray(frames[3][k])-np.asarray(frames[1][k])
               -np.asarray(frames[2][k])+np.asarray(frames[0][k])).tolist() for k in names}))
    # Factor differences at the same incident and receiver chart before reduction.
    # The C/A contrast has zero incident but retains the connected source port.
    def difference(p,q,h):
        a,b=np.asarray(p["source_trace"]),np.asarray(q["source_trace"])
        u,v=np.asarray(p["receiver_trace"]),np.asarray(q["receiver_trace"])
        if p["incident"]!=q["incident"]:raise ValueError("unequal incident frame")
        i=np.asarray(p["incident"])
        return np.array([h*((a-b)@(2*i-a-b)),float(arm["eta"])*h*((u-v)@(u+v))])
    db=np.array([difference(d,b,h) for d,b,h in zip(D["history"][1:],B["history"][1:],dt)])
    ca=np.array([difference(c,a,h) for c,a,h in zip(C["history"][1:],A["history"][1:],dt)])
    for j,frames in enumerate(zip(*(x["history"] for x in (A,B,C,D)))):
        if j:
            for k in ("edge_voltage_midpoint","edge_charge","edge_work","transfer"):
                residuals[j][k]=(np.asarray(frames[3][k])-np.asarray(frames[1][k])-np.asarray(frames[2][k])+np.asarray(frames[0][k])).tolist()
    keys=("natural_J","controller_J","receiver_J","useful_J","loss","signed_material_work_J",
          "modulation_work_J","polarization_relaxation_J",
          "external_heat_J","storage_change_J")
    return dict(scope="MATCHED_NONLINEAR_REFERENCE_HISTORY_NOT_PHYSICAL_ADMISSION",
        source_frame_receipt=common["source_frame_receipt"],state_frame_receipt=common["state_frame_receipt"],
        pump_off_step=pump_off_step,arms=arms,interaction_history=residuals,
        interaction_work={k:D[k]-B[k]-C[k]+A[k] for k in keys},
        factored_contrasts=dict(natural_increment_J=float(db[:,0].sum()),
            useful_increment_J=float(db[:,1].sum()),natural_interaction_J=float((db-ca)[:,0].sum()),
            useful_interaction_J=float((db-ca)[:,1].sum())),
        natural_increment_J=D["natural_J"]-B["natural_J"],
        useful_increment_J=D["useful_J"]-B["useful_J"],
        net_increment_interval_J=cd["incremental_J"],
        physical_admission=False,restoration_certified=False,
        best_passive_certified=False,decision="UNKNOWN")




def opposed_port_response(plus, minus, dt, eta):
    """Same reference and source chart, before quadratic observation.
    Opposed control schedules must be established by the caller.
    No finite-difference error enclosure or physical gain claim.
    """
    if not np.isfinite(eta) or not 0 <= eta <= 1:
        raise ValueError("receiver efficiency")
    for key in ("source_frame_receipt","state_frame_receipt"):
        if plus[key]!=minus[key]:raise ValueError("mismatched frame")
    p=plus["arms"]["both"]["history"];m=minus["arms"]["both"]["history"]
    b=plus["arms"]["natural_only"]["history"]
    if b!=minus["arms"]["natural_only"]["history"]:
        raise ValueError("different natural reference")
    dt=np.asarray(dt,float)
    if dt.ndim!=1 or len(p)!=len(m) or len(m)!=len(b) or len(b)!=len(dt)+1 or not np.isfinite(dt).all() or np.any(dt<=0):
        raise ValueError("time support")
    rows=[]
    for h,pp,mm,bb in zip(dt,p[1:],m[1:],b[1:]):
        if pp["time_s"]!=bb["time_s"] or mm["time_s"]!=bb["time_s"] or pp["incident"]!=bb["incident"] or mm["incident"]!=bb["incident"]:
            raise ValueError("different incident or clock")
        a=np.asarray(bb["incident"],float)
        row=dict(time_s=bb["time_s"])
        for key in ("source_trace","receiver_trace"):
            x,y,z=[np.asarray(f[key],float) for f in (pp,mm,bb)]
            if x.ndim!=1 or x.shape!=y.shape or x.shape!=z.shape or not all(np.isfinite(t).all() for t in (x,y,z)):
                raise ValueError("port support")
            d=x-z;f=y-z;e=(d+f)/2;o=(d-f)/2
            if key=="source_trace":
                terms=[2*h*((a-z)@e),-h*(e@e),-h*(o@o)]
                odd=2*h*((a-z-e)@o)
            else:
                terms=[2*h*eta*(z@e),h*eta*(e@e),h*eta*(o@o)]
                odd=2*h*eta*((z+e)@o)
            row[key]=dict(even_field=e.tolist(),odd_field=o.tolist(),
                even_field_baseline_J=float(terms[0]),even_field_squared_J=float(terms[1]),
                observation_only_J=float(terms[2]),even_work_J=float(sum(terms)),odd_work_J=float(odd))
        rows.append(row)
    names=("even_field_baseline_J","even_field_squared_J","observation_only_J","even_work_J","odd_work_J")
    return dict(rows=rows,totals={k:{n:sum(r[k][n] for r in rows) for n in names}
        for k in ("source_trace","receiver_trace")},physical_admission=False,
        nonlinear_gain_certified=False,decision="UNKNOWN")



def material_feedback_decomposition(common, arms, incident, dt):
    """Exact-in-algebra attribution on the natural baseline's time-dependent
    pencil. Direct arm freezes the baseline matrices, pressure and remap
    increments; remaining contributions use the actual controlled trajectory.
    This is retrospective, not an independent nonlinear predictor or an
    error enclosure. Sparse pencil histories remain in memory only.
    """
    v0,v1=[csr_matrix(a["receiver_factor"]) for a in arms]
    if v0.shape!=v1.shape or (v0-v1).nnz or arms[0]["eta"]!=arms[1]["eta"]:
        raise ValueError("same receiver required")
    out=paired_history(common,arms,incident,dt,retain_pencils=True)
    b,c=[out[k].pop("pencils") for k in ("baseline","candidate")]
    n=len(common["x"]);S=csr_matrix(common["base"][0])
    parts=np.zeros((4,len(b[0]["pre"])))
    names=("direct","material_matrix","pressure","remap")
    rows=[]
    def metric(x):
        return float(np.sqrt(max(0.,x@(S@x))))
    for i,(h,r,z) in enumerate(zip(dt,b,c)):
        M,A=r["M"],r["A"]
        from solar_earth_p0_path_inertial import material_pencil_directional
        dN=z["inventory"]-r["inventory"]
        dz=material_pencil_directional(r["inventory"],dN,
            common["mass"],common["charge"],common["volumes"],
            common["G"],common["L"],common["tails"],common["heads"],
            common["area"],common["fields"],common["nu"],n)
        dM,dA=dz["dM"],dz["dA"]
        # The existing frozen material pencil is affine in inventory
        # at fixed field, collision and receiving geometry.
        rawM=z["M"]-M;rawA=z["A"]-A
        mismatch=max(np.linalg.norm((rawM-dM).data),np.linalg.norm((rawA-dA).data))
        scale=diags(1/np.sqrt(M.diagonal()))
        Q=M-h*A/2;B=M+h*A/2
        fac=splu((scale@Q@scale).tocsc())
        mid=(z["pre"]+z["post"])/2
        sources=(h*(z["external_force"]-r["external_force"]),
            h*(dA@mid)-dM@(z["post"]-z["pre"]),
            h*(z["pressure_force"]-r["pressure_force"]),np.zeros(len(mid)))
        parts=np.array([scale@fac.solve(scale@(B@p+f)) for p,f in zip(parts,sources)])
        parts[3]+=(z["endpoint"]-z["post"])-(r["endpoint"]-r["post"])
        actual=z["endpoint"]-r["endpoint"];error=actual-parts.sum(axis=0)
        rows.append(dict(step=i+1,field_components={k:p[:n].tolist() for k,p in zip(names,parts)},
            field_norms={k:metric(p[:n]) for k,p in zip(names,parts)},
            actual_field=actual[:n].tolist(),field_error=metric(error[:n]),
            feedback_norm=metric(parts[1:,:n].sum(axis=0)),
            material_pencil_affine_discrepancy=float(mismatch)))
    return dict(rows=rows,baseline=out["baseline"],candidate=out["candidate"],
        physical_admission=False,error_enclosed=False,decision="UNKNOWN")



def trajectory_directional(common,arm,incident,dt,material_force_direction,
                           incident_direction=None,heat_direction=None):
    """One analytic same-state directional trajectory, not repeated FD probes.

    Every step consumes the original nonlinear Maxwell/multifluid, entropy,
    remap and source/receiver operators. No independent wave re-fit or
    suppressed material feedback. Fixed physical/reference geometry and
    source/receiver trace; no claimed RF actuator or periodic restoration.
    """
    from solar_earth_p0_path_inertial import advance_directional
    if common.get("polarization") is not None or "controller_ports" in common:
        raise ValueError("trajectory tangent needs added controller/constitutive Jacobian")
    a=np.asarray(incident,float);hs=np.asarray(dt,float)
    force=np.asarray(arm["material_force_schedule"],float)
    dforce=np.asarray(material_force_direction,float)
    qheat=np.asarray(arm["heat_schedule"],float)
    da=np.zeros_like(a) if incident_direction is None else np.asarray(incident_direction,float)
    dq=np.zeros_like(qheat) if heat_direction is None else np.asarray(heat_direction,float)
    if (a.ndim!=2 or hs.shape!=(len(a),) or force.shape!=dforce.shape or
        force.shape[0]!=len(a) or qheat.shape!=dq.shape or
        qheat.shape[0]!=len(a) or da.shape!=a.shape or
        not np.all(np.isfinite(hs)) or np.any(hs<=0)):
        raise ValueError("common directional trajectory support")
    if not all(np.isfinite(z).all() for z in (a,force,dforce,qheat,da,dq)):
        raise ValueError("finite directional history")
    base,K,L,G,C=[common[k] for k in ("base","K","L","G","C")]
    keys=("x","N","momentum","U","other","entropy")
    x,N,P,U,o,E=[np.asarray(common[k],float).copy() for k in keys]
    dx=np.zeros_like(x);dN=np.zeros_like(N);dP=np.zeros_like(P)
    do=np.zeros_like(o);dE=np.zeros_like(E)
    Pw=csr_matrix(common["source_ports"])
    V=csr_matrix(arm["receiver_factor"])
    R=V@V.T
    props={k:common[k] for k in ("mass","charge","formation","elements",
                                  "volumes","tails","heads","area","fields","nu")}
    eos=common["eos"]
    rows=[];sum_natural=0.;sum_receiver=0.;sum_material=0.;sum_ledger=0.
    clock=0.
    for j,h in enumerate(hs):
        wave=dict(P=Pw,R=R,receiver_factor=V,eta=arm["eta"],
                  incident=a[j])
        z=advance_directional(
            base,K,L,G,C,x,N,P,U,props["mass"],props["charge"],
            props["formation"],props["elements"],props["volumes"],
            props["tails"],props["heads"],props["area"],props["fields"],
            props["nu"],h,o,(E,*eos),wave,force[j],qheat[j],
            dx,dN,dP,do,dE,dforce[j],dq[j],da[j])
        clock+=h
        x,N,P,o,E=(z[k] for k in ("state","N","P","other","entropy"))
        dx,dN,dP,do,dE=(z[k] for k in ("dstate","dN","dP","dother","dentropy"))
        U=np.zeros_like(U)
        sum_natural+=z["signed_natural_work_tangent_J"]
        sum_receiver+=z["receiver_work_tangent_J"]
        sum_material+=z["signed_material_work_tangent_J"]
        sum_ledger+=z["whole_ledger_tangent_J"]
        S=csr_matrix(base[0])
        gauss=csr_matrix(K).T@(S@dx)-np.asarray(C)@(dN@props["charge"])-do
        rows.append(dict(step=j,time_s=float(clock),field=x.tolist(),
            dfield=dx.tolist(),dinventory=dN.tolist(),
            dmomentum=dP.tolist(),dentropy=dE.tolist(),
            dboundary_charge=do.tolist(),
            natural_tangent_J=z["signed_natural_work_tangent_J"],
            useful_tangent_J=z["useful_work_tangent_J"],
            material_tangent_J=z["signed_material_work_tangent_J"],
            ledger_tangent_J=z["whole_ledger_tangent_J"],
            implicit_residual=z["implicit_residual"],
            tangent_gauss_residual=float(np.linalg.norm(gauss)),
            zero_flux_count=z["zero_flux_count"]))
    return dict(scope="ANALYTIC_DIRECTIONAL_SAME_STATE_REFERENCE_NOT_PHYSICAL_ADMISSION",
        rows=rows,total_natural_tangent_J=sum_natural,
        total_receiver_tangent_J=sum_receiver,
        total_useful_tangent_J=float(arm["eta"]*sum_receiver),
        total_signed_material_tangent_J=sum_material,
        total_ledger_tangent_J=sum_ledger,
        endpoint=dict(field=dx.tolist(),inventory=dN.tolist(),
                      momentum=dP.tolist(),boundary_charge=do.tolist(),
                      entropy=dE.tolist()),
        state_frame_receipt=common["state_frame_receipt"],
        source_frame_receipt=common["source_frame_receipt"],
        physical_admission=False,
        analytically_directional_on_selected_donor_branches=True,
        restoration_certified=False,decision="UNKNOWN")


def moving_directional_probe(common, arm, incident, dt, force_direction,
                             amplitude, scales=(1., .5, .25)):
    """Right/left numerical directional tangents of THE nonlinear trajectory.

    Uses the original coupled advance, EOS pressure, material matrices,
    donor-positive remap and source/receiver ports. This is a convergence
    probe, not an analytically differentiated operator or error certificate.
    Baseline can have nonzero momentum and nonzero path transport. No implicit
    inventory/entropy reset; identical initial state and natural source.
    """
    inc=np.asarray(incident,float); h=np.asarray(dt,float)
    direction=np.asarray(force_direction,float)
    force=np.asarray(arm["material_force_schedule"],float)
    if direction.shape!=force.shape or not np.isfinite(direction).all() or not np.any(direction):
        raise ValueError("nonzero controlled force tangent on actual schedule")
    if not np.isfinite(amplitude) or amplitude<=0 or not np.isfinite(force).all():
        raise ValueError("positive perturbation amplitude")
    ss=np.asarray(scales,float)
    if ss.shape!=(3,) or not np.all(np.isfinite(ss)) or not np.all(ss>0) or not np.all(np.diff(ss)<0):
        raise ValueError("three strictly decreasing positive scales")
    names=("field","inventory","momentum","thermal_pool","boundary_charge","entropy")
    metrics=("natural_J","receiver_J","useful_J","loss","signed_material_work_J","storage_change_J")
    records=[]; reference=None; source_frame=common["source_frame_receipt"]
    state_frame=common["state_frame_receipt"]
    for s in ss:
        eps=float(amplitude*s)
        plus=dict(arm,material_force_schedule=force+eps*direction)
        minus=dict(arm,material_force_schedule=force-eps*direction)
        p=paired_history(common,[arm,plus],inc,h,retain_history=True)
        m=paired_history(common,[arm,minus],inc,h,retain_history=True)
        b=p["baseline"]; c=p["candidate"]; d=m["candidate"]
        if b["history"]!=m["baseline"]["history"]:
            raise ValueError("common baseline changed between perturbed runs")
        if reference is None:reference=b
        elif reference["history"]!=b["history"]:
            raise ValueError("reference changed across scales")
        f0,f1,f2=[z["history"] for z in (b,c,d)]
        rhs=[];flow_changes=0;zero_flux=0
        for j,(z0,zp,zm) in enumerate(zip(f0[1:],f1[1:],f2[1:])):
            for z in (zp,zm):
                if z["incident"]!=z0["incident"] or z["time_s"]!=z0["time_s"]:
                    raise ValueError("source/clock mismatch")
            base_f=np.asarray(z0["transfer"])
            plus_f=np.asarray(zp["transfer"]);minus_f=np.asarray(zm["transfer"])
            zero_flux+=int(np.count_nonzero(base_f==0.))
            flow_changes+=int(np.count_nonzero((base_f>0)&((plus_f<=0)|(minus_f<=0)) |
                                                (base_f<0)&((plus_f>=0)|(minus_f>=0))))
            right={};left={};central={}
            for k in names:
                x,y,z=[np.asarray(row[k],float) for row in (z0,zp,zm)]
                right[k]=((y-x)/eps).tolist()
                left[k]=((x-z)/eps).tolist()
                central[k]=((y-z)/(2*eps)).tolist()
            # The matched natural work is factored at the SAME incident.
            a=np.asarray(z0["incident"]);p0,pplus,pminus=[
                np.asarray(z["source_trace"]) for z in (z0,zp,zm)]
            v0,vplus,vminus=[
                np.asarray(z["receiver_trace"]) for z in (z0,zp,zm)]
            natural_right=float(h[j]*((pplus-p0)@(2*a-pplus-p0))/eps)
            natural_left=float(h[j]*((p0-pminus)@(2*a-p0-pminus))/eps)
            useful_right=float(arm["eta"]*h[j]*((vplus-v0)@(vplus+v0))/eps)
            useful_left=float(arm["eta"]*h[j]*((v0-vminus)@(v0+vminus))/eps)
            rhs.append(dict(time_s=z0["time_s"],right=right,left=left,central=central,
                natural_right_J=natural_right,natural_left_J=natural_left,
                useful_right_J=useful_right,useful_left_J=useful_left))
        end=rhs[-1]
        right_gap={k:float(np.linalg.norm(np.asarray(end["right"][k])-np.asarray(end["left"][k])))
                   for k in names}
        # Every step comes from the actual coupled trajectory, including work
        # and nonrestored storage. Do not infer derivative of independent cost.
        summary={k:float((c[k]-d[k])/(2*eps)) for k in metrics}
        records.append(dict(scale=float(s),amplitude=float(eps),steps=rhs,
            endpoint_tangent=end["central"],endpoint_right_left_gap=right_gap,
            source_tangent_J=float(sum(t["natural_right_J"]+t["natural_left_J"] for t in rhs)/2),
            useful_tangent_J=float(sum(t["useful_right_J"]+t["useful_left_J"] for t in rhs)/2),
            work_tangent=summary,zero_flux_edges=zero_flux,branch_crossings=flow_changes,
            perturbed_restoration=(c["restoration_residuals"],d["restoration_residuals"])))
    # The finest central slope is only a numerical tangent candidate.
    # The remainder is evaluated in the original EM energy metric, BEFORE
    # observing receiver power. Use identical baseline and state frame.
    S=csr_matrix(common["base"][0])
    if (S-S.T).nnz and np.max(np.abs((S-S.T).data))>1e-12:
        raise ValueError("non-symmetric storage metric")
    slope=np.asarray(records[-1]["endpoint_tangent"]["field"])
    xref=np.asarray(reference["history"][-1]["field"])
    metric=lambda x:float(np.sqrt(max(0.,x@(S@x))))
    for record in records:
        eps=record["amplitude"]
        # recover signed end fields from the stored right and left tangents
        last=record["steps"][-1]
        right=np.asarray(last["right"]["field"])
        left=np.asarray(last["left"]["field"])
        xp=xref+eps*right;xm=xref-eps*left
        even=(xp+xm)/2-xref
        odd=(xp-xm)/2
        record["nonlinear_field"]=dict(
            even_metric=metric(even),
            even_over_amplitude_squared=metric(even)/(eps*eps),
            odd_minus_tangent_metric=metric(odd-eps*slope),
            plus_remainder_metric=metric(xp-xref-eps*slope),
            minus_remainder_metric=metric(xm-xref+eps*slope),
            tangent_metric=metric(slope))
    def discrepancy(key, i, j):
        return float(np.linalg.norm(
            np.asarray(records[i]["endpoint_tangent"][key])-
            np.asarray(records[j]["endpoint_tangent"][key])))
    convergence={k:dict(coarse_to_medium=discrepancy(k,0,1),
                       medium_to_fine=discrepancy(k,1,2))
                 for k in names}
    return dict(scope="NUMERICAL_MOVING_STATE_DIRECTIONAL_TANGENT_NOT_ANALYTIC_CERTIFICATE",
        source_frame_receipt=source_frame,state_frame_receipt=state_frame,
        records=records,convergence=convergence,
        common_initial_state=True,common_natural_source=True,
        physical_admission=False,tangent_certified=False,
        restored_work_certified=False,decision="UNKNOWN")


def export_reference_pumping(path, force_sign=1):
    """Existing radial subcomplex reference; not full planet or RF pump."""
    import json
    from pathlib import Path
    from check_path_inertial import graph,fixture
    from solar_earth_p0_path_current import chart
    rows,S,J,K=fixture(1);n=len(S);vertices,edges,ta,tb=graph()
    L,G,C0,C1=chart(rows,1,vertices,edges,n);nv=len(vertices)
    N=np.full((nv,3),10.);E=N*.01
    m=np.array([1.,2.,3.])*1e-8;q=np.array([-1.,1.,0.])*1e-4
    v=L[:,0].toarray().reshape(n,1);v*=1e-5/max(np.linalg.norm(v),1e-300)
    P=np.zeros((nv,3,3))
    common=dict(base=(S,np.zeros_like(S),J),K=K,L=L,G=G,C=np.r_[C0,C1],
        x=np.zeros(n),N=N,momentum=P,U=np.zeros(nv),other=np.zeros(K.shape[1]),
        entropy=E,mass=m,charge=q,formation=np.zeros(3),elements=np.array([[1,0,1],[0,1,1]]),
        volumes=np.ones(nv),tails=ta,heads=tb,area=np.ones(len(edges)),
        fields=np.tile([0.,0.,1e-5],(nv,1)),nu=np.full((nv,2),1e4),
        eos=(np.full(3,1.5),np.full(3,1e-8),np.full(3,10.)),source_ports=csr_matrix(v),
        source_frame_receipt="check_path_inertial.fixture(1):edge0",
        state_frame_receipt="check_path_current.fixture(1):graph")
    dt=np.full(8,1e-5);force=np.zeros((len(dt),*P.shape))
    # Manufactured regression pulse only, not physical actuator parameters.
    if force_sign not in (-1,1):raise ValueError("reference orientation")
    force[:4,0,0,0]=force_sign*1e-10
    costs={k:[0.,0.] for k in ("pump","maintenance","heat_handling","other")}
    arm=dict(receiver_factor=csr_matrix(v*.5),eta=.8,heat_schedule=np.zeros((len(dt),nv,3)),
        material_force_schedule=force,cost_J=costs)
    out=matched_pumping_history(common,arm,np.full((len(dt),1),.01),dt,2,costs)
    out["force_sign"]=force_sign
    out["geometry"]=dict(vertices=[dict(radial_fraction=float(t),direction=np.asarray(x).tolist())
        for t,x in vertices],edges=[list(e) for e in edges],altitude_mid_m=float(rows[0][0]),
        radial_width_m=float(rows[0][1]),trace="L.T @ field",spatial_scope="RADIAL_SUBCOMPLEX_REFERENCE")
    for h in [a["history"] for a in out["arms"].values()]+[out["interaction_history"]]:
        for frame in h:
            frame["edge_voltage"]=(L.T@np.asarray(frame["field"])).tolist()
    if any(np.any(np.asarray(f["field"])) or np.any(np.asarray(f["momentum"])) for f in out["arms"]["neither"]["history"]):
        raise ValueError("zero-source uniform null failed")
    for a in out["arms"].values():
        if abs(a["energy_balance_J"])>1e-10 or abs(a["entropy_balance"])>1e-9 or abs(a["leakage_identity_error_J"])>1e-10:
            raise ValueError("reference ledger acceptance")
    if not all(np.array_equal(out["arms"]["both"]["history"][i]["field"],
                             out["arms"]["pump_off"]["history"][i]["field"]) for i in range(3)):
        raise ValueError("pump-off prefix mismatch")
    Path(path).write_text(json.dumps(out,allow_nan=False,separators=(",",":"))+"\n")
    return out


def selftest():
    # Same prior geometry fixture, not invented independent operators.
    from check_path_inertial import graph,fixture
    from solar_earth_p0_path_current import chart
    from solar_earth_p0_entropy import exchange_heat
    rows,S,J,K=fixture(1);n=len(S);vertices,edges,ta,tb=graph()
    L,G,C0,C1=chart(rows,1,vertices,edges,n);C=np.r_[C0,C1];nv=len(vertices)
    N=np.full((nv,3),10.);E=N*.01
    m=np.array([1.,2.,3.])*1e-8;q=np.array([-1.,1.,0.])*1e-4
    el=np.array([[1,0,1],[0,1,1]]);vol=np.ones(nv);area=np.ones(len(edges))
    fields=np.tile([0.,0.,1e-5],(nv,1));nu=np.full((nv,2),1e4)
    base=(S,np.zeros_like(S),J);x=np.zeros(n);P=np.zeros((nv,3,3));U=np.zeros(nv);other=np.zeros(K.shape[1])
    eos=(np.full(3,1.5),np.full(3,1e-8),np.full(3,10.))
    # Use the same edge trace for one manufactured source/load port.
    v=np.asarray(L[:,0].toarray() if hasattr(L[:,0],"toarray") else L[:,0]).reshape(n,1)
    v=v*(1e-5/max(np.linalg.norm(v),1e-300));Pw=csr_matrix(v);V=csr_matrix(v*.5)
    args=(base,K,L,G,C,x,N,P,U,m,q,np.zeros(3),el,vol,ta,tb,area,fields,nu,1e-5,other)
    wave=dict(P=Pw,R=V@V.T,receiver_factor=V,incident=np.array([.01]),eta=.8)
    f=frozen_transfer(args,wave,200.)
    g=frozen_transfer(args,wave,200.,retain=np.arange(n))
    assert np.allclose(f["receiver"],g["receiver"],atol=1e-12)
    assert np.allclose(f["X"],g["X"],rtol=1e-7,atol=1e-10)
    dn=np.zeros_like(N);dn[0,0]=dn[0,1]=1.;dn[1,0]=dn[1,1]=-1.
    z=frozen_inventory_leverage(args,wave,200.,np.array([[1.]]),[dn])
    eps=1e-3
    out=[]
    for sign in (-1,1):
        tmp=list(args);tmp[6]=N+sign*eps*dn
        out.append(frozen_transfer(tuple(tmp),wave,200.))
    expected=float((out[1]["receiver"][0,0]-out[0]["receiver"][0,0]).real/(2*eps))
    assert np.isclose(z["rows"][0]["receiver"],expected,rtol=1e-5,atol=1e-12)
    tgt=E-.001;heat=reverse_heat(N,E,tgt,vol,*eos)
    back,_=exchange_heat(N,E,vol,*eos,heat);assert np.allclose(back,tgt)
    common=dict(base=base,K=K,L=L,G=G,C=C,x=x,N=N,momentum=P,U=U,other=other,entropy=E,mass=m,charge=q,
                formation=np.zeros(3),elements=el,volumes=vol,tails=ta,heads=tb,area=area,fields=fields,nu=nu,
                eos=eos,source_ports=Pw,source_frame_receipt="fixture",state_frame_receipt="fixture")
    arm=dict(receiver_factor=V,eta=.8,heat_schedule=np.zeros((2,nv,3)),cost_J={k:[0.,0.] for k in ("pump","maintenance","heat_handling","other")})
    z=paired_history(common,[arm,dict(arm,receiver_factor=2*V)],[[.01],[.02]],[1e-5,1e-5])
    assert z["decision"]=="UNKNOWN"
    for a in (z["baseline"],z["candidate"]):
        assert abs(a["energy_balance_J"])<1e-10
        assert abs(a["entropy_balance"])<1e-9
        assert abs(a["leakage_identity_error_J"])<1e-10
    force=np.zeros((2,*P.shape));force[0,0,0,0]=1e-10
    active=dict(arm,material_force_schedule=force)
    z=matched_pumping_history(common,active,[[.01],[.02]],[1e-5,1e-5],1,arm["cost_J"])
    assert len(z["arms"])==5 and len(z["interaction_history"])==3
    for a in z["arms"].values():
        assert len(a["history"])==3
        assert a["history"][0]["field"]==x.tolist()
        assert abs(a["energy_balance_J"])<1e-10
    assert z["arms"]["both"]["history"]==z["arms"]["pump_off"]["history"]
    assert not z["physical_admission"] and not z["restoration_certified"]
    zero=dict(arm,material_force_schedule=np.zeros_like(force))
    feedback=material_feedback_decomposition(common,[zero,zero],[[.01],[.02]],[1e-5,1e-5])
    assert all(r["field_error"]==0 and not any(r["field_norms"].values()) for r in feedback["rows"])
    feedback=material_feedback_decomposition(common,[zero,active],[[.01],[.02]],[1e-5,1e-5])
    assert feedback["rows"][-1]["field_norms"]["direct"]>0
    assert all(r["material_pencil_affine_discrepancy"]<1e-12 for r in feedback["rows"])
    assert all(r["field_error"]<=1e-8*max(r["field_norms"].values())+1e-21 for r in feedback["rows"])
    print("same-state frozen/Schur/entropy receiving, five-arm and feedback controls PASS (manufactured)")


if __name__=="__main__":
    import argparse
    p=argparse.ArgumentParser()
    p.add_argument("--export-reference")
    p.add_argument("--force-sign",type=int,choices=(-1,1),default=1)
    a=p.parse_args()
    if a.export_reference:
        export_reference_pumping(a.export_reference,a.force_sign)
    else:selftest()
