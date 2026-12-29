"""Unrestricted passive coupling relaxation at one frequency, not Earth design.
K is a free algebraic variable; physical geometry, cost and broadband causality unpaid.
"""
import numpy as np
from scipy.optimize import minimize_scalar
from solar_earth_p0_source_backreaction import solve


def geometry(H,R,D):
    H,R,D=map(lambda x:np.asarray(x,complex),(H,R,D))
    n=len(H)
    for a in (H,R,D):
        if a.shape!=(n,n) or not np.isfinite(a).all() or not np.allclose(a,a.conj().T):
            raise ValueError('invalid Hermitian geometry')
    if min(np.linalg.eigvalsh(H).min(),np.linalg.eigvalsh(R).min())<0:
        raise ValueError('passivity required')
    d,V=np.linalg.eigh(H+R)
    if d.min()<=0: raise ValueError('reopen lossless subspace')
    T=(V/np.sqrt(d))@V.conj().T
    return H,R,D,T,T@R@T,T@D@T


def direction(H,R,D,u,P=1.):
    H,R,D,T,F,G=geometry(H,R,D)
    u=np.asarray(u,complex)
    if not np.isfinite(P) or P<=0 or u.shape!=(len(H),) or not np.isfinite(u).all() or np.linalg.norm(u)==0:
        raise ValueError('invalid direction or incident power')
    u=u/np.linalg.norm(u)
    r=float(np.vdot(u,F@u).real); d=float(np.vdot(u,G@u).real)
    rho=2*P/(1+np.hypot(1.,d))
    x=np.sqrt(rho)*T@u
    # Rank-one algebraic coupling witness for a=sqrt(P), at the maximal radius.
    a=np.sqrt(P); z=a-1j*(rho*d)/(2*a)
    K=((H+R+1j*D)@x/(2*a-z))[:,None]
    return dict(fraction=rho*r/P,state=x,K=K,admitted=rho,
                physical_admission=False)


def frontier(H,R,D):
    H,R,D,T,F,G=geometry(H,R,D)
    # Exact relaxation: max over unit u of 2*r/(1+sqrt(1+d*d)).
    # For trial q, max_u min_v [r-q*(1+v*d+sqrt(1-v*v))/2]
    # <= min_v lambda_max(F-q*v*G/2)-q*(1+sqrt(1-v*v))/2.
    # Any negative dual witness excludes q, even if minimizer inaccurate.
    _,V=np.linalg.eigh(F); best=direction(H,R,D,V[:,-1]); lo=best['fraction']
    hi=min(1.,float(np.linalg.eigvalsh(F).max()))
    for _ in range(48):
        q=(lo+hi)/2
        if hi-lo<1e-10: break
        def dual(v):
            return float(np.linalg.eigvalsh(F-q*v*G/2).max()-q*(1+np.sqrt(max(0.,1-v*v)))/2)
        opt=minimize_scalar(dual,bounds=(-1.,1.),method='bounded',options={'xatol':1e-13})
        v=float(opt.x); eig,U=np.linalg.eigh(F-q*v*G/2)
        # At a degenerate top face choose a mixture with the required detuning.
        B=U[:,eig>=eig[-1]-1e-8*max(1.,abs(eig[-1]))]
        ds,Z=np.linalg.eigh(B.conj().T@G@B)
        target=v/np.sqrt(max(1e-30,1-v*v))
        t=np.clip((target-ds[0])/(ds[-1]-ds[0]),0.,1.) if ds[-1]>ds[0] else 0.
        mixture=B@(np.sqrt(1-t)*Z[:,0]+np.sqrt(t)*Z[:,-1])
        for u in [*U.T,mixture]:
            cand=direction(H,R,D,u)
            if cand['fraction']>best['fraction']: best=cand
        lo=best['fraction']
        if dual(v)<-1e-12: hi=max(lo,q)
        elif lo>=q: continue
        else: break
    return dict(lower=lo,upper=hi,witness=best,physical_admission=False,
                interval_certified=False)


def covariance_cap(Q,q,rank):
    Q=np.asarray(Q,complex)
    if Q.ndim!=2 or Q.shape[0]!=Q.shape[1] or not np.isfinite(Q).all() or not np.allclose(Q,Q.conj().T) or not 0<=q<=1 or not isinstance(rank,int) or not 0<=rank<=len(Q):
        raise ValueError('invalid covariance scope')
    d=np.linalg.eigvalsh(Q)
    if d.min()<0: raise ValueError('nonpositive covariance')
    return float(q*d[::-1][:rank].sum())



def reverse_direction(required_fraction, receiver_share):
    """Inverse of the existing unrestricted direction relaxation.
    No fit to a physical source covariance or common broadband load.
    """
    q,r=map(float,(required_fraction,receiver_share))
    if not np.isfinite([q,r]).all() or not 0<q<=1 or not 0<=r<=1:
        raise ValueError("fraction support")
    if r<q:return dict(conditional_excluded=True,max_abs_detuning=None)
    return dict(conditional_excluded=False,
                max_abs_detuning=float(np.sqrt(max(0.,(2*r/q-1)**2-1))),
                physical_admission=False,interval_certified=False)


def matched_route_reverse(delta_wave,delta_quasistatic,hurdle):
    """Exact coarse two-route half-plane from SAME exogenous drive.
    Supplied changes are signed, and useful fractions are held equal
    ACROSS arms for each route, not assumed equal between routes.
    Positive result is only an optimistic fixed-fraction sensitivity.
    """
    from solar_earth_p0_covariance_certificate import rational
    a,b,h=map(rational,(delta_wave,delta_quasistatic,hurdle))
    if h<0:raise ValueError("nonnegative hurdle")
    upper=max(a,0)+max(b,0)
    # At any selected quasistatic useful fraction q_D, solve
    # a*q_W >= h-b*q_D, or reverse the inequality if a<0.
    edge=[]
    for d in (0,1):
        c=h-b*d
        edge.append(dict(quasistatic_fraction=d,wave_threshold=None if a==0 else str(c/a),
                         sense=">=" if a>0 else "<=" if a<0 else "all" if c<=0 else "none"))
    return dict(max_increment_before_cost=str(upper),hurdle=str(h),
                conditional_excluded=upper<h,edges=edge,
                equal_fraction_threshold=str(h/(a+b)) if a+b>0 else None,
                physical_admission=False,restoration_certified=False)


def collective_control_ceiling(gain_lipschitz, duration, independent_cost, target_increment,
                               max_displacement=None):
    """A whole-history outer bound, NOT a physical actuator cost model.
    Assumes constant PSD drag metric, stationary reference, full return,
    no other uncharged gain: combined admission-minus-nondrag-loss and
    other cost improvement <= L * maximal drag-metric displacement.
    Existing material_path.drag_floor gives loss >= 4*d^2/T.
    Gain envelope L*d - 4*d^2/T - C. Exact algebra via original
    availableWorkScaled completion; floats here are diagnostics only.
    """
    L,T,C,h=map(float,(gain_lipschitz,duration,independent_cost,target_increment))
    if not np.isfinite([L,T,C,h]).all() or L<0 or T<=0 or C<0 or h<0:
        raise ValueError("control envelope")
    d=L*T/8
    if max_displacement is not None:
        cap=float(max_displacement)
        if not np.isfinite(cap) or cap<0:raise ValueError("reachable radius")
        d=min(d,cap)
    upper=L*d-4*d*d/T-C
    return dict(best_relaxed_displacement=d,increment_upper=upper,
                necessary_lipschitz_without_radius=float(np.sqrt(16*(C+h)/T)),
                conditional_excluded=upper<h,physical_admission=False,interval_certified=False)




def static_catalogue_envelope(scenarios,weights,fractions,passive_indices,candidate_indices,
                              cost_floor=0,target=0,dynamic_bound=None):
    """Exact finite coarse envelope. Each scenario has the SAME list of
    static geometries and route coordinates; fractions fixed across
    geometries within the scenario, not selected after the result.
    Weights are durations (seconds). Rows are powers (watts).

    Best fixed passive comparator and perfect-information adaptive
    candidate upper; latter relaxes every transition and observation
    constraint. No dynamic-memory benefit included. A positive gap
    is only a relaxation, not a realized controller. Missing scenarios
    or route/geometry support cannot be silently filled.
    """
    from solar_earth_p0_covariance_certificate import rational
    from fractions import Fraction as Q
    w=list(map(rational,weights));C,h=map(rational,(cost_floor,target))
    if not scenarios or len(w)!=len(scenarios) or min(w)<=0 or min(C,h)<0:
        raise ValueError("scenario support")
    if len(fractions)!=len(scenarios):raise ValueError("route support")
    n=len(scenarios[0])
    if not n or not passive_indices or not candidate_indices:
        raise ValueError("nonempty catalogue and comparison")
    for ix in (passive_indices,candidate_indices):
        if len(set(ix))!=len(ix) or any(type(i)!=int or not 0<=i<n for i in ix):
            raise ValueError("geometry index")
    values=[];k=len(fractions[0])
    for rows,f in zip(scenarios,fractions):
        f=list(map(rational,f))
        if not k or len(f)!=k or min(f)<0 or max(f)>1 or len(rows)!=n:
            raise ValueError("common route/geometry support")
        row=[]
        for v in rows:
            if len(v)!=k:raise ValueError("route dimensions")
            v=list(map(rational,v))
            if min(v)<0:raise ValueError("nonnegative route power required")
            row.append(sum((a*b for a,b in zip(v,f)),Q(0)))
        values.append(row)
    fixed=[sum((dt*v[i] for dt,v in zip(w,values)),Q(0)) for i in range(n)]
    best=max(fixed[i] for i in passive_indices)
    optimistic=sum((dt*max(v[i] for i in candidate_indices) for dt,v in zip(w,values)),Q(0))
    gap=optimistic-best-C
    # Do not treat a static response secant as a dynamical sensitivity.
    # With an independently bounded NOVEL benefit L*s above the ideal
    # adaptive memoryless work and constant drag-metric restoration cost
    # >=4*s^2/T, the following is an exact rational upper relaxation.
    dynamic=None
    if dynamic_bound is not None:
        L=rational(dynamic_bound["novel_gain_lipschitz"])
        radius=dynamic_bound.get("reachable_radius")
        radius=None if radius is None else rational(radius)
        T=sum(w,Q(0))
        if L<0 or (radius is not None and radius<0) or not dynamic_bound.get("bound_receipt"):
            raise ValueError("unpaid novel dynamic sensitivity")
        s=L*T/8
        if radius is not None:s=min(s,radius)
        extra=L*s-4*s*s/T
        dynamic=dict(best_relaxed_radius=str(s),novel_benefit_after_drag_upper_J=str(extra),
                     full_increment_upper_J=str(gap+extra),
                     conditional_excluded_for_target=gap+extra<h,
                     conditional_strict_positive_excluded=gap+extra<=0,
                     bound_receipt=dynamic_bound["bound_receipt"])
    return dict(best_fixed_passive_J=str(best),
                best_fixed_passive_indices=[i for i in passive_indices if fixed[i]==best],
                adaptive_memoryless_upper_J=str(optimistic),
                adaptive_increment_upper_J=str(gap),
                required_additional_dynamic_benefit_J=str(max(Q(0),h-gap)),
                memoryless_excluded_for_target=gap<h,
                strict_positive_memoryless_excluded=gap<=0,
                physical_admission=False,restoration_certified=False,
                dynamic_bound=dynamic,exact_for_supplied_catalogue=True)


def static_route_dominance(rows):
    """Pareto reduction for common nonnegative route fractions.
    Weakly dominated rows can tie on zero-weight directions.
    """
    from solar_earth_p0_covariance_certificate import rational
    rows=[list(map(rational,v)) for v in rows]
    if not rows or not rows[0] or any(len(v)!=len(rows[0]) or min(v)<0 for v in rows):
        raise ValueError("route support")
    return [i for i,a in enumerate(rows) if not any(
        all(x<=y for x,y in zip(a,b)) and any(x<y for x,y in zip(a,b))
        for b in rows)]



def modal_replenishment_ratio(peak_ratio,frequency_ratio,quality_ratio,energy_metric_ratio):
    """Exact conditional ratio for an isolated Lorentzian mode.

    Peak is calibrated PSD, not RMS amplitude. FWHM=f/Q, integrated
    area proportional to peak*FWHM, energy proportional to area in
    the declared observation-to-global-energy metric, loss rate=2*pi*f/Q.
    The result is a stationary natural replenishment contrast ONLY
    if all injection/dissipation accounted in the compared unloaded modes.
    Never combine peak/Q from different observation geometries as if paired.
    """
    from solar_earth_p0_covariance_certificate import rational,interval,product
    p,f,q,k=map(interval,(peak_ratio,frequency_ratio,quality_ratio,energy_metric_ratio))
    if p[0]<0 or min(f[0],q[0],k[0])<=0:raise ValueError("positive mode frame")
    width=(f[0]/q[1],f[1]/q[0])
    integrated=product(p,width)
    energy=product(k,integrated)
    power=product(energy,width)
    return dict(integrated_spectral_area_ratio=list(map(str,integrated)),
                stored_energy_ratio=list(map(str,energy)),
                replenishment_ratio=list(map(str,power)),
                physical_admission=False,exact_for_supplied_lorentzian_ratios=True)


def source_receipt_frontier(root):
    """One whole coarse pass over the actual retained source/model receipts.
    No merging of distinct epochs or source scales into physical capacity.
    The Lin comparison is a static constitutive parameter experiment,
    not the cost or trajectory of a physically achievable intervention.
    """
    import json,math
    from pathlib import Path
    from decimal import Decimal
    from solar_earth_p0_covariance_certificate import whole_funding,paired_response_margin,fixed_source_history_cap,exclusive_output_screen
    from check_smith_filsinger_earth_admittance_access import DCColumn
    root=Path(root)
    event=json.loads((root/"event_joint_support_20171218_20261204.json").read_text())
    lin=json.loads((root/"lin_modal_replay_20261202.json").read_text(),parse_float=Decimal)
    if lin["conductance_S"]!=[3,5,10,20]:raise ValueError("unexpected original model grid")
    t=event["totals"]
    if t["joint_seconds"]<=0:raise ValueError("empty original overlap")
    p=[340*4*math.pi*6371000**2,240*4*math.pi*6371000**2,
       *[t[k]/t["joint_seconds"] for k in ("incident_10RE_J","epsilon_total_B_J","epsilon_transverse_B_J")],
       float(lin["PF_Ped_GW"][1])*1e9,float(lin["JH_Ped_GW"][1])*1e9,250000*1000]
    names=("solar_toa","solar_absorbed","proton_kinetic_10RE","epsilon_total_B","epsilon_transverse_B","lin_wave_5S","lin_quasistatic_5S","gec_throughput")
    scale=[dict(id=k,W=x,required_fraction_for_99MW=99e6/x,
                required_fraction_for_1MW_net_plus_1MW_cost_at_eta_0p2=1e7/x)
           for k,x in zip(names,p)]
    ref=1;rows=[]
    for i,s in enumerate(lin["conductance_S"]):
        a=(lin["PF_Ped_GW"][i]-lin["PF_Ped_GW"][ref])*10**9
        b=(lin["JH_Ped_GW"][i]-lin["JH_Ped_GW"][ref])*10**9
        rows.append(dict(conductance_S=s,wave_change_W=str(a),quasistatic_change_W=str(b),
                         hurdles=[matched_route_reverse(str(a),str(b),h) for h in (1000000,99000000)]))
    route_rows=[[str(a*10**9),str(b*10**9)] for a,b in zip(lin["PF_Ped_GW"],lin["JH_Ped_GW"])]
    # One second equivalent power comparison only, all four states
    # assumed admissible passive comparators in this scoped relaxation.
    static=dict(nondominated_indices=static_route_dominance(route_rows),
                equal_fraction_all_static=static_catalogue_envelope([route_rows],[1],[[1,1]],
                    list(range(4)),list(range(4)),1000000,1000000),
                fixed_5S_only=static_catalogue_envelope([route_rows],[1],[[1,1]],
                    [1],list(range(4)),1000000,1000000),
                all_static_passive_admission_not_established=True)
    # Decision precision required for the 3S/5S transfer contrast.
    # Perfect nominal common scale and zero nominal error are illustrative,
    # NOT inferred error bounds from Cosgrove or DMSP validation.
    from fractions import Fraction as Q
    p0=sum(map(Q,route_rows[1]));p1=sum(map(Q,route_rows[0]))
    precision=[]
    for hurdle in (0,1000000,99000000):
        z=paired_response_margin(dict(baseline_model_J=str(p0),candidate_model_J=str(p1),
            common_scale=[1,1],differential_error_J=[0,0],incremental_cost_J=[0,0],
            target_J=hurdle,paired_frame_receipt="Lin fixed-driving static transfer comparison, 1s equivalent"))
        precision.append(dict(hurdle_W=hurdle,
            differential_error_limit_W=z["sufficient_symmetric_difference_error_radius_J"],
            independent_relative_error_limit=z["sufficient_relative_each_arm_error_radius"]))
    # Compact published aggregates only. The sign-separated flux
    # statistics are NOT simultaneous wave norms, and are NOT passed
    # to whole_funding as certified physical caps.
    polar=json.loads((root/"polar_directional_budget_20261204.json").read_text())
    if polar.get("scope")!="PUBLISHED_SIGN_SEPARATED_STATISTICAL_FLUX_NOT_SIMULTANEOUS_WAVE_NOR_CERTIFIED_ACCESS_CAP":
        raise ValueError("unexpected Polar evidence scope")
    fast={x["regime"]:x for x in polar["below_auroral_acceleration_region"]["rows"]}
    compact=[]
    for row in polar["rows"]:
        i,o=Q(row["earthward_MW"]),Q(row["outward_MW"])
        f=Q(fast[row["regime"]]["wave_MW"])
        if min(i,o,f)<=0 or i<=o:raise ValueError("published budget support")
        if i-o!=Q(row["net_MW"]):raise ValueError("published budget mismatch")
        routes={"resolved_net_only":i-o,"resolved_outward_only":o,"separate_FAST_wave_only":f}
        compact.append(dict(regime=row["regime"],resolved_down_MW=str(i),resolved_up_MW=str(o),
            resolved_net_MW=str(i-o),resolved_absolute_flux_MW=str(i+o),
            simultaneous_incident_upper_MW=None,physical_route_cap_MW=None,
            # Explicitly nominal fixed budgets and optimistic unit efficiency.
            # Targets illustrate the reverse contour, not user requirements.
            nominal_exclusive_route_screens=[dict(route=k,nominal_budget_MW=str(b),
                targets=[dict(hurdle_MW=h,minimum_useful_fraction=str(Q(h)/b),
                    exceeds_nominal_budget=Q(h)>b)
                    for h in (1,99,1000)],
                nominal_one_percent_upper_MW=str(b/100)) for k,b in routes.items()]))
    conversion=json.loads((root/"planetary_conversion_comparators_20261204.json").read_text())
    if conversion["scope"]!="PUBLISHED_CONVERSION_COMPARATORS_NOT_PLANETARY_PHYSICAL_ADMISSION":
        raise ValueError("conversion receipt scope")
    biased=[]
    for row in conversion["fixed_biased_source"]["rows"]:
        v,i=Q(row["V"]),Q(row["Isc"])
        if min(v,i)<=0:raise ValueError("fixed source comparator")
        # One second equivalent: exact conditional model, not measured
        # physical work or an actual restored cycle.
        z=fixed_source_history_cap(dict(fixed_source_law_receipt=row["scope"],
            time_support_receipt="constant nominal model, 1 second equivalent",
            fixed_source_history=[dict(duration_s=1,open_voltage_V=[str(v),str(v)],
                source_resistance_ohm=[str(v/i),str(v/i)])],required_natural_J=99000000))
        biased.append(dict(id=row["id"],conditional_screen=z,
            required_Isc_A_for_99MW=str(Q(4*99000000)/v)))
    moore=conversion["controlled_response"]["moore2007"]
    # Published conversion ratio is a reference power ratio, not a
    # metered whole-cycle efficiency. The screen is explicitly conditional
    # on complete useful output and net charge on the same work window.
    ratio=Q(str(moore["published_ratio"][1]))
    narrow=exclusive_output_screen(dict(common_work_window_receipt="unit reference driver energy; assume ratio also bounds work",
        exclusive_output_scope_receipt="only the reported generated-wave route, perfect collection",
        complete_charge_floor_receipt="assume one unit net external charge, no additional credit",
        useful_upper_J=str(ratio),charged_lower_J=1))
    conversion_screen=dict(fixed_biased_models=biased,
        narrow_controlled_wave_route_normalized=narrow,
        published_ratio_not_matched_cycle=True,actual_complete_charge_floor_J=None,
        actual_natural_work_J=None,actual_receiver_work_J=None)
    # Existing master cavity-energy owner: invert its input-power map.
    from tesla_tower_emitter_maxcut import cavity_mode_budget
    from smith_schumann_field_source_scale import E as nominal_E
    resonance=json.loads((root/"planetary_resonance_response_20261204.json").read_text())
    if resonance["scope"]!="OBSERVED_NATURAL_RESONANCE_RESPONSE_AND_CONDITIONAL_FIXED_INNOVATION_CLASS_NOT_PHYSICAL_ACCESS":
        raise ValueError("resonance receipt scope")
    reference=resonance["uniform_cavity_reference"]
    unit=cavity_mode_budget(input_w=1,coupling=1,q=reference["Q"],
        frequency_hz=reference["f_Hz"],effective_height_m=reference["assumed_effective_height_m"])
    nominal_power=(nominal_E/unit["characteristic_field_rms_v_m"])**2
    # Paired ideal fixed-innovation Lorentzian example only, NOT
    # combining non-coincident observed peak and Q at different stations.
    response=[]
    for row in resonance["fixed_innovation_peak_model"]:
        q=Q(str(row["q_ratio"]))
        response.append(dict(q_ratio=str(q),diagnostic=modal_replenishment_ratio(
            [str(q*q)]*2,[1,1],[str(q)]*2,[1,1])))
    resonance_screen=dict(uniform_reference_replenishment_W=nominal_power,
        uniform_reference_required_multiplier_for_99MW=99e6/nominal_power,
        fixed_innovation_reference=response,actual_global_mode_energy_J=None,
        actual_natural_injection_W=None,actual_receiver_work_J=None,
        measured_peak_not_paired_with_q=True,
        source_scope="toy 1 Hz equipartition field scale, not a physical cap")
    # Actual retained Lin table, solved jointly over its declared
    # static states and an explicit restored-excursion relaxation.
    # No manufactured drag metric, actuator, or passive availability.
    from solar_earth_p0_path_frontier import model_catalogue_inverse
    joint_receipt=json.loads((root/"planetary_joint_excursion_20261204.json").read_text())
    if joint_receipt["scope"]!="LIN_ACTUAL_STATIC_MODEL_ROWS_SOLVED_CONDITIONAL_JOINT_EXCURSION_NOT_PHYSICAL_CONTROL":
        raise ValueError("joint excursion receipt scope")
    original=np.array([[float(a),float(b)] for a,b in route_rows])
    retained=np.array([[x["wave_W"],x["quasistatic_W"]] for x in joint_receipt["rows"]])
    if original.shape!=retained.shape or not np.allclose(original,retained,rtol=1e-14,atol=1e-5):
        raise ValueError("joint receipt differs from original Lin rows")
    joint=[]
    for scenario in joint_receipt["scenarios"]:
        fraction=scenario["fraction"]
        if scenario["passive_scope"] not in ("5S_only","all_static"):
            raise ValueError("passive comparator")
        passive=[1] if scenario["passive_scope"]=="5S_only" else list(range(len(original)))
        # 1s equivalent cycle: distance squared / T² reported in W;
        # not a physical 1s control trajectory.
        z=model_catalogue_inverse(original,[fraction,fraction],1,passive,1.,
            scenario["target_increment_W"],scenario["extra_charge_W"])
        for c,w in zip(z["candidates"],scenario["candidates"]):
            if c["ideal_zero_drag_target_possible"]!=w["zero_drag_possible"]:
                raise ValueError("joint inverse replay mismatch")
            if c["max_drag_distance_squared"] is not None and not np.isclose(
                c["max_drag_distance_squared"],w["drag_metric_distance_squared_per_T_squared_upper_W"],rtol=1e-12,atol=1e-5):
                raise ValueError("joint budget replay mismatch")
        joint.append(dict(fraction=fraction,passive_scope=scenario["passive_scope"],
            target_increment_W=scenario["target_increment_W"],extra_charge_W=scenario["extra_charge_W"],
            inverse=z))
    dc=DCColumn(250000,2e-12,1)
    # Explicit illustration: 1 s cycle-equivalent rates; actual periodic
    # restoration not established. No actual upper cap or cost bound.
    unknown=dict(delivered_controller_J=[1000000,1000000],nonuseful_J=[0,0],
                 additional_external_cost_J=[0,0],best_passive_net_J=None,
                 target_net_J=[99000000,99000000],target_increment_J=[0,0],gross_gain=100,
                 independent_boundaries=[dict(boundary_id="unresolved_common_natural_budget",
                    natural_cap_J=None,route_cover_receipt="coarse W/B/N plus hybrid relaxation, not physical certificate",
                    routes=[dict(route_id=k,family=k,cap_J=None) for k in ("W","B","N","HYBRID")])])
    return dict(scope="COARSE_SCENARIOS_NOT_PHYSICAL_BOUND",source_scales=scale,lin_fixed_driver=rows,
                static_catalogue=static,
                compact_directional_scenarios=compact,
                conversion_comparators=conversion_screen,
                resonance_response=resonance_screen,
                joint_excursion_inverse=joint,
                actual_joint_mechanism_witness=None,
                full_dmsp_archive_required=False,
                raw_satellite_replay_required_for_coarse_screen=False,
                lin_transfer_contrast_precision=precision,
                actual_paired_error_bound=None,
                fixed_column_area_km2={str(x):dc.needed_area_m2(x)/1e6 for x in (1,1000,1000000,100000000)},
                illustrative_100fold=whole_funding(unknown),physical_admission=False)

def selftest():
    rng=np.random.default_rng(369); checks=0; worst=0.
    for _ in range(64):
        n=3; X=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
        H=X.conj().T@X+np.eye(n); R=np.diag(rng.uniform(.1,3,n)); D=X+X.conj().T
        out=frontier(H,R,D); w=out['witness']; K=w['K']
        z=solve(np.eye(n),H,-1j*D,R,K,np.ones((1,1)),0.)
        err=abs(z['receiver']-out['lower']); worst=max(worst,err)
        assert err<1e-9; checks+=1
        assert np.isclose(z['admitted'],w['admitted']); checks+=1
        assert out['lower']<=out['upper']+1e-10; checks+=1
        for i in range(8):
            k=rng.normal(size=(n,2))+1j*rng.normal(size=(n,2))
            zz=solve(np.eye(n),H,-1j*D,R,k,np.eye(2),0.)
            W=zz['transfer']; assert np.linalg.eigvalsh(W).max()<=out['upper']+1e-8; checks+=1
            assert np.trace(W).real<=covariance_cap(np.eye(2),out['upper'],2)+1e-8; checks+=1
    for d in (0.,.1,1.,10.):
        o=frontier([[.3]],[[.7]],[[d]])
        assert np.isclose(o['lower'],1.4/(1+np.hypot(1,d))); checks+=1
    # Degenerate top face: a coherent superposition cancels detuning.
    o=frontier(np.eye(2)*.3,np.eye(2)*.7,np.diag([-4.,4.]))
    assert np.isclose(o['lower'],.7) and np.isclose(o['upper'],.7); checks+=1
    assert reverse_direction(.5,.4)["conditional_excluded"];checks+=1
    assert np.isclose(reverse_direction(.5,.5)["max_abs_detuning"],0);checks+=1
    q=matched_route_reverse(9,-1,2);assert q["edges"][0]["wave_threshold"]=="2/9" and q["edges"][1]["wave_threshold"]=="1/3";checks+=1
    q=collective_control_ceiling(8,1,1,3);assert np.isclose(q["increment_upper"],3);checks+=1
    rows=[[9,1],[8,2],[7,1]]
    assert static_route_dominance(rows)==[0,1];checks+=1
    z=static_catalogue_envelope([rows],[1],[[1,1]],[0,1,2],[0,1,2],1,1)
    assert z["adaptive_increment_upper_J"]=="-1" and z["required_additional_dynamic_benefit_J"]=="2";checks+=1
    z=static_catalogue_envelope([rows],[1],[[1,1]],[0,1,2],[0,1,2],1,3,
        dict(novel_gain_lipschitz=8,reachable_radius=None,bound_receipt="manufactured"))
    assert z["dynamic_bound"]["full_increment_upper_J"]=="3";checks+=1
    # Varying exogenous source can fund adaptation even without memory.
    z=static_catalogue_envelope([[[10],[0]],[[0],[10]]],[1,1],[[1],[1]],[0,1],[0,1],0,1)
    assert z["best_fixed_passive_J"]=="10" and z["adaptive_increment_upper_J"]=="10";checks+=1
    z=modal_replenishment_ratio(["9/4","9/4"],[1,1],["3/2","3/2"],[1,1])
    assert z["stored_energy_ratio"]==["3/2","3/2"] and z["replenishment_ratio"]==["1","1"];checks+=1
    print(f'{checks}/{checks} conditional frontier checks PASS; witness residual {worst:.3g}')

if __name__=='__main__':
    import argparse,json
    from pathlib import Path
    p=argparse.ArgumentParser();p.add_argument("--source-receipts",type=Path);p.add_argument("--out",type=Path)
    a=p.parse_args()
    if a.source_receipts is None:selftest()
    else:
        z=source_receipt_frontier(a.source_receipts)
        if a.out:
            tmp=a.out.with_suffix(".tmp");tmp.write_text(json.dumps(z,indent=2)+"\n");tmp.replace(a.out)
        else:print(json.dumps(z,indent=2))
