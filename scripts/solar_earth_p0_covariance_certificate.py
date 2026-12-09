"""Exact rational residual PSD and shared-source moment dual.
Finite conditional certificate only; no physical model or floating enclosure
manufactured. JSON rationals are ints or decimal/fraction strings, NEVER float.
Hermitian matrices supplied as real/imag parts in the same energy frame.
"""
from fractions import Fraction as Q
import argparse,json
from pathlib import Path

def rational(x):
    if type(x) not in (int,str):raise ValueError("explicit rational required")
    return Q(x)
def matrix(x):
    a=[[rational(v) for v in row] for row in x]
    if not a or any(len(row)!=len(a) for row in a):raise ValueError("square matrix")
    return a
def realify(m):
    R,I=matrix(m["real"]),matrix(m["imag"]);n=len(R)
    if len(I)!=n or any(R[i][j]!=R[j][i] or I[i][j]!=-I[j][i] for i in range(n) for j in range(n)):raise ValueError("Hermitian input")
    return [R[i]+[-x for x in I[i]] for i in range(n)]+[I[i]+R[i] for i in range(n)]

def ldl_psd(A):
    """Exact no-pivot PSD elimination. A zero pivot MUST have zero row.
    A PSD matrix admits such a factorization in this fixed ordering.
    Verify the original matrix reconstruction, not just pivot signs.
    """
    n=len(A);M=[row[:] for row in A];L=[[Q(i==j) for j in range(n)] for i in range(n)];D=[]
    if any(len(row)!=n for row in A) or any(A[i][j]!=A[j][i] for i in range(n) for j in range(n)):raise ValueError("symmetric input")
    for k in range(n):
        p=M[k][k]
        if p<0:raise ValueError("negative residual pivot")
        D.append(p)
        if p==0:
            if any(M[i][k] for i in range(k+1,n)):raise ValueError("zero pivot with nonzero row")
            continue
        for i in range(k+1,n):L[i][k]=M[i][k]/p
        for i in range(k+1,n):
            for j in range(k+1,n):M[i][j]-=L[i][k]*p*L[j][k]
    for i in range(n):
        for j in range(n):
            if sum((L[i][k]*D[k]*L[j][k] for k in range(n)),Q(0))!=A[i][j]:raise ValueError("LDL reconstruction")
    return dict(pivots=[str(x) for x in D],lower=[[str(x) for x in row] for row in L])

def interval(x):
    a,b=map(rational,x)
    if a>b:raise ValueError("reversed interval")
    return a,b
def product(a,b):
    v=[x*y for x in a for y in b];return min(v),max(v)
def dual_bound(case):
    """F is common-source contrast or candidate output operator.
    For C PSD, energy tr(C) in p, moment tr(H C) in respective interval:
    verify alpha I <= F - sum(lambda H) <= beta I exactly.
    Then obtain an exact conditional bound on tr(F C).
    """
    F=realify(case["F"]);n=len(F)
    alpha,beta=map(rational,case["residual_eigen_interval"])
    p=interval(case["energy_J"])
    if alpha>beta or p[0]<0:raise ValueError("source or spectral interval")
    R=[row[:] for row in F];lo,hi=product((alpha,beta),p)
    for moment in case.get("moments",[]):
        H=realify(moment["H"]);lam=rational(moment["lambda"])
        if len(H)!=n:raise ValueError("source dimension")
        for i in range(n):
            for j in range(n):R[i][j]-=lam*H[i][j]
        a,b=product((lam,lam),interval(moment["interval"]));lo+=a;hi+=b
    D0=[[R[i][j]-alpha*(i==j) for j in range(n)] for i in range(n)]
    D1=[[beta*(i==j)-R[i][j] for j in range(n)] for i in range(n)]
    return dict(lower_J=str(lo),upper_J=str(hi),lower_certificate=ldl_psd(D0),upper_certificate=ldl_psd(D1),
                physical_admission=False,exact_for_supplied_rational_matrices=True,
                continuum_or_physical_error_included=False)

def selftest():
    I=[[0,0],[0,0]]
    case=dict(F=dict(real=[[1,0],[0,-1]],imag=I),residual_eigen_interval=[-1,-1],energy_J=[3,3],
        moments=[dict(H=dict(real=[[1,0],[0,0]],imag=I),**{"lambda":2},interval=[2,2])])
    r=dual_bound(case);assert r["lower_J"]==r["upper_J"]=="1"
    A=[[Q(1),Q(1)],[Q(1),Q(1)]];assert ldl_psd(A)["pivots"]==["1","0"]
    for A in ([[Q(0),Q(1)],[Q(1),Q(1)]],[[Q(-1)]]):
        try:ldl_psd(A)
        except ValueError:pass
        else:raise AssertionError("invalid PSD accepted")
    # Non-real Hermitian matrix with eigenvalues 0,2.
    case=dict(F=dict(real=[[1,0],[0,1]],imag=[[0,1],[-1,0]]),residual_eigen_interval=[0,2],energy_J=[1,1])
    r=dual_bound(case);assert r["lower_J"]=="0" and r["upper_J"]=="2"
    keys=("outgoing","environment","parasitic","exported_heat","unrecovered_actuation","other_cost")
    def arm(out):
        return dict(leakage_J={k:[out,out] if k=="outgoing" else [0,0] for k in keys},storage_change_J=[0,0])
    r=restored_leakage_bound(dict(common_incident_J=[8,10],baseline=arm(6),candidate=arm(4)))
    assert r["absolute_J"]==["4","6"] and r["incremental_J"]==["2","2"]
    assert r["conditional_status"]=="CONDITIONAL_POSITIVE"
    r=inventory_separation(dict(inventory_map=[[1],[-1]],target_delta=[2,-2],velocity_cap=[1],dual_direction=[1,-1]))
    assert r["conditional_exclusion"] and r["strict_gap"]=="2"
    c=dict(delivered_controller_J=[1,1],nonuseful_J=[2,2],additional_external_cost_J=[1,1],best_passive_net_J=[3,3],target_net_J=[1,1],target_increment_J=[1,1],gross_gain=100,
           independent_boundaries=[dict(boundary_id="one",natural_cap_J=100,route_cover_receipt="fixture",routes=[dict(route_id="w",family="W",cap_J=80),dict(route_id="n",family="N",cap_J=80)])])
    r=whole_funding(c);assert r["optimistic_access_upper_J"]=="100" and r["known_target_required_natural_J"]==["101","101"] and r["conditional_status"]=="CONDITIONAL_EXCLUDED"
    c["independent_boundaries"][0]["natural_cap_J"]=None
    c["independent_boundaries"][0]["routes"][0]["cap_J"]=None
    r=whole_funding(c);assert r["optimistic_access_upper_J"] is None and r["conditional_status"]=="UNKNOWN"
    c["best_passive_net_J"]=None
    assert whole_funding(c)["jointly_required_natural_J"] is None
    r=wave_flux_fibre(dict(signed_net_J=[3,3],power_frame_receipt="fixture"))
    assert r["incident_J"]==["3",None] and r["outgoing_J"]==["0",None]
    r=wave_flux_fibre(dict(signed_net_J=[-2,3],sum_wave_norms_J=[5,7],power_frame_receipt="fixture"))
    assert r["incident_J"]==["3/2","5"] and r["outgoing_J"]==["1","9/2"]
    r=paired_response_margin(dict(baseline_model_J=90,candidate_model_J=110,common_scale=[1,1],
        differential_error_J=[-2,2],incremental_cost_J=[3,4],target_J=10,paired_frame_receipt="fixture"))
    assert r["incremental_J"]==["14","19"] and r["sufficient_relative_each_arm_error_radius"]=="3/100"
    c=dict(matched_forcing_receipt="fixture",common_boundary_receipt="fixture",
        complete_work_partition_receipt="fixture",full_state_restoration_receipt="fixture",
        best_passive_scope_receipt="fixture",best_passive_net_J=[3,4],
        candidate=dict(signed_natural_J=[10,10],delivered_controller_J=[1,1],
            useful_J=[8,8],nonuseful_J=[3,3],additional_external_cost_J=[1,1],
            total_external_charge_J=[2,2],storage_change_J=[0,0]))
    z=restored_boundary_margin(c)
    assert z["absolute_J"]==["6","6"] and z["incremental_J"]==["2","3"] and z["conditional_status"]=="CONDITIONAL_ABOVE_TARGETS"
    c["best_passive_net_J"]=None
    assert restored_boundary_margin(c)["conditional_status"]=="UNKNOWN"
    c["candidate"]["useful_J"]=[9,9]
    try:restored_boundary_margin(c)
    except ValueError:pass
    else:raise AssertionError("inconsistent natural work ledger admitted")
    z=fixed_source_history_cap(dict(fixed_source_law_receipt="fixture",time_support_receipt="fixture",
        fixed_source_history=[dict(duration_s=2,open_voltage_V=[-4,-3],source_resistance_ohm=[2,3]),
                              dict(duration_s=1,open_voltage_V=[1,2],source_resistance_ohm=[1,2])],
        required_natural_J=6))
    assert z["available_work_upper_J"]=="5" and z["conditional_excluded"]
    z=exclusive_output_screen(dict(common_work_window_receipt="fixture",exclusive_output_scope_receipt="fixture",
        complete_charge_floor_receipt="fixture",useful_upper_J=4,charged_lower_J=5))
    assert z["net_upper_J"]=="-1" and z["conditional_status"]=="CONDITIONAL_EXCLUDED"
    z=exclusive_output_screen(dict(common_work_window_receipt="fixture",exclusive_output_scope_receipt="fixture",
        complete_charge_floor_receipt="fixture",useful_upper_J=None,charged_lower_J=5))
    assert z["net_upper_J"] is None and z["conditional_status"]=="UNKNOWN"
    c=dict(conditional_innovation_receipt="fixture",energy_frame_receipt="fixture",
        complete_source_support_receipt="fixture",expected_restoration_scope_receipt="fixture",
        innovation_history=[dict(count=3,inverse_storage_upper=[[2,1],[1,2]],
                                  covariance_upper=[[3,1],[1,3]])],
        expected_loss_and_extra_charge_floor_J=1,expected_net_target_J=20)
    z=innovation_work_cap(c)
    assert z["expected_natural_work_upper_J"]=="21" and z["expected_net_upper_J"]=="20"
    assert z["conditional_expected_strict_target_excluded"]
    c["innovation_history"][0]["covariance_upper"]=[[1,2],[2,1]]
    try:innovation_work_cap(c)
    except ValueError:pass
    else:raise AssertionError("indefinite covariance admitted")
    print("21 exact covariance/leakage/inventory/whole-funding/observation controls PASS")


def restored_leakage_bound(case):
    """Exact rational conditional terminal for a shared incident budget.
    Given independently valid bounds on nonnegative leakages, not
    numerical estimates masquerading as physical interval certificates.
    All named partitions are required, and both storage differences must
    be exactly zero in the supplied interval. This does not establish
    full coordinate restoration or nonempty physical admissible support.
    """
    keys={"outgoing","environment","parasitic","exported_heat","unrecovered_actuation","other_cost"}
    p=interval(case["common_incident_J"])
    if p[0]<0:raise ValueError("nonnegative incident")
    def arm(a):
        if set(a["leakage_J"])!=keys:raise ValueError("complete leakage partition")
        if interval(a["storage_change_J"])!=(Q(0),Q(0)):raise ValueError("not restored energy")
        items=[interval(a["leakage_J"][k]) for k in sorted(keys)]
        if any(a<0 for a,b in items):raise ValueError("nonnegative leakage")
        return tuple(sum((a[i] for a in items),Q(0)) for i in (0,1))
    a,b=arm(case["baseline"]),arm(case["candidate"])
    absolute=(p[0]-b[1],p[1]-b[0])
    incremental=(a[0]-b[1],a[1]-b[0])
    status=("CONDITIONAL_POSITIVE" if min(absolute[0],incremental[0])>0
            else "CONDITIONAL_EXCLUDED" if min(absolute[1],incremental[1])<=0
            else "UNKNOWN")
    # Necessary candidate leakage must be strictly below both caps.
    return dict(absolute_J=list(map(str,absolute)),incremental_J=list(map(str,incremental)),
                leakage_baseline_J=list(map(str,a)),leakage_candidate_J=list(map(str,b)),
                necessary_leakage_strict_upper_J=str(min(p[1],a[1])),
                sufficient_leakage_strict_upper_J=str(min(p[0],a[0])),
                conditional_status=status,exact_for_supplied_intervals=True,
                physical_admission=False,restoration_certified=False)


def inventory_separation(case):
    """Exact support-function certificate for d=A v, |v_j|<=cap_j.
    A must be the actual rational inventory map dt*(G^T kron I)*W;
    this routine does not certify that upstream physical map.
    Donor constraints can only further restrict this outer box.
    """
    A=[[rational(x) for x in row] for row in case["inventory_map"]]
    d=list(map(rational,case["target_delta"]))
    cap=list(map(rational,case["velocity_cap"]))
    lam=list(map(rational,case["dual_direction"]))
    if not A or not cap or len(A)!=len(d) or len(lam)!=len(d) or any(len(row)!=len(cap) for row in A) or min(cap)<0:
        raise ValueError("inventory separation support")
    projection=sum((a*b for a,b in zip(lam,d)),Q(0))
    upper=sum((cap[j]*abs(sum((lam[i]*A[i][j] for i in range(len(d))),Q(0))) for j in range(len(cap))),Q(0))
    gap=abs(projection)-upper
    return dict(projection=str(projection),support_upper=str(upper),strict_gap=str(gap),
                conditional_exclusion=gap>0,exact_for_supplied_rational_map=True,physical_admission=False)



def whole_funding(case):
    """Coarse W/B/N terminal, exact rational for supplied physical bounds.

    One interval per independent natural boundary, not one per mechanism.
    W/B/N may share the same budget; route ceilings are an optimistic
    nonnegative allocation relaxation. Null upper means unresolved,
    not zero. Signed natural work may be negative in actual arms.
    All units are work over a common restored cycle.
    """
    def nonnegative(x):
        a,b=interval(x)
        if a<0:raise ValueError("negative cost or target")
        return a,b
    W=nonnegative(case["delivered_controller_J"])
    D=nonnegative(case["nonuseful_J"])
    K=nonnegative(case["additional_external_cost_J"])
    base=interval(case["best_passive_net_J"]) if case["best_passive_net_J"] is not None else None
    target=nonnegative(case["target_net_J"])
    inc=nonnegative(case["target_increment_J"])
    gain=rational(case["gross_gain"])
    if gain<1 or W[0]<=0:raise ValueError("positive controller and gain >= 1")
    # A >= D+K+target, A >= D+K+base+increment,
    # A >= D+(gain-1)*W, jointly on the SAME candidate.
    absolute=tuple(D[i]+K[i]+target[i] for i in (0,1))
    incremental=None if base is None else tuple(D[i]+K[i]+base[i]+inc[i] for i in (0,1))
    gross=tuple(D[i]+(gain-1)*W[i] for i in (0,1))
    req=tuple(max(absolute[i],gross[i],incremental[i] if incremental else absolute[i]) for i in (0,1))
    roots=case["independent_boundaries"]
    if not roots:raise ValueError("empty physical boundary")
    if len(roots)>1 and not case.get("disjoint_boundary_receipt"):raise ValueError("unpaid disjoint source scope")
    seen=set();route_ids=set();upper=Q(0);details=[]
    for root in roots:
        key=root["boundary_id"]
        if not key or key in seen:raise ValueError("duplicate natural budget")
        seen.add(key)
        cap=None if root["natural_cap_J"] is None else rational(root["natural_cap_J"])
        if cap is not None and cap<0:raise ValueError("negative source cap")
        routes=root["routes"]
        if not routes:raise ValueError("empty routes")
        if not root.get("route_cover_receipt"):raise ValueError("unpaid complete route cover")
        caps=[]
        for route in routes:
            rid=route["route_id"]
            if not rid or rid in route_ids or route["family"] not in ("W","B","N","HYBRID"):
                raise ValueError("route identity")
            route_ids.add(rid)
            c=None if route["cap_J"] is None else rational(route["cap_J"])
            if c is not None and c<0:raise ValueError("negative route cap")
            caps.append(c)
        total=None if any(c is None for c in caps) else sum(caps,Q(0))
        choices=[x for x in (cap,total) if x is not None]
        local=min(choices) if choices else None
        upper=None if upper is None or local is None else upper+local
        details.append(dict(boundary_id=key,optimistic_access_upper_J=None if local is None else str(local)))
    # Even independent cost extrema give only a relaxation; they need not
    # be jointly attainable. A failed outer relaxation excludes, a passed
    # relaxation does NOT supply a candidate or a guaranteed lower bound.
    excl=upper is not None and upper<req[0]
    def show(x):return None if x is None else list(map(str,x))
    return dict(required_natural_absolute_J=show(absolute),
                required_natural_increment_J=show(incremental),
                required_natural_gross_gain_J=show(gross),
                jointly_required_natural_J=show(req) if base is not None else None,
                known_target_required_natural_J=show(req),
                optimistic_access_upper_J=None if upper is None else str(upper),
                net_upper_J=None if upper is None else str(upper-D[0]-K[0]),
                boundary_details=details,
                conditional_status="CONDITIONAL_EXCLUDED" if excl else "UNKNOWN",
                actual_best_passive_unresolved=base is None,
                physical_admission=False,restoration_certified=False,
                exact_for_supplied_rational_bounds=True)



def wave_flux_fibre(case):
    """Exact aggregate wave observation fibre for one declared common
    power-normalized boundary and window. N=I-O, S=I+O, I,O>=0.
    A signed Poynting integral N alone cannot upper-bound incident
    energy. S must be separately calibrated in the SAME wave frame,
    not an arbitrary E/B intensity or upstream flux proxy.
    """
    n0,n1=interval(case["signed_net_J"])
    if not case.get("power_frame_receipt"):raise ValueError("unpaid wave frame")
    s=case.get("sum_wave_norms_J")
    s0,s1=(Q(0),None) if s is None else (
        rational(s[0]),None if s[1] is None else rational(s[1]))
    if s0<0 or (s1 is not None and s1<s0):raise ValueError("wave sum interval")
    if s1 is not None:
        n0=max(n0,-s1);n1=min(n1,s1)
        if n0>n1:raise ValueError("inconsistent signed net and norm sum")
    def directed(lo,hi):
        return [str((max(s0,abs(lo))+lo)/2),None if s1 is None else str((s1+hi)/2)]
    return dict(incident_J=directed(n0,n1),outgoing_J=directed(-n1,-n0),
                feasible_net_J=list(map(str,(n0,n1))),
                incident_upper_unresolved=s1 is None,
                mode_covariance_identified=False,physical_admission=False,
                exact_for_supplied_rational_moments=True)


def paired_response_margin(case):
    """Shared multiplicative model scale and independently bounded
    *difference* error, not two independent source maxima.
    P0/P1 represent like-for-like useful or transfer WORK (J).
    A transfer-only comparison does not establish useful receiving.
    """
    if not case.get("paired_frame_receipt"):raise ValueError("unpaid paired frame")
    p0,p1=map(rational,(case["baseline_model_J"],case["candidate_model_J"]))
    if min(p0,p1)<0:raise ValueError("nonnegative work model")
    a=interval(case["common_scale"]);e=interval(case["differential_error_J"])
    c=interval(case["incremental_cost_J"]);target=rational(case["target_J"])
    if min(a[0],c[0],target)<0:raise ValueError("nonnegative scale/cost/target")
    d=p1-p0
    lo,hi=product((d,d),a)
    bounds=(lo+e[0]-c[1],hi+e[1]-c[0])
    # Symmetric independent relative error diagnostic only: if both
    # arm errors <= epsilon*p_j, their difference <= epsilon*(p0+p1).
    # Strict positive target requires epsilon below this value when >0.
    budget=lo-c[1]-target
    return dict(incremental_J=list(map(str,bounds)),
                sufficient_symmetric_difference_error_radius_J=str(budget) if budget>=0 else None,
                sufficient_relative_each_arm_error_radius=str(budget/(p0+p1)) if budget>=0 and p0+p1>0 else None,
                conditional_status="CONDITIONAL_ABOVE_TARGET" if bounds[0]>target else
                "CONDITIONAL_EXCLUDED" if bounds[1]<=target else "UNKNOWN",
                physical_admission=False,exact_for_supplied_rational_bounds=True)



def restored_boundary_margin(case):
    """Direct whole-cycle evidence route, without identifying L,R,C separately.

    Natural work is SIGNED on the complete independent source boundary;
    outgoing natural flux is already subtracted there. Other energy inputs
    must be in the controller ledger, not silently counted as natural.
    A measured candidate need not reconstruct directional covariance or
    the adaptive upper envelope. The comparison still needs a justified
    best-passive bound and full-state restoration, not scalar return.
    All supplied intervals are conditional rational evidence, not
    authenticated here. An exclusion is for the supplied scope only.
    """
    for key in ("matched_forcing_receipt","common_boundary_receipt",
                "complete_work_partition_receipt","full_state_restoration_receipt"):
        if not case.get(key):raise ValueError("unpaid "+key)
    def minus(a,b):return a[0]-b[1],a[1]-b[0]
    def plus(a,b):return a[0]+b[0],a[1]+b[1]
    def meet(a,b):
        c=max(a[0],b[0]),min(a[1],b[1])
        if c[0]>c[1]:raise ValueError("incompatible whole-cycle work intervals")
        return c
    def nonnegative(x):
        a=interval(x)
        if a[0]<0:raise ValueError("negative loss or useful output")
        return a
    a=case["candidate"]
    if interval(a["storage_change_J"])!=(Q(0),Q(0)):raise ValueError("not restored energy")
    natural=interval(a["signed_natural_J"]);delivered=interval(a["delivered_controller_J"])
    useful=nonnegative(a["useful_J"]);loss=nonnegative(a["nonuseful_J"])
    extra=nonnegative(a["additional_external_cost_J"])
    charged=interval(a["total_external_charge_J"])
    # Independently metered quantities must agree with the original
    # restored first-law and external-charge partitions.
    useful=meet(useful,minus(plus(natural,delivered),loss))
    charged=meet(charged,plus(delivered,extra))
    net=meet(minus(useful,charged),minus(minus(natural,loss),extra))
    base=case.get("best_passive_net_J")
    inc=None if base is None else minus(net,interval(base))
    if base is not None and not case.get("best_passive_scope_receipt"):
        raise ValueError("unpaid best passive comparison")
    absolute_target=rational(case.get("absolute_target_J",0))
    incremental_target=rational(case.get("incremental_target_J",0))
    if min(absolute_target,incremental_target)<0:raise ValueError("negative target")
    excluded=net[1]<=absolute_target or (inc is not None and inc[1]<=incremental_target)
    positive=inc is not None and net[0]>absolute_target and inc[0]>incremental_target
    return dict(absolute_J=list(map(str,net)),
                incremental_J=None if inc is None else list(map(str,inc)),
                consistent_useful_J=list(map(str,useful)),
                consistent_total_charge_J=list(map(str,charged)),
                conditional_status="CONDITIONAL_ABOVE_TARGETS" if positive else
                    "CONDITIONAL_EXCLUDED" if excluded else "UNKNOWN",
                best_passive_unresolved=base is None,
                physical_admission=False,restoration_certified=False,
                exact_for_supplied_rational_intervals=True)



def fixed_source_history_cap(case):
    """Whole arbitrary-current bound from master fixed-source square.

    Each row is a duration and independently enclosed Thevenin emf
    and strictly positive resistance over that whole bin, independent
    of chosen current/control. Valid for signed arbitrary current,
    including active switching. No source dynamics changed. If source
    return, other input, or support is unresolved, this is not a
    whole-system physical verdict. Fractions, exact decimal strings.
    """
    for key in ("fixed_source_law_receipt","time_support_receipt"):
        if not case.get(key):raise ValueError("unpaid "+key)
    if not case["fixed_source_history"]:raise ValueError("empty source history")
    upper=Q(0);seconds=Q(0)
    for row in case["fixed_source_history"]:
        dt=rational(row["duration_s"]);v=interval(row["open_voltage_V"])
        r=interval(row["source_resistance_ohm"])
        if dt<=0 or r[0]<=0:raise ValueError("positive duration/resistance")
        seconds+=dt;upper+=dt*max(abs(v[0]),abs(v[1]))**2/(4*r[0])
    h=rational(case["required_natural_J"])
    if h<0:raise ValueError("nonnegative target")
    return dict(available_work_upper_J=str(upper),duration_s=str(seconds),
                mean_available_power_upper_W=str(upper/seconds),
                required_natural_J=str(h),conditional_excluded=h>upper,
                conditional_strict_target_excluded=h>=upper,
                physical_admission=False,restoration_certified=False,
                exact_for_supplied_rational_bounds=True)


def exclusive_output_screen(case):
    """One-sided absolute net exclusion without full state reconstruction.

    Only when the independently bounded output port exhausts useful
    output for the declared candidate class and the charged driver is
    an unavoidable lower bound on TOTAL net external charges (after
    any valid recovery credit). Unknown upper/lower stays unknown.
    This is necessary even before a restoration or source-attribution
    proof; a passed screen never promotes physical feasibility.
    """
    for key in ("common_work_window_receipt","exclusive_output_scope_receipt","complete_charge_floor_receipt"):
        if not case.get(key):raise ValueError("unpaid "+key)
    u=case["useful_upper_J"];c=case["charged_lower_J"]
    u=None if u is None else rational(u);c=None if c is None else rational(c)
    h=rational(case.get("strict_net_target_J",0))
    if (u is not None and u<0) or h<0:raise ValueError("nonnegative output/target")
    cap=None if u is None or c is None else u-c
    return dict(net_upper_J=None if cap is None else str(cap),
                conditional_status="CONDITIONAL_EXCLUDED" if cap is not None and cap<=h else "UNKNOWN",
                physical_admission=False,restoration_certified=False,
                exact_for_supplied_rational_bounds=True)



def innovation_work_cap(case):
    """Expected natural work for additive, conditionally centered impulses.

    p is canonical momentum, U=p^T M^{-1}p/2. At each impulse,
    p -> p+xi, with M and p measurable before the impulse and M
    unchanged during it. E[xi | history]=0; conditional covariance
    and inverse storage metric are bounded ABOVE in PSD order by
    the supplied rational matrices on every admitted history.
    Hence E[delta U | history] <= tr(Minv_upper Cov_upper)/2.

    This is NOT a pathwise bound, a colored/coherent forcing bound,
    or a physical assertion that lightning obeys these assumptions.
    Costs of changing M outside the kick stay in the controller ledger.
    For a restored cycle with no other source, expected net useful
    work is no greater than the summed expected natural injection,
    less independently justified nonnegative loss/cost floors.
    """
    for key in ("conditional_innovation_receipt","energy_frame_receipt",
                "complete_source_support_receipt","expected_restoration_scope_receipt"):
        if not case.get(key):raise ValueError("unpaid "+key)
    upper=Q(0);details=[]
    if not case["innovation_history"]:raise ValueError("empty innovation support")
    for row in case["innovation_history"]:
        count=row["count"]
        if type(count)!=int or count<=0:raise ValueError("positive integer kick count")
        G=matrix(row["inverse_storage_upper"]);S=matrix(row["covariance_upper"])
        if len(G)!=len(S):raise ValueError("different momentum frames")
        cg,cs=ldl_psd(G),ldl_psd(S)
        trace=sum((G[i][j]*S[j][i] for i in range(len(G)) for j in range(len(G))),Q(0))
        if trace<0:raise ValueError("invalid PSD pairing")
        bound=count*trace/2;upper+=bound
        details.append(dict(count=count,expected_injection_upper_J=str(bound),
            inverse_storage_certificate=cg,covariance_certificate=cs))
    floor=rational(case.get("expected_loss_and_extra_charge_floor_J",0))
    target=rational(case.get("expected_net_target_J",0))
    if min(floor,target)<0:raise ValueError("nonnegative floor and target")
    cap=upper-floor
    return dict(expected_natural_work_upper_J=str(upper),expected_net_upper_J=str(cap),
        conditional_expected_strict_target_excluded=cap<=target,
        scope="CONDITIONAL_EXPECTATION_NOT_PATHWISE",details=details,
        physical_admission=False,restoration_certified=False,
        exact_for_supplied_rational_upper_matrices=True)


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--selftest",action="store_true");p.add_argument("--input",type=Path);p.add_argument("--out",type=Path);a=p.parse_args()
    if a.selftest:selftest()
    else:
        if not a.input or not a.out:p.error("input and out")
        case=json.loads(a.input.read_text())
        r=(innovation_work_cap(case) if "innovation_history" in case else
           fixed_source_history_cap(case) if "fixed_source_history" in case else
           exclusive_output_screen(case) if "exclusive_output_scope_receipt" in case else
           restored_boundary_margin(case) if "matched_forcing_receipt" in case and "candidate" in case and "signed_natural_J" in case["candidate"] else
           wave_flux_fibre(case) if "signed_net_J" in case else
           paired_response_margin(case) if "differential_error_J" in case else
           whole_funding(case) if "independent_boundaries" in case else
           inventory_separation(case) if "inventory_map" in case else
           restored_leakage_bound(case) if "common_incident_J" in case else dual_bound(case));tmp=a.out.with_suffix(".tmp")
        tmp.write_text(json.dumps(r,indent=2)+"\n");tmp.replace(a.out)
