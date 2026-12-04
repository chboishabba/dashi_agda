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
    print("7 exact covariance/leakage/inventory controls PASS")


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


if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--selftest",action="store_true");p.add_argument("--input",type=Path);p.add_argument("--out",type=Path);a=p.parse_args()
    if a.selftest:selftest()
    else:
        if not a.input or not a.out:p.error("input and out")
        case=json.loads(a.input.read_text())
        r=(inventory_separation(case) if "inventory_map" in case else
           restored_leakage_bound(case) if "common_incident_J" in case else dual_bound(case));tmp=a.out.with_suffix(".tmp")
        tmp.write_text(json.dumps(r,indent=2)+"\n");tmp.replace(a.out)
