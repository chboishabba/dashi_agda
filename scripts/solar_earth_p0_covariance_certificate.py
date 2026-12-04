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
    print("5 exact covariance controls PASS")
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--selftest",action="store_true");p.add_argument("--input",type=Path);p.add_argument("--out",type=Path);a=p.parse_args()
    if a.selftest:selftest()
    else:
        if not a.input or not a.out:p.error("input and out")
        r=dual_bound(json.loads(a.input.read_text()));tmp=a.out.with_suffix(".tmp")
        tmp.write_text(json.dumps(r,indent=2)+"\n");tmp.replace(a.out)
