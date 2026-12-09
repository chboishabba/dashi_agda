"""DASHI EP1 reference proof emitter; no Lean acceptance claim.
EP DOI 10.1090/MCOM/3691; reuse original grh_ep_interval scheduler.
The output is a closed Lean theorem candidate, never a kernel receipt.
"""
from fractions import Fraction as F
import argparse
import json
from pathlib import Path
from grh_ep_interval import (
    IntervalBound, SOURCE, TERMS, certify, verify, log_bounds,
    root_upper, phi_bounds, error_upper, PartitionBound, partition_points,
)


def real(x):
    x = F(x)
    return f"(({x.numerator}:ℝ)/{x.denominator})"


def read_receipt(obj):
    keys = {"source", "q", "a", "lo", "hi", "pieces", "lower", "count"}
    if type(obj) is not dict or set(obj) not in (keys, keys | {"points"}):
        raise ValueError("receipt fields")
    for k in keys - {"source", "lower"}:
        if type(obj[k]) is not int:
            raise ValueError("noninteger field")
    v = obj["lower"]
    if type(v) is not list or len(v) != 2 or any(type(t) is not int for t in v) or v[1] <= 0:
        raise ValueError("rational margin")
    if F(*v).as_integer_ratio() != tuple(v):
        raise ValueError("noncanonical rational margin")
    fields = {**obj, "lower": F(*v)}
    if "points" in obj:
        if type(obj["points"]) is not list or any(type(x) is not int for x in obj["points"]):
            raise ValueError("partition points")
        fields["points"] = tuple(obj["points"])
        rec = PartitionBound(**fields)
    else:
        rec = IntervalBound(**fields)
    if rec.source != SOURCE or not verify(rec, rec.q, rec.a, rec.lo, rec.hi):
        raise ValueError("receipt replay mismatch")
    return rec


def emit(rec, q, a, lo, hi):
    if not verify(rec, q, a, lo, hi):
        raise ValueError("receipt replay mismatch")
    a = rec.a
    n = rec.pieces
    k = rec.count
    header = [
        "import GRHEPAlpogeUnconditionalExact",
        "noncomputable section",
        "namespace Dashi.EPReceipt",
        "open Dashi.GRHEPIntervalAcquisitionExact",
        "open Dashi.GRHEPAlpogeUnconditionalExact",
        "open Dashi.GRHDirichletWeightedPrimeExact",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 4000000",
        "-- Generated candidate; audit with the pinned Lean environment.",
    ]
    goal = f"theorem receipt_count : {k} ≤ publicCount {q} {a} {hi}-publicCount {q} {a} {lo} := by"
    tail = ["#print axioms receipt_count", "end Dashi.EPReceipt", ""]
    if k == 0:
        return "\n".join(header + [goal, "  exact Nat.zero_le _"] + tail)
    points = partition_points(rec)
    caps = {F(x): log_bounds(x) for x in [q, *points]}
    for x in (lo, hi):
        L = caps[F(x)][1]
        caps[L] = log_bounds(L)
    names = {x: f"log_{i}" for i,x in enumerate(caps)}
    for x, (l,L) in caps.items():
        shift = x.numerator.bit_length()-x.denominator.bit_length()
        if x < 2**shift:
            shift -= 1
        y = x/2**shift
        if not (1 <= y < 2 and x == 2**shift*y):
            raise ArithmeticError("invalid dyadic reduction")
        header += [
            f"private theorem {names[x]} : {real(l)} ≤ Real.log {real(x)} ∧ Real.log {real(x)} ≤ {real(L)} := by",
            f"  have h := dyadic_log_enclosure {TERMS} {shift} (x:={real(x)}) (y:={real(y)}) (by norm_num) (by norm_num) (by norm_num)",
            "  constructor",
            "  · refine le_trans ?_ h.1",
            "    norm_num [logOddSum, logOddTail, Finset.sum_range_succ]",
            "  · refine le_trans h.2 ?_",
            "    norm_num [logOddSum, logOddTail, Finset.sum_range_succ]",
        ]
    pl,pu = phi_bounds(q)
    Q = caps[F(q)][1]
    def endpoint(x):
        l,L = caps[F(x)]
        return l,L,caps[L][1],root_upper(x),root_upper(x,True)
    e0,e1 = endpoint(lo),endpoint(hi)
    main = sum((F(v-u,pu)/caps[F(v)][1] for u,v in zip(points,points[1:])),F(0))
    if main-error_upper(q,lo)-error_upper(q,hi) != rec.lower:
        raise ArithmeticError("partition margin mismatch")
    def piecewise(values):
        return "".join(f"if j = {i} then {real(v)} else " for i,v in enumerate(values[:-1]))+real(values[-1])
    header += [
        "private def p (j : ℕ) : ℝ := "+piecewise(points),
        "private def logs (j : ℕ) : ℝ := "+piecewise([caps[F(x)][1] for x in points]),
        "private theorem p_mono : Monotone p := by",
        "  apply monotone_nat_of_le_succ",
        "  intro j",
        f"  by_cases h : j < {n}",
        "  · interval_cases j <;> norm_num [p]",
        "  · have H : "+ " ∧ ".join(f"j ≠ {i} ∧ j+1 ≠ {i}" for i in range(n))+" := by omega",
        "    simp_all [p]",
        "private theorem logs_upper (j : ℕ) : Real.log (p j) ≤ logs j := by",
        f"  by_cases h : j < {n}",
        "  · interval_cases j",
    ]
    for x in points[:-1]:
        header.append(f"    · simpa [p, logs] using {names[F(x)]}.2")
    header += [
        "  · have H : "+" ∧ ".join(f"j ≠ {i}" for i in range(n))+" := by omega",
        f"    simpa [p, logs, H] using {names[F(hi)]}.2",
        goal,
    ]
    if pl == pu:
        header += [
            f"  have hphi : Nat.totient {q} = {pl} := by decide",
            f"  have hpl : {real(pl)} ≤ (Nat.totient {q}:ℝ) := by rw [hphi]; norm_num",
            f"  have hpu : (Nat.totient {q}:ℝ) ≤ {real(pu)} := by rw [hphi]; norm_num",
        ]
    else:
        header += [
            f"  have hphi := totient_coarse_caps (q:={q}) (by decide)",
            f"  have hpl : {real(pl)} ≤ (Nat.totient {q}:ℝ) := by simpa using hphi.1",
            f"  have hpu : (Nat.totient {q}:ℝ) ≤ {real(pu)} := by simpa using hphi.2",
        ]
    params = [("phiL",pl),("phiU",pu),("Q",Q)]
    for i,ep in enumerate((e0,e1)):
        params.extend((key+str(i),value) for key,value in zip(("l","L","V","X","Y"),ep))
    args = " ".join(f"({name}:={real(value)})" for name,value in params)
    header += [
        f"  refine unconditional_enclosed_interval_count (q:={q}) (a:={a}) (lo:={lo}) (hi:={hi}) (k:={k}) (by decide) (by decide) (by decide) (by decide) p logs {n}",
        "    p_mono (by norm_num [p]) (by norm_num [p]) logs_upper",
        f"    {args}",
        f"    (by norm_num) hpl hpu (by simpa using {names[F(q)]}.2)",
    ]
    for x,ep in ((lo,e0),(hi,e1)):
        header += [
            f"    (by norm_num) (by simpa using {names[F(x)]}.1) (by simpa using {names[F(x)]}.2)",
            f"    {names[ep[1]]}.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
        ]
    header += [
        "    (Or.inr (by",
        "      norm_num [rectangleSum, endpointUpper, p, logs, Finset.sum_range_succ]))",
    ]
    return "\n".join(header+tail)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("output", type=Path)
    for field in ("q","a","lo","hi"):
        ap.add_argument("--"+field,type=int,required=True)
    args = ap.parse_args()
    rec = read_receipt(json.loads(args.receipt.read_text()))
    body = emit(rec,args.q,args.a,args.lo,args.hi)
    with args.output.open("x") as f:
        f.write(body)
    print("SOURCE CANDIDATE ONLY:",args.output)


if __name__ == "__main__":
    main()
