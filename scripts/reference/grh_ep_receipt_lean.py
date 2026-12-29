"""DASHI EP1/EP3 reference proof emitter; no Lean acceptance claim.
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
    import grh_ep_weighted_interval as weighted
    if type(obj) is dict and obj.get("source")==weighted.SOURCE:
        return read_weighted_receipt(obj)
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
    import grh_ep_weighted_interval as weighted
    if type(rec) is weighted.WeightedIntervalBound:
        return emit_weighted(rec,q,a,lo,hi)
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
    names = log_proofs(header,caps)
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


def log_proofs(header,caps):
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
    return names


def read_weighted_receipt(obj):
    import grh_ep_weighted_interval as weighted
    keys = {"source", "q", "a", "lo", "hi", "weighted_lower", "power_budget", "lower", "count"}
    rational = {"weighted_lower", "power_budget", "lower"}
    if type(obj) is not dict or set(obj) != keys or obj["source"] != weighted.SOURCE:
        raise ValueError("weighted receipt fields")
    if any(type(obj[k]) is not int for k in keys-{"source"}-rational):
        raise ValueError("noninteger weighted field")
    fields = dict(obj)
    for k in rational:
        v = obj[k]
        if type(v) is not list or len(v) != 2 or any(type(t) is not int for t in v) or v[1] <= 0:
            raise ValueError("weighted rational field")
        if F(*v).as_integer_ratio() != tuple(v):
            raise ValueError("noncanonical weighted rational")
        fields[k] = F(*v)
    rec = weighted.WeightedIntervalBound(**fields)
    if not weighted.verify(rec,rec.q,rec.a,rec.lo,rec.hi):
        raise ValueError("weighted receipt replay mismatch")
    return rec


def emit_weighted(rec, q, a, lo, hi):
    import grh_ep_weighted_interval as weighted
    if type(rec) is not weighted.WeightedIntervalBound or not weighted.verify(rec,q,a,lo,hi):
        raise ValueError("weighted receipt replay mismatch")
    a,k = rec.a,rec.count
    header = [
        "import GRHEPAlpogeUnconditionalExact",
        "noncomputable section",
        "namespace Dashi.EPReceipt",
        "open Dashi.GRHEPIntervalAcquisitionExact",
        "open Dashi.GRHEPAlpogeUnconditionalExact",
        "open Dashi.GRHDirichletWeightedPrimeExact",
        "open Dashi.GRHEPWeightedIntervalExact Dashi.GRHEPLocalPowerBudgetExact",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 4000000",
        "-- EP3 generated candidate; audit with the pinned Lean environment.",
    ]
    goal = f"theorem receipt_count : {k} ≤ publicCount {q} {a} {hi}-publicCount {q} {a} {lo} := by"
    tail = ["#print axioms receipt_count", "end Dashi.EPReceipt", ""]
    if k == 0:
        return "\n".join(header+[goal,"  exact Nat.zero_le _"]+tail)
    caps = {F(x):log_bounds(x) for x in (q,lo,hi)}
    Q = caps[F(q)][1]
    caps[Q] = log_bounds(Q)
    names = log_proofs(header,caps)
    pl,pu = phi_bounds(q)
    V,Xq = caps[Q][1],root_upper(q)
    l0,L0 = caps[F(lo)]
    l1,L1 = caps[F(hi)]
    X0,X1 = root_upper(lo),root_upper(hi)
    cutoff = hi.bit_length()-1
    roots = [[weighted.iroot(x,j) for j in range(2,cutoff+1)] for x in (lo,hi)]
    if any(not r**j<=x<(r+1)**j for x,rs in zip((lo,hi),roots) for j,r in enumerate(rs,2)):
        raise ArithmeticError("root bracket replay mismatch")
    budget = sum((F(h-l,j) for j,(l,h) in enumerate(zip(*roots),2)),F(0))
    w = F(hi-lo,pu)-weighted.weighted_error_upper(q,lo)-weighted.weighted_error_upper(q,hi)
    if (w,budget,w/(L1 if w>=0 else l1)-budget)!=(rec.weighted_lower,rec.power_budget,rec.lower):
        raise ArithmeticError("weighted rational replay mismatch")
    for name,rs in zip(("rl","rh"),roots):
        header.append(f"private def {name} : ℕ → ℕ")
        header.extend(f"  | {j} => {r}" for j,r in enumerate(rs,2))
        header.append("  | _ => 1")
    header += [
        f"private theorem hlog : Nat.log 2 {hi} = {cutoff} := by",
        "  exact Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)",
        f"private theorem roots_ok : ∀ j ∈ Finset.Icc 2 (Nat.log 2 {hi}), RootBracket {lo} j (rl j) ∧ RootBracket {hi} j (rh j) := by",
        "  intro j hj",
        "  rw [hlog] at hj",
        "  obtain ⟨hj0,hj1⟩ := Finset.mem_Icc.mp hj",
        "  interval_cases j <;> norm_num [RootBracket, rl, rh]",
        goal,
        f"  letI : NeZero {q} := ⟨by decide⟩",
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
    params = [("phiL",pl),("phiU",pu),("Q",Q),("V",V),("Xq",Xq),
              ("l0",l0),("L0",L0),("X0",X0),("l1",l1),("L1",L1),("X1",X1)]
    args = " ".join(f"({name}:={real(value)})" for name,value in params)
    header += [
        f"  have hqlog : (1:ℝ) ≤ Real.log ({q}:ℝ) := le_trans (by norm_num : 1≤{real(caps[F(q)][0])}) (by simpa using {names[F(q)]}.1)",
        f"  refine unconditional_weighted_enclosed_interval_count (q:={q}) (a:={a}) (lo:={lo}) (hi:={hi}) (k:={k}) (by decide) (by decide) (by decide) (by decide) rl rh roots_ok",
        f"    {args}",
        f"    (by norm_num) hpl hpu hqlog (by simpa using {names[F(q)]}.2)",
        f"    {names[Q]}.2 (by norm_num) (by norm_num)",
    ]
    for x in (lo,hi):
        header.append(f"    (by norm_num) (by simpa using {names[F(x)]}.1) (by simpa using {names[F(x)]}.2) (by norm_num) (by norm_num)")
    header += [
        "    (Or.inr (by",
        "      norm_num [weightedR1Upper, weightedErrorUpper, powerBudget_range, hlog, Finset.sum_range_succ, rl, rh]))",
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
