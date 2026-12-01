#!/usr/bin/env python3
"""Independent integer replay of the original GMP receipt; optionally emit Lean source.

The replay does not certify the analytic Chudnovsky identity. The generated
Lean theorem uses the original literal prefix and the companion's floorFromRaw.
No kernel or compiler is invoked here.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

A, B, C = 13591409, 545140134, 640320**3

def require(ok, name):
    if not ok:
        raise ValueError(name)

def atom(n):
    p = -24*(2*n-1)*(6*n-5)*(6*n-1) if n else 1
    q = C*n**3 if n else 1
    return p, q, p*(A+B*n)

def split(a,b):
    if a==b:
        return 1,1,0
    if b-a==1:
        return atom(a)
    m=(a+b)//2
    p,q,t=split(a,m)
    P,Q,T=split(m,b)
    return p*P,q*Q,t*Q+p*T

def replay(doc):
    """Authenticate the original literal series by independent full split."""
    return _replay_window(doc, None)


def replay_trace(doc, path):
    """Authenticate the original literal series by exact postorder witnesses."""
    return _replay_window(doc, path)


def _replay_window(doc, trace_path):
    require(doc["schema"]=="paper9-gmp-window-v1","schema")
    require(doc["mode"] in ("plain","cross"),"mode")
    d,n,bits=map(doc.__getitem__,("digits","n","bits"))
    require(all(type(v) is int for v in (d,n,bits)) and d>=0 and n>=1 and bits>=1,"indices")
    get=lambda k:int(doc[k],16)
    p,q,t=(get(k) for k in ("p","q","t"))
    if trace_path is None:
        P,Q,T=split(0,n)
        require(q>0 and Q>0 and p*Q==P*q and t*Q==T*q,"literal prefix ratio")
    else:
        from paper9_gmp_trace_to_lean import read_trace
        root, adjacent, _ = read_trace(trace_path, n, emit=False)
        require(root == (p,q,t), "trace prefix coordinates")
        require(adjacent == (p*atom(n)[0], get("next_q"), get("next_t")), "trace adjacent coordinates")
        require(q>0,"positive trace denominator")
    a,b,c=atom(n)
    nt,nq=t*b+p*c,q*b
    require(nt==get("next_t") and nq==get("next_q"),"adjacent step")
    require(t>0 and nt>0,"positive prefixes")
    r,s=get("root"),get("scale")
    require(s==1<<bits and r>=0 and r*r<=10005*s*s<(r+1)**2,"sqrt witness")
    lo,ld,hi,hd=t,q,nt,nq
    if hi*ld<lo*hd:
        lo,ld,hi,hd=hi,hd,lo,ld
    ln,lq,un,uq=426880*r*hd,s*hi,426880*(r+1)*ld,s*lo
    require((ln,lq,un,uq)==tuple(get(k) for k in
        ("lower_num","lower_den","upper_num","upper_den")),"window corners")
    x=get("floor")
    scale=10**d
    lower=scale*ln-x*lq
    upper=(x+1)*uq-scale*un
    require(ln*uq<=un*lq and 0<=lower<lq and upper>0,"floor residual")
    require(lower==get("lower_residual") and upper==get("upper_residual"),"literal residuals")
    require(hashlib.sha256(str(x).encode()).hexdigest()==doc["sha256"],"digit digest")
    return n,r,s,d,x

def lean_source(n,r,s,d,x):
    # Deliberately use kernel decision proofs, not a native or external
    # assertion. Large receipts may exceed the local reduction budget.
    return f"""import Integration.Paper9GMPWindowAcceptance

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Integration.Paper9GMPWindowAcceptance

theorem receiptFloor : ⌊(10:ℝ)^{d}*Real.pi⌋ = ({x}:ℤ) :=
  floorFromRaw {n} {r} {s} {d} ({x}:ℤ)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms receiptFloor
"""


def agda_source(doc, module="Paper9LocalAdaptiveReceipt"):
    """Emit proof inputs for the original Bishop same-real consumer.
    Native decisions must elaborate; Python replay is not proof authority.
    The checked positive adjacent sums may use different normalizations.
    """
    import re
    require(re.fullmatch(r"[A-Z][A-Za-z0-9_]*", module) is not None, "Agda module name")
    return agda_source_from_coordinates(doc, module, replay(doc))


def agda_source_from_coordinates(doc, module, values):
    """Render proof inputs only. The emitted native decisions must check them.

    Callers authenticate the source separately before invoking this renderer.
    It is not an admission API; the returned text carries no proof status.
    """
    import re
    require(re.fullmatch(r"[A-Z][A-Za-z0-9_]*", module) is not None, "Agda module name")
    n,r,s,d,x=values
    get=lambda k:int(doc[k],16)
    t,q,nt,nq=(get(k) for k in ("t","q","next_t","next_q"))
    bits=doc["bits"]
    require(x>=0,"nonnegative decimal bucket")
    return f"""module {module} where

open import Agda.Builtin.Nat using (Nat; suc; _*_)
open import Data.Nat.Base using (_^_)
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable.Core using (from-yes)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as Adapt
import DASHI.Moonshine.CM163BishopHecke41AdaptiveGMPAcceptanceExact as Accept

-- Original backend prefix coordinates; different common factors allowed.
index bits sp r : Nat
index = {n-1}
bits = {bits}
sp = {s-1}
r = {r}

left right : CH.PositiveSum
left = CH.positiveSum {t-1} {q-1}
right = CH.positiveSum {nt-1} {nq-1}

decimalScale : Q.ℚᵘ
decimalScale = Z.+_ (10 ^ {d}) Q./ 1

digit : Z.ℤ
digit = Z.+_ {x}

prefixLeft : Adapt.SamePrefix left (W.v index)
prefixLeft = record {{ cross = from-yes
  ((CH.num left * CH.den (W.v index)) NP.≟ (CH.num (W.v index) * CH.den left)) }}
prefixRight : Adapt.SamePrefix right (W.v (suc index))
prefixRight = record {{ cross = from-yes
  ((CH.num right * CH.den (W.v (suc index))) NP.≟ (CH.num (W.v (suc index)) * CH.den right)) }}

receiptFloor : Accept.G.Decimal.Bucket decimalScale digit
receiptFloor = Accept.bucket index bits sp r left right decimalScale digit
  (from-yes (Adapt.scale bits NP.≟ suc sp))
  (from-yes ((r * r) NP.≤? Adapt.target bits))
  (from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r)))
  prefixLeft prefixRight
  (from-yes (Q.0ℚᵘ QP.<? decimalScale))
  (from-yes ((digit Q./ 1) QP.≤?
    (decimalScale Q.* CH.lower
      (Accept.G.receiptWindow sp r (Adapt.lowBackend left right) (Adapt.highBackend left right)))))
  (from-yes ((decimalScale Q.* CH.upper
      (Accept.G.receiptWindow sp r (Adapt.lowBackend left right) (Adapt.highBackend left right))) QP.<?
      (Z._+_ digit (Z.+_ 1) Q./ 1)))
"""

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt",type=Path)
    ap.add_argument("--emit-lean",type=Path)
    ap.add_argument("--emit-agda",type=Path,help="emit original Bishop adaptive decimal proof input")
    args=ap.parse_args()
    doc=json.loads(args.receipt.read_text())
    values=replay(doc)
    if args.emit_lean:
        args.emit_lean.write_text(lean_source(*values))
    if args.emit_agda:
        args.emit_agda.write_text(agda_source(doc,args.emit_agda.stem),encoding="utf-8")
    print("integer receipt replay PASS; analytic/kernel acceptance not run")

if __name__=="__main__":
    main()
