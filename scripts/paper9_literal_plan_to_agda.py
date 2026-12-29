#!/usr/bin/env python3
"""Offline finite Agda proof-input generator for the literal plan checker.
No production arithmetic or native proof acceptance is claimed.
Read a bounded independently verified original receipt and canonical trace.
Construct a second fixed-address plan, not a log of a runtime session.
"""
import argparse
from pathlib import Path
import paper9_native_receipt_to_agda as bridge
from paper9_gmp_trace_to_lean import leaf

def factors(n):
    n=abs(n)
    if n==0: raise ValueError("zero factor")
    result={}
    p=2
    while p*p<=n:
        while n%p==0:
            result[p]=result.get(p,0)+1;n//=p
        p+=1
    if n>1: result[n]=1
    return result

def vec(items):
    return "("+" V.∷ ".join([*map(str,items),"V.[]"])+")"

def z(x): return "(I.+ "+str(x)+")" if x>=0 else "(I.- (I.+ "+str(-x)+"))"

def render(doc,module):
    n=doc["n"]
    if not 1<=n<=256: raise ValueError("bounded proof fixture: cutoff 1..256")
    if not module.isidentifier(): raise ValueError("module identifier")
    fs=[(factors(leaf(i)[0]),factors(leaf(i)[1])) for i in range(n)]
    bases=sorted({p for pq in fs for f in pq for p in f})
    def plan(a,b,stable):
        if b-a==1:
            p,q=fs[a]
            return f"(P.at {a} "+vec(f"(G.gauge {q.get(k,0)} {p.get(k,0)})" for k in bases)+")"
        if stable:
            # Fixed-address power-of-two split, deliberately smaller tiles
            # than production to exercise distinct associations on fixtures.
            size=1<<((b-a-1).bit_length()-1)
            while a%size: size//=2
            m=a+size
        else: m=(a+b)//2
        return f"(P.fork {plan(a,m,stable)} {plan(m,b,stable)})"
    x=[int(doc[k],16) for k in ("p","q","t")]
    literal=f"S.node {z(x[0])} {z(x[1])} (I.+ 1) {z(x[2])}"
    return f"""module {module} where

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (just)
import Data.Vec.Base as V
import Data.Integer as I
import DASHI.Foundations.Paper9StablePrefixGaugeExact as G
import DASHI.Foundations.Paper9LiteralPrefixPlanExact as L
import DASHI.Foundations.Paper9StablePrefixTreeExact as T
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as LScale
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S

module P = L.Literal {vec(p-1 for p in bases)}

canonical alternate : P.Plan
canonical = {plan(0,n,False)}
alternate = {plan(0,n,True)}

literalRoot : S.SplitNode
literalRoot = {literal}

sameOccurrences : T.leaves (P.tree canonical) ≡ T.leaves (P.tree alternate)
sameOccurrences = refl

canonicalAddresses : T.leaves (P.indexTree canonical) ≡ P.ordered {n}
canonicalAddresses = refl

alternateAddresses : T.leaves (P.indexTree alternate) ≡ P.ordered {n}
alternateAddresses = refl

canonicalAccepted : P.read canonical ≡ just literalRoot
canonicalAccepted = refl

alternateAccepted : P.read alternate ≡ just literalRoot
alternateAccepted = refl

transport : literalRoot ≡ literalRoot
transport = P.readSame canonical alternate literalRoot literalRoot
  sameOccurrences canonicalAccepted alternateAccepted

canonicalOriginal : CH.sourcePrefix {n} ≡
  LScale.scale (I.+ (P.removedFactor (P.tree canonical))) literalRoot
canonicalOriginal with P.acceptedValue canonical literalRoot canonicalAccepted
... | a , ax = trans (P.literalReopening canonical {n} a canonicalAddresses)
  (cong (LScale.scale (I.+ (P.removedFactor (P.tree canonical)))) ax)
"""

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt",type=Path);ap.add_argument("trace",type=Path)
    ap.add_argument("output",type=Path);ap.add_argument("--module",default="Paper9LiteralPrefixPlanFixture")
    a=ap.parse_args()
    doc=bridge.parse_native(a.receipt.read_text(),a.trace)
    a.output.write_text(render(doc,a.module))
    print("Literal Agda proof input written; kernel acceptance not run.",flush=True)
if __name__=="__main__":main()
