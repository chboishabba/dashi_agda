#!/usr/bin/env python3
"""Emit exact Agda source certificates for every admitted native root order.

Uses the original prime and factor-cover proof owners. Python emits numeric
witnesses; Agda must verify them. No trusted Boolean or new field axiom.
"""
import argparse
import json
from math import isqrt

MAX_N=1<<20
FIELDS={
    998244353:(3,"Original.Lane0.prime"),
    1004535809:(3,"Original.Lane1.prime"),
    1811939329:(13,"Extra.P1811939329.prime"),
    2013265921:(31,"Extra.P2013265921.prime"),
    483729409:(23,"Extra.P483729409.prime"),
    1088391169:(11,"Extra.P1088391169.prime"),
}
PRIMES={2,3,5,7,17,479}
MODULE="DASHI.Foundations.Paper9SPVNTTGeneratedRootExact"

def factors(n):
    result=[]
    for d in range(2,isqrt(n)+1):
        while n%d==0:
            result.append(d);n//=d
        if n==1:break
    if n>1:result.append(n)
    return result

def orders(p):
    return sorted({k for d in range(1,isqrt(p-1)+1) if (p-1)%d==0
                   for k in (d,(p-1)//d) if k<=MAX_N})

def certificate(p,n,inverse):
    if p not in FIELDS or not isinstance(n,int) or not 1<=n<=MAX_N or (p-1)%n:
        raise ValueError("unsupported field/order")
    g,prime=FIELDS[p]
    fs=factors(n)
    if not set(fs)<=PRIMES:raise ValueError("missing formal factor donor")
    w=pow(g,(p-1)//n,p)
    if inverse:w=pow(w,-1,p)
    values=[(n//q,pow(w,n//q,p)) for q in fs]
    if pow(w,n,p)!=1 or any(v==1 for _,v in values):
        raise ValueError("invalid selected root")
    return {"field":p,"order":n,"inverse":inverse,"root":w,
            "factors":fs,"cofactors":values}

def bits(n):
    return " ∷ ".join("true" if x=="1" else "false" for x in reversed(bin(n)[2:]))+" ∷ []"

def render(p,n,inverse,module=MODULE):
    c=certificate(p,n,inverse);fs=c["factors"];w=c["root"]
    prime=FIELDS[p][1]
    factors_source="Cover.unit"
    for q in reversed(fs):
        factors_source=f"Cover.factor Extra.P{q}.prime ({factors_source})"
    lines=[
        f"module {module} where",
        "",
        "-- Generated numeric witnesses; kernel checking is required.",
        "open import DASHI.Core.Prelude",
        "import DASHI.Foundations.Paper9SPVNTTPrimeLanesExact as Original",
        "import DASHI.Foundations.Paper9SPVNTTExtraPrimeLanesExact as Extra",
        "import DASHI.Foundations.Paper9SPVNTTRootFactorCoverExact as Cover",
        f"module C = Cover.Character {p-2} {prime}",
        "module F = C.F",
        "module N = C.N",
        "root : F.Residue",
        f"root = F.decode {w}",
        f"factorList : Cover.Factors {n}",
        f"factorList = {factors_source}",
        f"full : N.pow root {n} ≡ F.oneR",
        f"full = F.certPow root F.oneR {n} ({bits(n)}) refl refl",
        "excluded : C.CofactorWords factorList root",
    ]
    if not fs:lines.append("excluded m ()")
    for i,(m,v) in enumerate(c["cofactors"]):
        pattern="Cover.head"
        for _ in range(i):pattern=f"Cover.tail ({pattern})"
        lines.append(f"excluded .({m}) ({pattern}) = C.P.excludeWords root {m} (F.decode {v}) ({bits(m)}) refl refl (λ ())")
    lines.extend([
        f"exact : ∀ k → (k ≡ zero → ⊥) → k < {n} → N.pow root k ≡ F.oneR → ⊥",
        f"exact = C.exactOrder {n-1} factorList root full excluded",
        "",
    ])
    return "\n".join(lines)

def catalog():
    return [certificate(p,n,inverse) for p in FIELDS for n in orders(p) for inverse in (False,True)]

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--field",type=int)
    ap.add_argument("--order",type=int)
    ap.add_argument("--inverse",action="store_true")
    ap.add_argument("--catalog",action="store_true")
    args=ap.parse_args()
    if args.catalog:
        print(json.dumps(catalog(),separators=(",",":")))
    else:
        if args.field is None or args.order is None:ap.error("field and order required")
        print(render(args.field,args.order,args.inverse),end="")

if __name__=="__main__":main()
