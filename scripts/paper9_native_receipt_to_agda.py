#!/usr/bin/env python3
"""Bridge the original native-coordinate receipt to existing Agda proof owners.

Integer replay and generated proof source are not kernel acceptance. This is
an offline proof-input adapter, not part of the fastest-pi computation path.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

import check_paper9_gmp_certificate_receipt as original

FIELDS = {"schema": 1, "formal_status": 1, "digits": 1, "cutoff": 1,
          "root_bits": 1, "prefix": 3, "next_prefix": 3, "sqrt": 2,
          "low": 2, "high": 2, "floor": 1, "sha": 1}


FACTORIZED_SCHEMA = "paper9-gmp-factorized-coordinate-v1"
FACTORIZED_FIELDS = {"schema", "formal_status", "digits", "cutoff", "root_bits", "sqrt", "floor", "sha"}

def expand_factorized(text, trace):
    """Offline exact readout of the original coordinates, not a producer
    assertion. The caller still authenticates the original strict window."""
    original.require(trace is not None, "factorized receipt requires compact trace")
    rows = {}
    for line in text.splitlines():
        parts = line.split()
        original.require(len(parts)==2 and parts[0] in FACTORIZED_FIELDS and parts[0] not in rows,
                         "factorized receipt row")
        rows[parts[0]]=parts[1]
    original.require(rows.keys()==FACTORIZED_FIELDS and rows["schema"]==FACTORIZED_SCHEMA and
                     rows["formal_status"]=="source_written_unaccepted", "factorized schema/status")
    original.require(re.fullmatch(r"[0-9a-f]{64}",rows["sha"]) is not None,"digest syntax")
    def number(key):
        original.require(re.fullmatch(r"(0|[1-9][0-9]*)",rows[key]) is not None,"factorized integer syntax")
        return int(rows[key])
    d,n,bits,r,x=(number(k) for k in ("digits","cutoff","root_bits","sqrt","floor"))
    original.require(d<=100000000 and 1<=n<=10000000 and 1<=bits<=400000000,"factorized bounds")
    from paper9_gmp_trace_to_lean import read_compact
    a,b,_=read_compact(Path(trace),n,emit=False)
    original.require(a[1]>0 and b[1]>0 and a[2]>0 and b[2]>0,"positive prefixes")
    s=1<<bits
    lo,hi=(a,b) if a[2]*b[1]<=b[2]*a[1] else (b,a)
    low=(426880*r*hi[1],s*hi[2])
    high=(426880*(r+1)*lo[1],s*lo[2])
    fields=[("schema","paper9-gmp-native-coordinate-v1"),("formal_status",rows["formal_status"]),
            ("digits",d),("cutoff",n),("root_bits",bits),("prefix",*a),("next_prefix",*b),
            ("sqrt",r,s),("low",*low),("high",*high),("floor",x),("sha",rows["sha"])]
    return "".join(" ".join(map(str,row))+"\n" for row in fields)

def parse_native(text, trace=None):
    if any(line.split()==["schema",FACTORIZED_SCHEMA] for line in text.splitlines()):
        # Offline reference intentionally reopens the expanded readout
        # through the unchanged original authority. Native fast path does
        # not materialize or reparse these values.
        text=expand_factorized(text,trace)
    rows = {}
    for line in text.splitlines():
        parts = line.split()
        original.require(bool(parts), "empty receipt row")
        key, *values = parts
        original.require(key in FIELDS and key not in rows, "unexpected/duplicate field: " + key)
        original.require(len(values) == FIELDS[key], "field arity: " + key)
        rows[key] = values
    original.require(rows.keys() == FIELDS.keys(), "missing fields")
    original.require(rows["schema"] == ["paper9-gmp-native-coordinate-v1"], "native schema")
    original.require(rows["formal_status"] == ["source_written_unaccepted"], "proof status")
    original.require(re.fullmatch(r"[0-9a-f]{64}", rows["sha"][0]) is not None, "digest syntax")

    def ints(key):
        original.require(all(x != "-0" and re.fullmatch(r"-?(0|[1-9][0-9]*)", x) for x in rows[key]), "integer syntax: " + key)
        return tuple(map(int, rows[key]))

    d, = ints("digits")
    n, = ints("cutoff")
    bits, = ints("root_bits")
    original.require(d >= 0 and n >= 1 and bits >= 1, "indices")
    p, q, t = ints("prefix")
    np, nq, nt = ints("next_prefix")
    r, s = ints("sqrt")
    ln, ld = ints("low")
    un, ud = ints("high")
    x, = ints("floor")
    original.require(np == p * original.atom(n)[0], "adjacent P")
    original.require(x >= 0 and ld > 0 and ud > 0, "floor signs")
    ten = 10**d
    doc = dict(schema="paper9-gmp-window-v1", mode="cross", digits=d, n=n,
               bits=bits, sha256=rows["sha"][0])
    fields = dict(p=p, q=q, t=t, next_q=nq, next_t=nt, root=r, scale=s,
                  lower_num=ln, lower_den=ld, upper_num=un, upper_den=ud,
                  floor=x, lower_residual=ten*ln-x*ld,
                  upper_residual=(x+1)*ud-ten*un)
    doc.update({key: format(value, "x") for key, value in fields.items()})
    if trace is None:
        original.replay(doc)
    else:
        original.replay_trace(doc, trace)
    return doc


def prefixes(doc, depths):
    d = doc["digits"]
    x = int(doc["floor"], 16)
    text = str(x)
    original.require(len(text) == d+1 and text.startswith("3"), "pi decimal shape")
    a, b, c, e = (int(doc[key], 16) for key in
                   ("lower_num", "lower_den", "upper_num", "upper_den"))
    result = []
    for j in depths:
        original.require(type(j) is int and 0 <= j <= d, "depth outside receipt")
        # The string view is an output representation of the integer quotient.
        v = text[:j+1]
        original.require(int(v) == x // 10**(d-j), "coarsening quotient")
        # Independent finite checks of both shallower bounds; no recomputation.
        y = int(v)
        original.require(y*b <= a*10**j < (y+1)*b, "coarsened lower floor")
        original.require(c*10**j < (y+1)*e, "coarsened upper floor")
        result.append(dict(depth=j, floor=v, sha256=hashlib.sha256(v.encode()).hexdigest()))
    return result


def checked_declarations(doc, module):
    # Rendering is not source authentication. CLI and tests call parse_native
    # first; the native proof independently checks the literal coordinates.
    values = (doc["n"], int(doc["root"], 16), int(doc["scale"], 16),
              doc["digits"], int(doc["floor"], 16))
    return original.agda_source_from_coordinates(doc, module, values).split("receiptFloor :", 1)[0]


def agda_batch(doc, rows, module):
    # Reuse the existing source emitter's original prefix-ratio declarations.
    declarations = checked_declarations(doc, module)
    declarations = declarations.replace("-- Original backend prefix coordinates", """open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as Carry
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as Cylinder
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal

-- Original backend prefix coordinates""")
    d = doc["digits"]
    x = int(doc["floor"], 16)
    out = declarations + f"""-- One deepest native receipt; no supplied infinite prefix family.
deep : Cylinder.DeepReceipt {d}
deep = record
  {{ n = index
  ; b = bits
  ; sp = sp
  ; r = r
  ; x = left
  ; y = right
  ; scaleEq = from-yes (Adapt.scale bits NP.≟ suc sp)
  ; rootLo = from-yes ((r * r) NP.≤? Adapt.target bits)
  ; rootHi = from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r))
  ; leftRatio = prefixLeft
  ; rightRatio = prefixRight
  ; upper = from-yes
      (Carry.scaleNumerator (Carry.lowerA (suc r) (Adapt.lowBackend left right)) {d}
        NP.<? (suc (Carry.receiptPrefix sp r left right {d}) *
          suc (Carry.lowerDPred sp (Adapt.lowBackend left right))))
  }}

deepLiteral : Nat
deepLiteral = {x}

deepMatch : Cylinder.shadow deep {d} ≡ deepLiteral
deepMatch = from-yes (Cylinder.shadow deep {d} NP.≟ deepLiteral)
"""
    seen = set()
    for row in rows:
        j, y = row["depth"], row["floor"]
        if j in seen:
            continue
        seen.add(j)
        k = d-j
        out += f"""
-- Coarsen the SAME authenticated deepest source, including zero depth.
match{j} : Cylinder.shadow deep {j} ≡ {y}
match{j} = trans (sym (Carry.receiptDropPrefix sp r left right {j} {k}))
  (trans (cong (Carry.dropDecimal {k}) deepMatch)
    (from-yes (Carry.dropDecimal {k} deepLiteral NP.≟ {y})))

floor{j} : Normal.Floor.Bucket (Normal.decimalScale {j}) (Z.+_ {y})
floor{j} = subst (λ v → Normal.Floor.Bucket (Normal.decimalScale {j}) (Z.+_ v))
  match{j} (Cylinder.certifyShadow {j} {k} deep)
"""
    return out


def agda_literal_batch(doc, rows, module):
    """Generate the direct literal-cross P0 proof lane.

    The deepest pair of integer cross witnesses is shared. Each
    shallower proof supplies its Euclidean tail as a literal; no
    native quotient reduction or normality imports are necessary.
    """
    declarations = checked_declarations(doc, module)
    declarations = declarations.replace("using (Nat; suc; _*_)", "using (Nat; suc; _+_; _*_)")
    declarations = declarations.replace("open import Data.Nat.Base using (_^_)",
        "open import Data.Nat.Base using (_^_; _≤_; _<_)")
    declarations = declarations.replace("import Data.Nat.Properties as NP",
        "open import Agda.Builtin.Equality using (_≡_)\nimport Data.Nat.Properties as NP")
    declarations = declarations.replace("-- Original backend prefix coordinates",
        "import DASHI.Foundations.BishopChudnovskyLiteralBatchCrossExact as Literal\n\n-- Original backend prefix coordinates")
    d = doc["digits"]
    x = int(doc["floor"], 16)
    out = declarations + f"""scaleEq : Adapt.scale bits ≡ suc sp
scaleEq = from-yes (Adapt.scale bits NP.≟ suc sp)

rootLo : r * r ≤ Adapt.target bits
rootLo = from-yes ((r * r) NP.≤? Adapt.target bits)

rootHi : Adapt.target bits < suc r * suc r
rootHi = from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r))

-- Original deepest literal; check the two raw cross inequalities.
-- The existing positive source and root witnesses are shared.
deep : Literal.Cross sp r left right (10 ^ {d}) {x}
deep = Literal.cross
  (from-yes ({x} * Literal.denominator sp (Adapt.highBackend left right)
    NP.≤? (10 ^ {d}) * Literal.numerator r (Adapt.highBackend left right)))
  (from-yes ((10 ^ {d}) * Literal.numerator (suc r) (Adapt.lowBackend left right)
    NP.<? {x+1} * Literal.denominator sp (Adapt.lowBackend left right)))

"""
    seen = set()
    for row in rows:
        j = row["depth"]
        if j in seen:
            continue
        seen.add(j)
        k, p = d-j, int(row["floor"])
        tail = x-p*10**k
        original.require(0 <= tail < 10**k, "literal quotient tail")
        out += f"""floor{j} : Accept.G.Decimal.Bucket (Literal.scale (10 ^ {j})) (Z.+_ {p})
floor{j} = Literal.bucket index bits sp r left right {j} {p}
  scaleEq rootLo rootHi prefixLeft prefixRight
  (Literal.coarsen sp r left right {j} {k} {x} {p} {tail}
    (from-yes ({x} NP.≟ {tail} + {p} * (10 ^ {k})))
    (from-yes ({tail} NP.<? (10 ^ {k}))) deep)

"""
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("receipt", type=Path)
    ap.add_argument("--depths", type=int, nargs="+")
    ap.add_argument("--trace", type=Path, help="authenticate with original postorder trace instead of full split")
    ap.add_argument("--emit-agda", type=Path)
    ap.add_argument("--expand-native", type=Path, help="write independently authenticated legacy coordinate receipt")
    ap.add_argument("--literal-cross", action="store_true", help="emit direct literal-cross P0 proof lane")
    a = ap.parse_args()
    source = a.receipt.read_text()
    doc = parse_native(source, a.trace)
    if a.expand_native:
        expanded=expand_factorized(source,a.trace) if any(line.split()==["schema",FACTORIZED_SCHEMA] for line in source.splitlines()) else source
        a.expand_native.write_text(expanded,encoding="utf-8")
    rows = prefixes(doc, a.depths if a.depths is not None else [doc["digits"]])
    if a.emit_agda:
        emit = agda_literal_batch if a.literal_cross else agda_batch
        a.emit_agda.write_text(emit(doc, rows, a.emit_agda.stem), encoding="utf-8")
    print(json.dumps(dict(schema="paper9-native-batch-replay-v1", source_depth=doc["digits"],
                          prefixes=rows, source_replay="postorder" if a.trace else "full_split",
                          integer_replay=True, kernel_checked=False)))


if __name__ == "__main__":
    main()
