#!/usr/bin/env python3
"""Section69 exact bounded encoded CNF evaluation receipts and canonicality.

Mirrors the actual Lean grammar and full/early interpreters. This is
bounded falsification evidence, NOT Lean kernel verification or a
general uniform-machine step count.
"""
from itertools import product
import json

def encoded(formula):
    bits = []
    for clause in formula:
        for i, sign in clause:
            bits.extend([True, sign] + [True] * (i+1) + [False])
        bits.append(False)
    return tuple(bits + [False])

def unary(fuel, bits):
    if fuel == 0 or not bits: return None
    if not bits[0]: return 0, bits[1:]
    r = unary(fuel-1, bits[1:])
    return None if r is None else (r[0]+1, r[1])

def literal(n, fuel, bits):
    if len(bits)<2 or not bits[0]: return None
    r=unary(fuel,bits[2:])
    if r is None or not (0<r[0]<=n): return None
    return (r[0]-1,bits[1]),r[1]

def clause(n, fuel, bits):
    if fuel==0 or not bits: return None
    if not bits[0]: return (),bits[1:]
    r=literal(n,fuel,bits)
    if r is None: return None
    tail=clause(n,fuel-1,r[1])
    return None if tail is None else ((r[0],)+tail[0],tail[1])

def cnf(n, fuel, bits):
    if fuel==0 or not bits: return None
    if bits==(False,): return ()
    r=clause(n,fuel,bits)
    if r is None: return None
    tail=cnf(n,fuel-1,r[1])
    return None if tail is None else (r[0],)+tail

def decode(n,bits):
    return cnf(n,len(bits)+n+2,bits)

def lit(l,x):
    return x[l[0]] if l[1] else not x[l[0]]

def full(f,x):
    val=True; visits=0
    for c in f:
        hit=False; visits+=1
        for l in c:
            v=lit(l,x); hit=hit or v; visits+=1
        val=val and hit
    return val,visits

def early(f,x):
    visits=0
    for c in f:
        hit=False; visits+=1
        for l in c:
            visits+=1
            if lit(l,x): hit=True;break
        if not hit: return False,visits
    return True,visits

def main():
    formulas=assignments=savings=raw=accepted=0
    for n in range(5):
        ls=list(product(range(n),(False,True)))
        cs=[()]+[(l,) for l in ls]+[(a,b) for a in ls for b in ls]
        fs=[(),((),)]+[(c,) for c in cs]+[(a,b) for a in cs for b in cs]
        for f in fs:
            bits=encoded(f)
            assert decode(n,bits)==f
            for x in product((False,True),repeat=n):
                a,ca=full(f,x); b,cb=early(f,x)
                assert a==b and cb<=ca<=len(bits)
                assert (a,ca)==full(decode(n,bits),x)
                assert (b,cb)==early(decode(n,bits),x)
                savings+=cb<ca; assignments+=1
            formulas+=1
    for n in range(4):
        for length in range(13):
            for bits in product((False,True),repeat=length):
                f=decode(n,bits); raw+=1
                if f is not None:
                    accepted+=1
                    assert encoded(f)==bits
    print(json.dumps({"status":"PASS","canonical_formulas":formulas,
        "assignment_checks":assignments,"strict_early_savings":savings,
        "raw_bitstreams":raw,"accepted_raw":accepted,
        "native_lean":"NOT_RUN"},sort_keys=True))

if __name__=="__main__":
    main()
