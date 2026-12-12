#!/usr/bin/env python3
"""Section67 exact bounded model of the original Lean CNF bitstream parser.
Checks canonical inverse, accepted-code canonicality, semantic equality
and early/full evaluation visit budgets. NOT a native kernel receipt.
"""
from itertools import product
import json

def enc_lit(l):
    i,b=l
    return [True,b]+[True]*(i+1)+[False]
def enc_clause(c):
    return sum((enc_lit(l) for l in c),[])+[False]
def enc_cnf(f):
    return sum((enc_clause(c) for c in f),[])+[False]
def unary(fuel,bits):
    if not fuel or not bits: return None
    if not bits[0]: return 0,bits[1:]
    r=unary(fuel-1,bits[1:])
    return None if r is None else (r[0]+1,r[1])
def dec_lit(n,fuel,bits):
    if len(bits)<2 or not bits[0]: return None
    r=unary(fuel,bits[2:])
    if r is None:return None
    count,rest=r
    return ((count-1,bits[1]),rest) if 0<count<=n else None
def dec_clause(n,fuel,bits):
    if not fuel or not bits:return None
    if not bits[0]:return (),bits[1:]
    r=dec_lit(n,fuel,bits)
    if r is None:return None
    l,rest=r
    tail=dec_clause(n,fuel-1,rest)
    return None if tail is None else ((l,)+tail[0],tail[1])
def dec_cnf_fuel(n,fuel,bits):
    if not fuel or not bits:return None
    if bits==[False]:return ()
    r=dec_clause(n,fuel,bits)
    if r is None:return None
    c,rest=r
    tail=dec_cnf_fuel(n,fuel-1,rest)
    return None if tail is None else (c,)+tail
def decode(n,bits):
    return dec_cnf_fuel(n,len(bits)+n+2,bits)
def eval_lit(l,x):
    i,b=l
    return x[i] if b else not x[i]
def eval_cnf(f,x):
    return all(any(eval_lit(l,x) for l in c) for c in f)
def early_cost(f,x):
    visits=0
    for c in f:
        visits+=1
        hit=False
        for l in c:
            visits+=1
            if eval_lit(l,x):
                hit=True
                break
        if not hit:return visits
    return visits

def main():
    formulas=assignments=accepted=rejected=0
    for n in range(5):
        lits=list(product(range(n),(False,True)))
        cs=[()]+[(l,) for l in lits]+[(a,b) for a in lits for b in lits]
        fs=[(),((),)]+[(c,) for c in cs]+[(a,b) for a in cs for b in cs]
        for f in fs:
            bits=enc_cnf(f)
            assert decode(n,bits)==f,(n,f)
            full=len(f)+sum(map(len,f))
            assert full<=len(bits)
            for x in product((False,True),repeat=n):
                assert early_cost(f,x)<=full
                assert eval_cnf(decode(n,bits),x)==eval_cnf(f,x)
                assignments+=1
            formulas+=1
    for n in range(4):
        for length in range(13):
            for bits in product((False,True),repeat=length):
                bits=list(bits)
                f=decode(n,bits)
                if f is None:rejected+=1
                else:
                    accepted+=1
                    assert enc_cnf(f)==bits,(n,bits,f)
    print(json.dumps(dict(status="PASS",canonical_formula_roundtrips=formulas,
        assignment_checks=assignments,accepted_bitstreams=accepted,
        rejected_bitstreams=rejected,native_lean="NOT_RUN"),sort_keys=True))

if __name__=="__main__":
    main()
