"""Coefficient-valued extension of the existing PNP scalar Gauss owner.

Pure phase packets are compiled by conditional_gauss, including its affine
and quadratic axis reductions, full interaction pieces and canonical cache.
Mixed amplitudes are then contracted by the JS coefficient owner. A cap is
UNKNOWN, never an empty packet or a zero coefficient. Classical Fourier
orthogonality and polynomial-valued factor elimination; no universal bound.
"""
from itertools import product
from check_pnp_quadratic_phase import conditional_gauss, Refusal, put
from check_pnp_dual_syndrome_fourier import add, mul, OMEGA, Z
import json
import subprocess
from pathlib import Path


def phase_packet(scope, terms, pay, budget, memo, width=6):
    """terms = (integer degree, Eisenstein coefficient, reduced local P).
    Coefficients share denominator 3**len(scope); scope uses global axes.
    """
    scope = tuple(scope)
    if tuple(sorted(set(scope))) != scope or any(type(i) is not int or i < 0 for i in scope):
        raise ValueError("phase scope")
    d = len(scope)
    if d > width:
        raise Refusal("local packet width")
    terms = list(terms)
    for h, a, P in terms:
        if type(h) is not int or h < 0 or len(a) != 2 or any(type(c) is not int for c in a):
            raise ValueError("coefficient")
        if any(tuple(sorted(m)) != m or len(m) > 3 or
               any(type(i) is not int or i < 0 or i >= d or m.count(i) > 2 for i in m) or
               type(c) is not int for m, c in P.items()):
            raise ValueError("reduced cubic phase")
    out = []
    for y in product(range(3), repeat=d):
        pay(1+d)
        accum = {}
        for h, a, P in terms:
            pay(1+len(P)+d)
            Q = {m:c % 3 for m,c in P.items() if c % 3}
            for i, b in enumerate(y):
                put(Q, (i,), -b)
            v = mul(a, conditional_gauss(Q, d, pay, budget, memo))
            accum[h] = add(accum.get(h, Z), v)
        for h, v in sorted(accum.items()):
            pay()
            if v != Z:
                out.append(dict(charge="".join(map(str,y)), degree=h, value=list(map(str,v))))
    return dict(scope=list(scope), denominator=str(3**d), terms=out)


def linear_packet(scope):
    scope = tuple(scope)
    if tuple(sorted(set(scope))) != scope:
        raise ValueError("linear scope")
    return dict(scope=list(scope), denominator="1", terms=[
        dict(charge="0"*len(scope), degree=0, value=["1","0"]),
        dict(charge="1"*len(scope), degree=1, value=["1","0"])])


def compile_network(n, k, linear, phases, work=2000000, leaves=100000, width=6):
    """phases: (scope, [(degree, (a,b), {monomial: exponent})]).
    Separate scalar compile cap and remaining shared coefficient work.
    """
    remaining = work
    def pay(v=1):
        nonlocal remaining
        if v > remaining:
            raise Refusal("compile work cap")
        remaining -= v
    memo, budget = {}, [leaves]
    try:
        if type(n) is not int or n < 0 or type(k) is not int or k < 0:
            raise ValueError("network scope")
        packets = []
        for s in linear:
            pay(1+len(s))
            packets.append(linear_packet(s))
        for s, terms in phases:
            packets.append(phase_packet(s, [t for t in terms if t[0] <= k],
                                        pay, budget, memo, width))
        if any(any(i < 0 or i >= n for i in f["scope"]) for f in packets):
            raise ValueError("network axis")
        return dict(status="COMPILED", n=n, k=k, packets=packets,
                    work=work-remaining, remaining=remaining,
                    leaves=leaves-budget[0], cache=len(memo))
    except Refusal as e:
        return dict(status="UNKNOWN", reason=str(e), work=work-remaining)


def contract(compiled, term_limit=100000):
    if compiled["status"] != "COMPILED":
        return compiled
    root = Path(__file__).resolve().parent
    source = """
const fs=require('node:fs');
const W=require('./check_pnp_bidi_cardinality_wave_20261215.js').engine();
const E=require('./check_pnp_bidi_cardinality_coefficient_20261215.js').engine(W);
const x=JSON.parse(fs.readFileSync(0,'utf8'));
console.log(JSON.stringify(E.contractPackets(x.n,x.k,x.packets,
 {work:x.remaining,termLimit:x.termLimit})));
"""
    try:
        q = subprocess.run(["node","-e",source],cwd=root,
                           input=json.dumps({**compiled,"termLimit":term_limit}),
                           text=True,capture_output=True,timeout=90,check=True)
    except subprocess.TimeoutExpired:
        return dict(status="UNKNOWN",reason="local subprocess timeout",
                    compileWork=compiled["work"])
    z = json.loads(q.stdout)
    z["compileWork"] = compiled["work"]
    z["scalarLeaves"] = compiled["leaves"]
    z["scalarCache"] = compiled["cache"]
    return z


def controls():
    # Independent local DFT, with actual scalar compiler (not JS fixture).
    from random import Random
    rng = Random(369912)
    checked = 0
    for d in range(1,5):
        points = tuple(product(range(3),repeat=d))
        for _ in range(16):
            P = {}
            for i in range(d):
                put(P,(i,),rng.randrange(3))
                put(P,(i,i),rng.randrange(3))
            if d >= 3:
                put(P,(0,1,2),1+rng.randrange(2))
                put(P,(1,2),1)
            terms = [(0,(1,0),P),(1,(2,-1),{**P,():2})]
            q = compile_network(d,1,[],[(tuple(range(d)),terms)],work=10000000)
            assert q["status"] == "COMPILED"
            packet = q["packets"][0]
            got = {(a["charge"],a["degree"]):tuple(map(int,a["value"])) for a in packet["terms"]}
            for y in points:
                for h,a,Q in terms:
                    v = Z
                    for x in points:
                        t = sum(c*__import__("math").prod(x[i] for i in m) for m,c in Q.items())
                        t -= sum(i*j for i,j in zip(x,y))
                        v = add(v,mul(a,OMEGA[t%3]))
                    assert got.get(("".join(map(str,y)),h),Z) == v
                    checked += 1
    # Full mixed network, lower degree bridge, and integer cardinality.
    P = {(0,1,2):1}
    Q = {(0,1):2}
    linear = [(0,1),(2,3),(1,3)]
    compiled = compile_network(4,2,linear,[((0,1,2),[(0,(1,0),P)]),
                      ((1,3),[(0,(1,0),Q)])],work=10000000)
    z = contract(compiled)
    from itertools import combinations
    v = Z
    for x in product(range(3),repeat=4):
        for s in combinations(linear,2):
            e = x[0]*x[1]*x[2]+2*x[1]*x[3]+sum(x[i] for a in s for i in a)
            v = add(v,OMEGA[e%3])
    assert z["status"] == "VALUE"
    assert all(int(a)*3**4 == b*int(z["denominator"]) for a,b in zip(z["numerator"],v))
    assert compile_network(4,1,linear,[],work=0)["status"] == "UNKNOWN"
    return dict(localCoefficients=checked,mixed=z,reference=v)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("refusing optimized execution")
    print(json.dumps(controls()))
