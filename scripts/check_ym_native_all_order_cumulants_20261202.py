#!/usr/bin/env python3
"""All-order normalized Wilson source/marked cumulant jets: exact algebra test.

Checks the general finite set-partition identities with independent mixed
square-zero parameters on positive rational finite measures. This is an
algebraic regression, not a physical connected-source decay bound.
"""
from collections import defaultdict
from fractions import Fraction as Q
from random import Random
from math import factorial

def subsets(mask):
    sub=mask
    while True:
        yield sub
        if sub==0:break
        sub=(sub-1)&mask

def partitions(mask):
    if mask==0:
        yield ()
        return
    bit=mask&-mask
    for sub in subsets(mask^bit):
        block=bit|sub
        for rest in partitions(mask^block):
            yield (block,)+rest

def prod(xs):
    out=Q(1)
    for x in xs:out*=x
    return out

def jet_mul(a,b):
    out=defaultdict(Q)
    for mask,value in a.items():
        for other,weight in b.items():
            if not mask&other:out[mask|other]+=value*weight
    return {k:v for k,v in out.items() if v}

def jet_exp(delta,n):
    out={0:Q(1)};power={0:Q(1)}
    for k in range(1,n+1):
        power=jet_mul(power,delta)
        for mask,value in power.items():
            out[mask]=out.get(mask,Q(0))+value/factorial(k)
    return out

def jet_log(delta,n):
    out={};power={0:Q(1)}
    for k in range(1,n+1):
        power=jet_mul(power,delta)
        for mask,value in power.items():
            out[mask]=out.get(mask,Q(0))+(-1)**(k+1)*value/k
    return out

def jet_reciprocal(delta,n):
    out={0:Q(1)};power={0:Q(1)}
    for k in range(1,n+1):
        power=jet_mul(power,delta)
        for mask,value in power.items():
            out[mask]=out.get(mask,Q(0))+(-1)**k*value
    return out

def cumulant(weights,variables):
    z=sum(weights)
    def moment(mask):
        return sum((weights[x]*prod(variables[j][x] for j in range(len(variables))
                                  if mask&(1<<j)) for x in range(len(weights))),Q(0))/z
    total=Q(0)
    for blocks in partitions((1<<len(variables))-1):
        total+=(-1)**(len(blocks)-1)*factorial(len(blocks)-1)*prod(moment(b) for b in blocks)
    return total

def run(seed,n):
    rng=Random(seed);states=4;whole=(1<<n)-1
    weights=[Q(rng.randint(1,9),rng.randint(1,7)) for _ in range(states)]
    S={mask:[Q(rng.randint(-5,5),rng.randint(1,5)) for _ in range(states)]
       for mask in range(1,whole+1)}
    F={mask:[Q(rng.randint(-5,5),rng.randint(1,5)) for _ in range(states)]
       for mask in range(whole+1)}
    z0=sum(weights)
    Z={};N={}
    for x in range(states):
        e=jet_exp({mask:-S[mask][x] for mask in range(1,whole+1)},n)
        f={mask:F[mask][x] for mask in range(whole+1)}
        for mask,value in e.items():Z[mask]=Z.get(mask,Q(0))+weights[x]*value
        for mask,value in jet_mul(e,f).items():
            N[mask]=N.get(mask,Q(0))+weights[x]*value
    delta={mask:value/z0 for mask,value in Z.items() if mask}
    actual_action=-jet_log(delta,n).get(whole,Q(0))
    actual_mark=jet_mul({mask:value/z0 for mask,value in N.items()},
                        jet_reciprocal(delta,n)).get(whole,Q(0))
    source=Q(0)
    for blocks in partitions(whole):
        source+=(-1)**(len(blocks)-1)*cumulant(weights,[S[block] for block in blocks])
    mark=Q(0)
    for b0 in subsets(whole):
        for blocks in partitions(whole^b0):
            mark+=(-1)**len(blocks)*cumulant(
                weights,[F[b0]]+[S[block] for block in blocks])
    assert source==actual_action,(seed,n,source,actual_action)
    assert mark==actual_mark,(seed,n,mark,actual_mark)

if __name__=="__main__":
    for n in range(1,5):
        for seed in range(12):run(seed,n)
    print("PASS 48 exact all-sector full-action and moving-mark cumulant jet pairs, n=1..4")
