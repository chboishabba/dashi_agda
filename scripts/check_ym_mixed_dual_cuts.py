#!/usr/bin/env python3
"""Finite exact controls for P.79; not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

checks = 0
def check(x):
    global checks
    assert x
    checks += 1

def span(rows):
    s={0}
    for row in rows:
        s |= {v^row for v in s}
    return s

def dot(x,y): return (x&y).bit_count()%2

# All finite active-row configurations on a four-coordinate sign carrier.
rows=[x for x in range(1,16) if x.bit_count()%2==0]
source, exterior=1,8
flips=[x for x in range(16) if x&source==source and not x&exterior]
for bits in product((0,1), repeat=len(rows)):
    act=[r for r,b in zip(rows,bits) if b]
    obstruction=not any(all(not dot(r,f) for r in act) for f in flips)
    dual=any(u&source and not u&~(source|exterior) for u in span(act))
    check(obstruction==dual)
    for f in flips:
        if dual: check(any(dot(r,f) for r in act))
    for split in range(len(act)+1):
        low,high=act[:split],act[split:]
        unpaid=[f for f in flips if any(dot(r,f) for r in low)]
        if obstruction:
            check(all(any(dot(r,f) for r in high) for f in flips if f not in unpaid))

# Nonindependent label laws: every specified set has probability <= product w.
# Use dependent exclusion, positive dependence from shared rare gate at a rate
# charged to all labels, and independent rational controls.
for n in range(1,6):
    labels=tuple(range(n)); w=F(1,2)
    states=list(product((0,1),repeat=n))
    laws=[{s:F(1,2**n) for s in states},
          {s:(w**n if all(s) else 1-w**n if not any(s) else F(0)) for s in states},
          {s:(F(1,2*n) if sum(s)==1 else F(1,2) if not any(s) else F(0)) for s in states}]
    cuts=[{i,(i+1)%n} for i in labels]
    b=max(sum(i in c for c in cuts) for i in labels)
    for law in laws:
        check(sum(law.values())==1)
        for k in range(n+1):
            for T in combinations(labels,k):
                check(sum(p for s,p in law.items() if all(s[i] for i in T))<=w**k)
        for t in range(1,n+1):
            actual=sum(p for s,p in law.items() if sum(any(s[i] for i in c) for c in cuts)>=t)
            # Integer ceiling bound from distinct labels, without floating roots.
            bound=sum(len_choice for C in combinations(cuts,t) for len_choice in [__import__('math').prod(map(len,C))])*w**((t+b-1)//b)
            check(actual<=bound)
            # Each deterministic assignment pays the multiplicity power bound.
            for C in combinations(cuts,t):
                for selection in product(*C):
                    check(w**(len(set(selection))*b)<=w**t)

# Pair-chain obstruction remains even with zero high/rough activity.
for n in range(2,17):
    chain=[(1<<i)|(1<<(i+1)) for i in range(n-1)]
    check((1|(1<<(n-1))) in span(chain))
# A lone quartet does not transmit a two-coordinate parity.
check(3 not in span([15]))

# Cauchy--Schwarz mixed bound, exact rational squared form, on arbitrary
# dependent event and nonnegative random variables.
for N in range(1,6):
    for values in product(range(3),repeat=N):
        for mask in product((0,1),repeat=N):
            lhs=sum(v*m for v,m in zip(values,mask))
            check(lhs**2<=sum(mask)*sum(v*v for v in values))

print(f'{checks} exact finite assertions PASS')
