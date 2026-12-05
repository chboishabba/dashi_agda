#!/usr/bin/env python3
"""Exact GF(2) character/refresh tests, not continuous Wilson integration."""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import prod

checks=0
rng=Random(369)
def check(x):
    global checks
    assert x
    checks+=1

def dot(a,b): return (a&b).bit_count()%2

def span(rows):
    s={0}
    for a in rows: s |= {a^b for b in s}
    return s

def solutions(rows, rhs,n):
    return [x for x in range(1<<n) if all(dot(a,x)==b for a,b in zip(rows,rhs))]

def char(a,x): return (-1)**dot(a,x)

# Every even Walsh constraint row; check full and projected characters,
# consistency/rank and affine signs, including dependent and frustrated rows.
for n in range(2,8):
    ev=[a for a in range(1,1<<n) if a.bit_count()%2==0]
    for trial in range(28):
        rows=[rng.choice(ev) for _ in range(rng.randrange(1,8))]
        rhs=[rng.randrange(2) for _ in rows]
        sol=solutions(rows,rhs,n); S=span(rows)
        if not sol:
            check(1 in span([(a<<1)|b for a,b in zip(rows,rhs)]))
            continue
        check(len(sol)*len(S)==1<<n)
        R=rng.randrange(1<<n)
        proj=[x&R for x in sol]
        counts={z:proj.count(z) for z in set(proj)}
        check(len(set(counts.values()))==1)
        check(len(counts)*sum((a&~R)==0 for a in S)==1<<R.bit_count())
        for a in range(1<<n):
            expected=char(a,sol[0]) if a in S else 0
            check(sum(char(a,x) for x in sol)==len(sol)*expected)
            if a&~R==0:
                check(sum(char(a,x) for x in counts)==len(counts)*expected)
        # Conditional activation ratio for one additional row; weight w>0.
        a=rng.choice(ev); b=rng.randrange(2); w=F(rng.randrange(1,8),3)
        new=solutions(rows+[a],rhs+[b],n)
        p=F(w*len(new),len(sol)+w*len(new))
        target=w/(2+w) if a not in S else w/(1+w) if dot(a,sol[0])==b else F(0)
        check(p==target)

# Exact expansion of signed weights (rational e^(2|J|)-1, constants cancel),
# direct orientation Fourier moments vs rank-conditioned positive activation.
for n in range(2,7):
    ev=[a for a in range(1,1<<n) if a.bit_count()%2==0]
    for trial in range(20):
        m=5; rows=[rng.choice(ev) for _ in range(m)]; rhs=[rng.randrange(2) for _ in rows]
        ws=[F(rng.randrange(1,7),3) for _ in rows]
        direct=[prod(1+w*(dot(a,x)==b) for a,b,w in zip(rows,rhs,ws)) for x in range(1<<n)]
        acts=[]
        for mask in range(1<<m):
            ids=[i for i in range(m) if mask>>i&1]
            ar=[rows[i] for i in ids]; br=[rhs[i] for i in ids]
            sol=solutions(ar,br,n)
            if sol: acts.append((prod(ws[i] for i in ids)*len(sol),span(ar),sol[0]))
        Z=sum(direct)
        check(sum(w for w,_,_ in acts)==Z)
        for a in range(1<<n):
            check(sum(w*char(a,x) for x,w in enumerate(direct))==sum(w*char(a,x) for w,S,x in acts if a in S))

# Connectivity is weaker than parity solvability: one four-body constraint
# connects every vertex but cannot transport a two-site odd/odd character.
S=span([0b1111]); check(0b0011 not in S)
# Eliminating relative bits can induce a retained coupling even when no row
# is itself purely retained (r1--v--r2).
S=span([0b011,0b110]); check(S & {0,1,4,5}=={0,5})
# Frustrated duplicate rows have no simultaneous solution.
check(not solutions([3,3],[0,1],2))
print(f'{checks} exact assertions PASS')
