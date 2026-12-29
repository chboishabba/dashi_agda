#!/usr/bin/env python3
"""Exact finite controls for P.98 weighted exceptional-collar geometry.
No continuous Wilson integration or claim of a physical gap.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from math import comb

checks = 0

def check(ok):
    global checks
    assert ok
    checks += 1


def partition(n, ell):
    q = n // ell
    assert q >= 2
    return tuple(min(q - 1, i * q // n) for i in range(n))


def cd(x, y, n):
    return min((x-y) % n, (y-x) % n)


rng = Random(98)
for n in range(32, 75):
    for ell in range(16, n//2+1):
        b = partition(n, ell)
        q = n // ell
        check(all(ell <= b.count(j) <= 2*ell for j in range(q)))
        for x in range(n):
            for d in (-ell, -16, -1, 0, 1, 16, ell):
                check(cd(b[x], b[(x+d) % n], q) <= 1)

for n, ell in [(64,16), (75,19), (96,24), (131,32)]:
    b = partition(n, ell)
    q = n // ell
    for _ in range(40):
        x = tuple(rng.randrange(n) for _ in range(4))
        walk = [x]
        for _ in range(180):
            i, d = rng.randrange(4), rng.randrange(-16,17)
            x = tuple((z+d) % n if j == i else z for j,z in enumerate(x))
            walk.append(x)
        blocks = [tuple(b[z] for z in x) for x in walk]
        check(all(max(cd(s,t,q) for s,t in zip(x,y)) <= 1
                  for x,y in zip(blocks,blocks[1:])))
        step = ell//16
        for i in range(0,len(walk),step):
            check(len(set(blocks[i:i+step+1])) <= 5**4)
        check(len(set(blocks)) <= 625*(1+64*len(walk)//ell))

for p in range(1,7):
    for T in (2,3,5,11):
        ts = [T*2**k for k in range(9)]
        L = ts[-1]
        for _ in range(80):
            vals = [rng.randrange(1,L+1) for _ in range(60)]
            lhs = sum(v**p for v in vals if v>T)
            rhs = sum((2*t)**p * sum(v>t for v in vals) for t in ts)
            check(lhs <= rhs)
        check(sum(F(t**p,t**(p+2)) for t in ts) <= F(4,3*T*T))
        check(sum(t**p for t in ts) <= F(L**p,1-F(1,2**p)))

# Union count with independent rational activation is just a finite control
# of the distinct-set Markov/union arithmetic, not a Wilson probability model.
for n in range(1,15):
    for k in range(1,n+1):
        for prob in (F(1,16),F(1,4),F(1,2)):
            tail = sum(comb(n,j)*prob**j*(1-prob)**(n-j) for j in range(k,n+1))
            check(tail <= comb(n,k)*prob**k)
            check(comb(n,k) <= F(3*n,k)**k)  # e<3

# Exact normalized rare restriction and signed moment/cumulant controls.
for _ in range(500):
    ws = [rng.randrange(1,20) for _ in range(8)]
    z = sum(ws)
    ps = [F(w,z) for w in ws]
    good = [i for i in range(8) if rng.randrange(3)] or [0]
    pg = sum(ps[i] for i in good)
    bad = 1-pg
    xs = [rng.randrange(-5,6) for _ in ps]
    ys = [rng.randrange(-5,6) for _ in ps]
    def E(v): return sum(p*x for p,x in zip(ps,v))
    def Eg(v): return sum(ps[i]*v[i] for i in good)/pg
    xy = [x*y for x,y in zip(xs,ys)]
    check(abs(E(xs)-Eg(xs)) <= 2*bad*5)
    check(abs((E(xy)-E(xs)*E(ys))-(Eg(xy)-Eg(xs)*Eg(ys))) <= 6*bad*25)

print(f"{checks} exact assertions PASS")
