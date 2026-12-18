"""DASHI extension of 9e1c1dfc. See Docs/proofs/HeckeGliderTiles.md.
Exact Hecke, GL1 register and Fricke checks. Emits worker input as JSON.
"""
from math import comb, gcd, isqrt, prod
from itertools import product
from collections import Counter
import json
from check_glider_shtuka import P, PLACES, register, divide, mul, transport, encode, G

PATH = (6, 12, 36, 72)


def divisors(n):
    return [d for d in range(1, n+1) if n % d == 0]


def sigma(n, k):
    return sum(d**k for d in divisors(n))


def delta(limit):
    # q times product (1-q^j)^24, truncated after q^limit.
    c = [0, 1] + [0]*(limit-1)
    for j in range(1, limit):
        for i in range(limit, j, -1):
            c[i] += sum((-1)**r*comb(24, r)*c[i-r*j]
                        for r in range(1, min(24, (i-1)//j)+1))
    return c


def index(n):
    if n < 1:
        raise ValueError('positive index required')
    e = []
    for p in P:
        v = 0
        while n % p == 0:
            v += 1
            n //= p
        e.append(v)
    if n != 1:
        raise ValueError('outside SSP15')
    return tuple(e)


def recover_index(f):
    if not f:
        raise ValueError('zero section')
    n = 1
    for p, place in zip(P, PLACES):
        while True:
            q, r = divide(f, place)
            if r:
                break
            n *= p
            f = q
    if f != 1:
        raise ValueError('unregistered factor')
    return n


def hecke(m, n):
    return {m*n//(d*d): d**11 for d in divisors(gcd(m, n))}


def lift(m, n):
    # Compute directly on polynomial register factors, preserving all summands.
    x, y = index(m), index(n)
    raw = mul(register(x), register(y))
    out = {}
    for v in product(*(range(min(i, j)+1) for i, j in zip(x, y))):
        f = register(v)
        section, rem = divide(raw, mul(f, f))
        assert not rem
        d = prod(p**k for p, k in zip(P, v))
        out[recover_index(section)] = d**11
    return out


def forms(D):
    # Primitive positive definite reduced forms, one boundary sign.
    for a in range(1, isqrt((-D)//3)+1):
        for b in range(-a, a+1):
            c, r = divmod(b*b-D, 4*a)
            if r or c < a or gcd(a, b, c) != 1:
                continue
            if b < 0 and (abs(b) == a or a == c):
                continue
            yield a, b, c


def fricke(p):
    e2 = sum((i*i+1) % p == 0 for i in range(p))
    e3 = sum((i*i+i+1) % p == 0 for i in range(p))
    g, rem = divmod(p+1-3*e2-4*e3, 12)
    h4, h = len(list(forms(-4*p))), len(list(forms(-p)))
    plus, rem2 = divmod(2*g+2-h4-h, 4)
    assert not rem and not rem2 and plus >= 0
    return g, h4, h, plus


def projective_lines(p):
    # Normalise all nonzero vectors in F_p^2 by their first nonzero entry.
    return Counter((1, y*pow(x, -1, p) % p) if x else (0, 1)
                   for x, y in product(range(p), repeat=2) if x or y)


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    t = delta(72*12)
    assert [t[i] for i in (2, 3, 6, 9, 12, 27)] == [-24, 252, -6048, -113643, -370944, -73279080]
    assert (t[36], t[72]) == (167282496, -9600560640)
    for n in PATH:
        for j in range(1, 13):
            assert sum(w*t[i] for i, w in hecke(n, j).items()) == t[n]*t[j]
    for m, n in product(divisors(72), repeat=2):
        terms = hecke(m, n)
        assert lift(m, n) == terms
        assert sum(w*sigma(i, 11) for i, w in terms.items()) == sigma(m, 11)*sigma(n, 11)
    split = {}
    for m in divisors(72):
        n = 72//m
        value = sum(w*t[i] for i, w in lift(m, n).items())
        assert value == t[m]*t[n]
        assert split.setdefault(gcd(m, n), value) == value
    assert split == {1: -9600560640, 2: -4014779904, 3: 5364817920, 6: 2243469312}
    assert lift(2, 36) == {72: 1, 18: 2048}
    assert t[2]*t[36] != t[72]
    primes = [p for p in range(3, 100) if len(divisors(p)) == 2]
    assert tuple(p for p in primes if fricke(p)[-1] == 0) == P[1:]
    assert fricke(71) == (6, 7, 7, 0)
    lines = projective_lines(71)
    assert len(lines) == 72 and set(lines.values()) == {70}
    assert sigma(72, 1) == 195
    # Each tile composes a register modification and advances the clock once.
    clock, f, previous = encode(G), 1, 1
    rows = []
    for n in PATH:
        multiplier = register(index(n//previous))
        f = mul(f, multiplier)
        assert recover_index(f) == n
        clock = transport(clock)
        a, b = index(n)[:2]
        # Extend the index by one factor. Keep its actual Hecke corrections.
        terms = lift(previous, n//previous)
        corrections = [[i, w, t[i]] for i, w in terms.items() if i != n]
        assert t[previous]*t[n//previous] == t[n]+sum(w*v for i, w, v in corrections)
        rows.append(dict(n=n, corrections=corrections, a=a, b=b, tau=t[n], sigma=str(sigma(n, 11)),
                         place=f, multiplier=multiplier, clock=clock,
                         predecessor=n-1, ogg=n-1 in P))
        previous = n
    assert clock == (2, 4, 4)
    assert [r['ogg'] for r in rows] == [True, True, False, True]
    print(json.dumps(rows, separators=(',', ':')))


if __name__ == '__main__':
    main()
