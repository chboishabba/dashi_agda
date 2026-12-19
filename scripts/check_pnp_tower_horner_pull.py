"""DASHI finite cross-check. Attribution and cost model in Docs/proofs/TowerHornerPull.md.
No GPU, pi digit or unrestricted SAT claim. Python 3.10+, standard library.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial, perm
from random import Random
import json

A, B, C = 13591409, 545140134, 640320**3
assert C % 27 == 0 and C % 81 != 0


class BaseNine:
    """Acquire factorial units mod 3^(2k), charging the full table once."""
    def __init__(self, k):
        if not 1 <= k <= 5:
            raise ValueError('reference table supports 1..5 base-nine digits')
        self.mod = 9**k
        self.r = (2*k+2)//3
        self.prefix = [1]
        for i in range(1, self.mod+1):
            self.prefix.append(self.prefix[-1]*(i if i % 3 else 1) % self.mod)
        self.rounds = 0

    def unit(self, n):
        u, v = 1, 0
        while n:
            self.rounds += 1
            blocks, tail = divmod(n, self.mod)
            u = u*pow(self.prefix[-1], blocks, self.mod)*self.prefix[tail] % self.mod
            n //= 3
            v += n
        return u, v

    def term(self, i):
        a, x = self.unit(6*i)
        b, y = self.unit(3*i)
        c, z = self.unit(i)
        v = x-y-3*z
        assert v >= 0
        m = a*pow(b*c**3, -1, self.mod)*pow(3, v, self.mod)
        return (-1 if i % 2 else 1)*m*(A+B*i) % self.mod

    def pull(self, n):
        if n < 0:
            raise ValueError('negative length')
        h = 0
        for i in range(max(0, n-self.r), n):
            h = (C*h + self.term(i)) % self.mod
        return h


def literal(i):
    return (-1)**i*(factorial(6*i)//(factorial(3*i)*factorial(i)**3))*(A+B*i)


def field_value(base, mod, digits):
    # Additive test residual. Zero recovers the original Paper 9 numerator.
    err = 0
    for x in digits:
        err = (C*err+x) % mod
    return (base+err) % mod


def extend(rows, suffix, work):
    """Augment on prefix rows only. The suffix owns its assigned columns."""
    n = len(rows)
    first = n-len(suffix)
    reserved = set(suffix)
    owner = {}

    def visit(i, seen):
        for j in rows[i]:
            work['edge_visits'] += 1
            if j in reserved or j in seen:
                continue
            seen.add(j)
            if j not in owner or visit(owner[j], seen):
                owner[j] = i
                return True
        return False

    for i in range(first):
        if not visit(i, set()):
            return None
    result = [-1]*first + list(suffix)
    for j, i in owner.items():
        result[i] = j
    assert len(set(result)) == n and all(j in rows[i] for i, j in enumerate(result))
    return tuple(result)


def frontier(rows, k):
    """Return one replayable witness per reachable output, never all histories."""
    n = len(rows)
    if not all(all(0 <= j < n for j in row) for row in rows):
        raise ValueError('bad incidence')
    ring = BaseNine(k)
    r = min(n, ring.r)
    base = ring.pull(n)
    work = Counter(table=ring.mod, rounds=ring.rounds, input_edges=sum(map(len, rows)))
    answers = {}
    for s in permutations(range(n), r):
        work['attempts'] += 1
        if not all(j in rows[i] for i, j in enumerate(s, n-r)):
            work['blocked'] += 1
            continue
        y = field_value(base, ring.mod, (j % 9 for j in s))
        if y in answers:
            work['duplicate'] += 1
            continue
        x = extend(rows, s, work)
        if x is None:
            work['failed_extensions'] += 1
            continue
        assert field_value(base, ring.mod, (j % 9 for j in x)) == y
        answers[y] = x
    assert work['attempts'] == perm(n, r)
    return answers, work


def brute(rows, k):
    terms = [literal(i) for i in range(len(rows))]
    out = set()
    for x in permutations(range(len(rows))):
        if all(j in rows[i] for i, j in enumerate(x)):
            h = 0
            for t, j in zip(terms, x):
                h = (C*h+t+j % 9) % (9**k)
            out.add(h)
    return out


def ceiling(pairs):
    groups = defaultdict(Counter)
    for key, answer in pairs:
        groups[key][answer] += 1
    return sum(max(c.values()) for c in groups.values())


def quaternion(a, b):
    s,x,y,z = a
    t,u,v,w = b
    return (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v,
            s*v+y*t+z*u-x*w, s*w+z*t+x*v-y*u)


def order_control():
    # i,j,-k left actions, in written multiplication order.
    one = (1,0,0,0)
    axes = [(0,1,0,0), (0,0,1,0), (0,0,0,-1)]
    for i in range(3):
        a,b,c = (axes[(i+j)%3] for j in range(3))
        assert quaternion(quaternion(a,b),c) == one
        assert tuple(x-y for x,y in zip(quaternion(a,b),quaternion(b,a))) == tuple(-2*x for x in c)
    # Same final two labels, different ordered products. A demand change
    # requires a stronger key than the scalar Horner suffix.
    from functools import reduce
    def fold(p):
        return reduce(quaternion, (axes[i] for i in p), one)
    x, y = (0,1,2,3,4), (1,0,2,3,4)
    axes.extend([one, one])
    assert field_value(0,729,x) == field_value(0,729,y)
    assert fold(x) == one and fold(y) == (-1,0,0,0)


def test():
    order_control()
    rng = Random(369)
    out = {}
    for k in range(1, 6):
        ring = BaseNine(k)
        h = 0
        for i in range(513):
            v = literal(i)
            assert v % ring.mod == ring.term(i)
            h = (C*h+v) % ring.mod
            assert ring.pull(i+1) == h
        assert pow(C, ring.r, ring.mod) == 0 != pow(C, ring.r-1, ring.mod)
    out['literal_prefix_checks'] = 5*513
    ring = BaseNine(3)
    n = 9**9  # number of addresses in the level-three field
    assert ring.pull(n) == (C*ring.pull(n-1)+ring.term(n-1)) % ring.mod
    # Equality at large n above is a consistency check, not independent replay.
    base = ring.pull(n)
    values = [(a,b,field_value(base,729,(a,b))) for a,b in product(range(9),repeat=2)]
    coarse = ceiling((b,y) for a,b,y in values)
    fine = ceiling(((a,b),y) for a,b,y in values)
    assert (coarse, fine) == (9,81)
    out['tower'] = dict(addresses=n, field_count='9^(9^9)', requested_digits=3,
                        pulled=ring.r, table=ring.mod, base=base,
                        last_only_correct=coarse, both_correct=fine, samples=len(values))
    cases = 0
    for n in range(1, 8):
        for density in (0.25,0.5,0.8,1.0):
            for k in (1,2,3,4,5):
                rows = tuple(tuple(j for j in range(n) if rng.random()<density) for _ in range(n))
                answers, _ = frontier(rows, k)
                assert set(answers) == brute(rows,k)
                cases += 1
    # Every row has a candidate, yet two rows compete for a sole column.
    empty, w = frontier(((0,), (0,), (1,2)), 1)
    assert not empty and w['failed_extensions'] == 2
    # Two suffixes produce the same residue. Only the second can be extended.
    rows = tuple((i,) for i in range(9)) + ((0, 9),)
    ok, cost = frontier(rows, 1)
    assert cost['failed_extensions'] == 1 and list(ok.values()) == [tuple(range(10))]
    out['incidence_cases'] = cases
    out['dense'] = []
    for n in (6,8,10,12,16,20):
        answers, w = frontier((tuple(range(n)),)*n, 3)
        out['dense'].append(dict(n=n, histories=factorial(n),
             histories_per_suffix=factorial(n-2), outputs=len(answers), **w))
    return out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(test(), indent=2))
