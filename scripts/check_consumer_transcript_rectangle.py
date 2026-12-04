#!/usr/bin/env python3
"""Independent finite local-query protocol, splice and clock controls."""
from itertools import product
from random import Random


def run(p, a, b):
    path = []
    while p[0] != 'leaf':
        side, mask, lo, hi = p
        bit = (mask >> (a if side == 'left' else b)) & 1
        path.append(bit)
        p = hi if bit else lo
    return tuple(path), p[1]


def trunc(p, cap):
    if p[0] == 'leaf':
        return p
    if not cap:
        return ('leaf', 0)
    side, mask, lo, hi = p
    return side, mask, trunc(lo, cap-1), trunc(hi, cap-1)


def tree(rng, depth, n):
    if not depth or rng.randrange(4) == 0:
        return ('leaf', rng.randrange(2))
    return (rng.choice(('left', 'right')), rng.randrange(1 << n),
            tree(rng, depth-1, n), tree(rng, depth-1, n))


def eq_tree(n):
    def right(a, b):
        if b == n:
            return ('leaf', 0)
        return ('right', 1 << b, right(a, b+1), ('leaf', int(a == b)))
    def left(a):
        if a == n:
            return ('leaf', 0)
        return ('left', 1 << a, left(a+1), right(a, 0))
    return left(0)


def main():
    rng = Random(53)
    checks = trees = splices = 0
    for n in range(1, 7):
        for _ in range(120):
            p = tree(rng, 6, n)
            rows = {(a,b): run(p,a,b) for a,b in product(range(n), repeat=2)}
            cap = max(len(t) for t,v in rows.values())
            q = trunc(p,cap)
            paths = {t for t,v in rows.values()}
            assert len(paths) <= 2**cap
            checks += 1
            for (a,b),(t,v) in rows.items():
                assert run(q,a,b) == (t,v)
                checks += 1
                for (c,d),(u,w) in rows.items():
                    if t == u:
                        assert run(p,a,d) == (t,v)
                        assert run(p,c,b) == (t,v)
                        checks += 2
                        splices += 1
            trees += 1
    for n in range(1, 33):
        p = eq_tree(n)
        rows = {(a,b):run(p,a,b) for a,b in product(range(n),repeat=2)}
        assert all(v == int(a==b) for (a,b),(t,v) in rows.items())
        assert len({rows[a,a][0] for a in range(n)}) == n
        cap = max(len(t) for t,v in rows.values())
        assert n <= 2**cap
        checks += 3
        for k in range(cap+1):
            assert sum(len(rows[a,a][0]) <= k for a in range(n)) <= 2**k
            checks += 1
    # An unreachable branch must not inflate the actual message budget.
    p = ('left', 0, ('leaf', 1), eq_tree(8))
    assert all(run(p,a,b) == ((0,),1) for a,b in product(range(8),repeat=2))
    assert all(run(trunc(p,1),a,b) == run(p,a,b) for a,b in product(range(8),repeat=2))
    checks += 2
    print(f'PASS {checks} assertions; {trees} random protocol trees; {splices} same-path splice pairs; 32 equality controls; unreachable-depth control')


if __name__ == '__main__':
    main()
