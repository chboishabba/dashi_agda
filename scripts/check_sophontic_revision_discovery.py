"""Finite mirror: exact revision search, acquisition counts, and negative controls."""
from itertools import product
from random import Random

B3 = tuple(product((False, True), repeat=3))
B9 = tuple(product(B3, repeat=3))
ZERO = B3[0]
ONE = B3[-1]


def mask(old, permit, proposal):
    return tuple(p if allowed else o for o, allowed, p in zip(old, permit, proposal))


def mask9(old, permit, proposal):
    return tuple(mask(o, a, p) for o, a, p in zip(old, permit, proposal))


def edits(old, new):
    return tuple((3 * i + j, old[i][j]) for i in range(3) for j in range(3)
                 if old[i][j] != new[i][j])


def collective(p):
    return 6 if p == ONE else 10 + 2 * sum(p)


def solve(tables, residual, old, permit):
    """Query each distinct local entry once, then check the coupling.

    tables are complete declared loss tables, not ground-truth oracles.
    Count table acquisitions and residual queries separately. The returned
    optimum is over the licensed image; ties choose first in block order.
    """
    def local_table(table, o, a):
        acquired = {}
        result = {}
        for p in B3:
            q = mask(o, a, p)
            if q not in acquired:
                acquired[q] = table[q]
            result[p] = acquired[q]
        return result, len(acquired)
    entries = tuple(local_table(table, o, a)
                    for table, o, a in zip(tables, old, permit))
    local = tuple(table for table, _ in entries)
    proposal = tuple(min(B3, key=table.__getitem__) for table in local)
    evaluated = {}
    def penalty(p):
        q = mask9(old, permit, p)
        if q not in evaluated:
            value = residual(q)
            assert value >= 0
            evaluated[q] = value
        return evaluated[q]
    def base(p):
        return sum(table[q] for table, q in zip(local, p))
    initial_penalty = penalty(proposal)
    if initial_penalty != 0:
        upper = base(proposal) + initial_penalty
        def clipped(p):
            return upper if base(p) >= upper else base(p) + penalty(p)
        best = min(B9, key=clipped)
        if clipped(best) < upper:
            proposal = best
        route = 'screened'
    else:
        route = 'zero-residual'
    return mask9(old, permit, proposal), route, sum(count for _, count in entries), len(evaluated)


def main():
    # Single-bit descent misses the independently supplied collective face cost.
    assert all(collective(p) > collective(ZERO) for p in B3 if sum(p) == 1)
    assert min(B3, key=collective) == ONE and collective(ONE) < collective(ZERO)
    # Face-specific source costs cannot be inferred from the same initial gates.
    cooperative = {p: collective(p) for p in B3}
    noncooperative = {p: 2 * sum(p) for p in B3}
    assert min(B3, key=cooperative.__getitem__) != min(B3, key=noncooperative.__getitem__)
    # Exact additive shortcut versus cross-block negative control.
    tables = (cooperative, cooperative, cooperative)
    old = (ZERO,) * 3
    permit = (ONE,) * 3
    a, route, local, res = solve(tables, lambda q: 0, old, permit)
    assert a == (ONE,) * 3 and (route, local, res) == ('zero-residual', 24, 1)
    cross = lambda q: 40 if q == (ONE,) * 3 else 0
    b, route, local, res = solve(tables, cross, old, permit)
    assert b != a and (route, local, res) == ('screened', 24, 512)
    steep = tuple({p: 100 * sum(p) for p in B3} for _ in range(3))
    c, route, local, res = solve(steep, lambda q: 1, old, permit)
    assert c == old and (route, local, res) == ('screened', 24, 1)
    rng = Random(369)
    cases = 256
    candidate_checks = locked_checks = audit_checks = shortcut = complete = 0
    local_queries = residual_queries = 0
    for k in range(cases):
        old = rng.choice(B9)
        permit = rng.choice(B9) if k % 3 else (ONE,) * 3
        tables = tuple({p: rng.randrange(20) for p in B3} for _ in range(3))
        residual_table = {p: 0 if k % 2 == 0 else rng.randrange(12) for p in B9}
        residual = residual_table.__getitem__
        chosen, route, local, res = solve(tables, residual, old, permit)
        local_queries += local
        residual_queries += res
        shortcut += route == 'zero-residual'
        complete += route == 'screened'
        def loss(q):
            return sum(table[p] for table, p in zip(tables, q)) + residual(q)
        for proposal in B9:
            q = mask9(old, permit, proposal)
            assert loss(chosen) <= loss(q)
            candidate_checks += 1
        for i, j in product(range(3), repeat=2):
            if not permit[i][j]:
                assert chosen[i][j] == old[i][j]
                locked_checks += 1
        log = edits(old, chosen)
        restored = [list(q) for q in chosen]
        for cell, previous in log:
            restored[cell // 3][cell % 3] = previous
        assert tuple(map(tuple, restored)) == old
        audit_checks += 1
    print(f'{cases} objective instances, {candidate_checks} global competitor checks, '
          f'{locked_checks} locked-position checks, {audit_checks} audit reversals')
    print(f'{shortcut} shortcut routes, {complete} screened routes, '
          f'{local_queries} distinct local table entries, {residual_queries} distinct residual queries')
    print('collective trap, independent face, 24-entry shortcut and 512-entry worst case and nonzero-residual one-query screen PASS')


if __name__ == '__main__':
    main()
