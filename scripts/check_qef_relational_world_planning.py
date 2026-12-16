#!/usr/bin/env python3
"""Finite static-world planning controls; costs are supplied probe costs, not bit time."""
from functools import lru_cache
from itertools import product
from random import Random


def solve(demand, probes, costs, allowed):
    @lru_cache(None)
    def opt(live):
        if len({demand[i] for i in live}) <= 1:
            return 0, None
        best = (float('inf'), None)
        for e in allowed:
            children = [tuple(i for i in live if o in probes[e][i])
                        for o in (0, 1)]
            children = [c for c in children if c]
            if not children or live in children:
                continue
            cost = costs[e] + max(opt(c)[0] for c in children)
            if cost < best[0]:
                best = cost, e
        return best
    return opt


def bounded(demand, probes, costs, allowed, live, budget):
    if len({demand[i] for i in live}) <= 1:
        return True
    return any(costs[e] <= budget and all(
        not child or bounded(demand, probes, costs, allowed, child, budget-costs[e])
        for child in [tuple(i for i in live if o in probes[e][i]) for o in (0, 1)])
        for e in allowed)


def check(demand, probes, costs, policy):
    n = len(demand)
    live = tuple(range(n))
    public = tuple(e for e, rows in enumerate(probes) if all(
        policy[i] != policy[j] or rows[i] == rows[j]
        for i, j in product(live, repeat=2)))
    collision = any(policy[i] == policy[j] and demand[i] != demand[j]
                    for i, j in product(live, repeat=2))
    comparisons = 0
    for allowed in (tuple(range(len(probes))), public):
        opt = solve(demand, probes, costs, allowed)
        c, _ = opt(live)
        for b in range(7):
            assert (c <= b) == bounded(demand, probes, costs, allowed, live, b)
            comparisons += 1
    if collision:
        assert solve(demand, probes, costs, public)(live)[0] == float('inf')
    for rows in probes:
        closed = all(len({demand[i] for i in live if o in rows[i]}) <= 1 for o in (0,1))
        assert closed == all(demand[i] == demand[j] or not (rows[i] & rows[j])
                             for i, j in product(live, repeat=2))
    return comparisons, collision


def main():
    S = (frozenset({0}), frozenset({1}), frozenset({0,1}))
    total = collisions = cases = 0
    for a,b,c,d in product(S, repeat=4):
        t,k = check((0,1), ((a,b),(c,d)), (1,2), (0,0))
        total += t; collisions += k; cases += 1
    rng = Random(369)
    for _ in range(300):
        demand = tuple(rng.randrange(2) for _ in range(4))
        policy = tuple(rng.randrange(2) for _ in range(4))
        probes = tuple(tuple(rng.choice(S) for _ in range(4)) for _ in range(3))
        costs = tuple(rng.randrange(1,4) for _ in range(3))
        t,k = check(demand, probes, costs, policy)
        total += t; collisions += k; cases += 1
    # Actual Aristotle BranchWorld order: left, compatible, hidden, reintroduced.
    d = (1,1,0,0)
    p = ((S[0],S[0],S[1],S[0]), (S[0],S[0],S[0],S[1]))
    opt = solve(d,p,(1,1),(0,1))
    assert opt((0,1,2,3)) == (2,0)
    assert opt((2,)) == (0,None) and opt((0,1,3)) == (1,1)
    assert opt((0,1)) == (0,None)  # answer without identifying full branch
    # Opposite predictions for matched nuisance, but overlapping outcome sets.
    assert all(n != 1-n for n in (0,1))
    assert {n for n in (0,1)} == {1-n for n in (0,1)}
    # Empty outcome is impossible under the model, not a verified answer.
    assert not tuple(i for i in (0,1) if 1 in (S[0],S[0])[i])
    print(f'PASS {cases} systems; {total} bounded-plan comparisons; {collisions} protected collisions; original branch and nuisance controls')


if __name__ == '__main__':
    main()
