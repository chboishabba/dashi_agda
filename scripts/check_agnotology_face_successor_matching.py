#!/usr/bin/env python3
"""Finite synthetic face-code and successor-matching controls; not kernel acceptance."""
from itertools import product


def main():
    # Two unrelated local-boundary codes; face 0 reciprocal, 1 coercive, 2 unresolved.
    states = tuple(product(range(2), range(3)))
    def successors(w, a):
        b, f = w
        return {(b, f)} if a == 0 else ({(b, 0), (b, 1)} if f == 2 else set())
    checks = 0
    for l, r, a in product(states, states, range(2)):
        if l[1] == r[1]:
            assert {v[1] for v in successors(l,a)} == {v[1] for v in successors(r,a)}
            checks += 1
    assert checks == 24
    def language(w, trace):
        reachable = {w}
        for a in trace:
            reachable = {v for u in reachable for v in successors(u,a)}
        return {v[1] for v in reachable}
    traces = [t for d in range(9) for t in product(range(2), repeat=d)]
    n = 0
    for l, r in product(states, repeat=2):
        if l[1] != r[1]:
            continue
        for t in traces:
            assert language(l,t) == language(r,t)
            n += 1
    assert n == 6132
    assert not language((0,0),(1,)) and language((0,2),(1,)) == {0,1}
    # All one-action relations on three states, all binary codes/queries.
    # For each certified partition check outcome sets on traces of length 0..5.
    tested = certified = comparisons = 0
    for mask in range(512):
        succ = [{j for j in range(3) if mask & (1 << (3*i+j))} for i in range(3)]
        reach = [{i} for i in range(3)]
        layers = [reach]
        for _ in range(5):
            reach = [{j for k in s for j in succ[k]} for s in reach]
            layers.append(reach)
        for code, query in product(product(range(2), repeat=3), repeat=2):
            tested += 1
            eq = [(i,j) for i,j in product(range(3),repeat=2) if code[i]==code[j]]
            if not all(query[i]==query[j] and {code[k] for k in succ[i]}=={code[k] for k in succ[j]} for i,j in eq):
                continue
            certified += 1
            for layer in layers:
                for i,j in eq:
                    assert {query[k] for k in layer[i]} == {query[k] for k in layer[j]}
                    comparisons += 1
    assert tested == 32768
    print(f'PASS {checks} face one-step pairs; {n} face trace pairs; two distinct reconsider outcomes; boundary availability defect')
    print(f'PASS {tested} relation/code/query configurations; {certified} certified; {comparisons} trace comparisons')

if __name__ == '__main__':
    main()
