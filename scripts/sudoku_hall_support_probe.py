#!/usr/bin/env python3
"""Independent finite arithmetic control, not the native Rust execution.
Enumerate every 4x4 Boolean bipartite graph and compare alternating reach
cuts against every perfect matching. No third-party dependencies.
"""
from itertools import permutations

ps = list(permutations(range(4)))
feasible = deficient = pruned = removed = 0
for code in range(65536):
    g = [(code >> (4*i)) & 15 for i in range(4)]
    own = [None]*4

    def bits(b):
        return [i for i in range(4) if b >> i & 1]

    def aug(i, seen, cs):
        cs.add(i)
        for d in bits(g[i]):
            if d in seen:
                continue
            seen.add(d)
            if own[d] is None or aug(own[d], seen, cs):
                own[d] = i
                return True
        return False

    ok = True
    for i in range(4):
        ds, cs = set(), set()
        if not aug(i, ds, cs):
            assert {d for j in cs for d in bits(g[j])} == ds and len(ds) < len(cs)
            ok = False
            break
    actual = [0]*4
    exists = False
    for p in ps:
        if all(g[i] >> d & 1 for i, d in enumerate(p)):
            exists = True
            for i, d in enumerate(p):
                actual[i] |= 1 << d
    assert ok == exists
    if not ok:
        deficient += 1
        continue
    feasible += 1
    reach = [(1 << i) | sum(1 << own[d] for d in bits(g[i]) if own[d] != i)
             for i in range(4)]
    for j in range(4):
        for i in range(4):
            if reach[i] >> j & 1:
                reach[i] |= reach[j]
    result = g.copy()
    for s in set(reach):
        ds = 0
        for i in bits(s):
            ds |= g[i]
        assert ds.bit_count() == s.bit_count()
        for i in range(4):
            if not s >> i & 1:
                result[i] &= ~ds
    assert result == actual, (g, result, actual)
    if g != result:
        pruned += 1
        removed += sum((a ^ b).bit_count() for a, b in zip(g, result))
print(f"graphs=65536 feasible={feasible} deficient={deficient} pruned={pruned} removed={removed}; exact support agreement")
