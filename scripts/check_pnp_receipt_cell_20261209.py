"""Independent finite checks of live proof closure and publication identity.
No SAT solver, native kernel, or machine-clock claim is made here.
"""
from itertools import product


def reachable(graph, roots):
    seen = set()
    todo = list(roots)
    while todo:
        i = todo.pop()
        if i not in seen:
            seen.add(i)
            todo.extend(graph[i])
    return seen


def compact(graph, roots):
    cells, ids = [], {}

    def pack(i):
        if i not in ids:
            edges = tuple(pack(j) for j in graph[i])
            ids[i] = len(cells)
            cells.append((i, edges))
        return ids[i]

    return cells, [pack(i) for i in roots], ids


closure_checks = retained_edges = shared = 0
for n in range(1, 6):
    edges = [(i, j) for i in range(n) for j in range(i)]
    for mask in range(1 << len(edges)):
        graph = [[] for _ in range(n)]
        for k, (i, j) in enumerate(edges):
            if mask >> k & 1:
                graph[i].append(j)
        for rootmask in range(1 << n):
            roots = [i for i in range(n) if rootmask >> i & 1]
            cells, remapped, ids = compact(graph, roots)
            assert set(ids) == reachable(graph, roots)
            assert [cells[r][0] for r in remapped] == roots
            for k, (i, kids) in enumerate(cells):
                assert all(j < k for j in kids)
                assert [cells[j][0] for j in kids] == graph[i]
                retained_edges += len(kids)
            # Two independently demanded roots may share a child cell.
            if sum(len(reachable(graph, [r])) for r in roots) > len(cells):
                shared += 1
            closure_checks += 1

# Recycled slots are represented by (slot, generation) rather than slot.
# If a slot's mask changes it must have a fresh publication identity.
family_checks = hits = aliased_hits = 0
states = list(product([None, 0, 1, 2, 3], repeat=3))
for old, new in product(states, repeat=2):
    for p in range(4):
        if any(c is not None and c & p == c for c in old):
            continue
        for v in (1, 2):
            if p & v:
                continue
            q = p | v
            full = [i for i, c in enumerate(new) if c is not None and c & q == c]
            delta = [i for i, c in enumerate(new) if c is not None
                     and (c & v or old[i] != c) and c & q == c]
            assert full == delta
            # A hit without the newly selected coordinate cannot be an old
            # surviving logical cell, even if the physical slot is unchanged.
            for i in full:
                if not (new[i] & v) and old[i] is not None:
                    assert old[i] != new[i]
                    aliased_hits += 1
            hits += len(full)
            family_checks += 1

print(dict(closure_checks=closure_checks, retained_edges=retained_edges,
           shared_closures=shared, family_checks=family_checks,
           hits=hits, aliased_hits=aliased_hits))
