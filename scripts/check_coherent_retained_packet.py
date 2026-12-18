"""Finite exact controls for source-grounded coherent packet completion."""
from itertools import product, permutations
from collections import Counter


def maps(n, m):
    return tuple(product(range(m), repeat=n))


def image(mask, table):
    out = 0
    for i, j in enumerate(table):
        if mask >> i & 1:
            out |= 1 << j
    return out


def preimage(mask, table):
    return sum(1 << i for i, j in enumerate(table) if mask >> j & 1)


def packets(sizes, edges):
    return {s for s in product(*(range(1, 1 << n) for n in sizes))
            if all(image(s[a], f) == s[b] for a, b, f in edges)}


def prune(sizes, edges):
    s = tuple((1 << n) - 1 for n in sizes)
    rounds = 0
    while True:
        t = list(s)
        for a, b, f in edges:
            t[b] &= image(s[a], f)
            t[a] &= preimage(s[b], f)
        t = tuple(t)
        if t == s:
            return s, rounds
        rounds += 1
        assert sum(x.bit_count() for x in t) < sum(x.bit_count() for x in s)
        s = t


def components(s, edges):
    # On the greatest coherent packet of a strongly connected diagram,
    # each restricted map is a bijection. Components of the lifted graph
    # therefore give minimal packets (one projection per context).
    graph = {(a, i): set() for a, m in enumerate(s)
             for i in range(m.bit_length()) if m >> i & 1}
    for a, b, f in edges:
        for i in range(len(f)):
            if (a, i) in graph:
                assert (b, f[i]) in graph
                graph[a, i].add((b, f[i]))
                graph[b, f[i]].add((a, i))
    todo = set(graph)
    out = []
    while todo:
        stack = [todo.pop()]
        part = [0] * len(s)
        while stack:
            a, i = stack.pop()
            part[a] |= 1 << i
            for y in graph[a, i] & todo:
                todo.remove(y)
                stack.append(y)
        out.append(tuple(part))
    return out


def union(parts, k):
    out = [0] * k
    for part in parts:
        for i, x in enumerate(part):
            out[i] |= x
    return tuple(out)


def verify(sizes, edges):
    sols = packets(sizes, edges)
    s, rounds = prune(sizes, edges)
    assert rounds <= sum(sizes)
    assert s == union(sols, len(sizes))
    assert all(image(s[a], f) == s[b] for a, b, f in edges)
    assert all(x == 0 for x in s) or all(s)
    for a, b, f in edges:
        assert s[a].bit_count() == s[b].bit_count()
        assert len({f[i] for i in range(len(f)) if s[a] >> i & 1}) == s[a].bit_count()
    atoms = components(s, edges)
    predicted = {union((p for p, take in zip(atoms, mask) if take), len(sizes))
                 for mask in product((False, True), repeat=len(atoms)) if any(mask)}
    assert predicted == sols
    minimal = {x for x in sols if not any(y != x and all(a & b == a for a, b in zip(y, x)) for y in sols)}
    assert minimal == set(atoms)
    atomic = {tuple(1 << i for i in x) for x in product(*(range(n) for n in sizes))
              if all(f[x[a]] == x[b] for a, b, f in edges)}
    assert atomic == {p for p in atoms if all(m.bit_count() == 1 for m in p)}
    # Adjoin only one compound value per context for each minimal packet.
    # Old singleton images are unchanged. New compound maps to compound.
    for p in atoms:
        if p in atomic:
            continue
        assert all(m.bit_count() > 1 for m in p)
        ext = [(a, b, f + (sizes[b],)) for a, b, f in edges]
        assert all(g[:sizes[a]] == f for (a,b,f), (_,_,g) in zip(edges,ext))
        ext_sols = [x for x in product(*(range(n+1) for n in sizes))
                    if all(f[x[a]] == x[b] for a,b,f in ext)]
        assert tuple(sizes) in ext_sols
        assert all(x == tuple(sizes) or all(i<n for i,n in zip(x,sizes)) for x in ext_sols)
    return (bool(atomic), bool(sols)), rounds


def run():
    hist = Counter()
    max_rounds = 0
    count = 0
    # Two forward arrows and one return: arbitrary ternary functions,
    # including noninjective maps, not just permutations.
    for p,q,r in product(maps(3,3),repeat=3):
        case,k=verify((3,3),((0,1,p),(0,1,q),(1,0,r)))
        hist[case]+=1; max_rounds=max(max_rounds,k); count+=1
    # Three-context binary cycle with parallel chord; arbitrary functions.
    for p,q,r,t in product(maps(2,2),repeat=4):
        case,k=verify((2,2,2),((0,1,p),(1,2,q),(2,0,r),(0,2,t)))
        hist[case]+=1; max_rounds=max(max_rounds,k); count+=1
    # Unequal carriers: cycle with a parallel chord.
    for p,q,r,t in product(maps(2,3),maps(3,2),maps(2,2),maps(2,2)):
        case,k=verify((2,3,2),((0,1,p),(1,2,q),(2,0,r),(0,2,t)))
        hist[case]+=1; max_rounds=max(max_rounds,k); count+=1
    # Reproduce prior reversible permutation diagram; packet-only iff no fixed point.
    ph=Counter()
    for p,q,u,v in product(permutations(range(3)),repeat=4):
        case,k=verify((3,3,3),((0,1,p),(0,2,q),(1,2,u),(2,1,v),(1,0,tuple(p.index(i) for i in range(3))),(2,0,tuple(q.index(i) for i in range(3)))))
        ph[case]+=1; max_rounds=max(max_rounds,k); count+=1
    assert ph=={(True,True):360,(False,True):936}
    hist.update(ph)
    # Original lossy-return counterexample has no coherent nonempty packet.
    assert prune((1,2),((0,1,(0,)),(0,1,(1,)),(1,0,(0,0))))[0]==(0,0)
    # Binary opposition: the unique minimal packet preserves both signs.
    edges=((0,1,(0,1)),(1,2,(0,1)),(2,0,(1,0)))
    assert packets((2,2,2),edges)=={(3,3,3)}
    # A single fresh element per context is necessary under strong connectivity.
    # Exhaust all possible fresh edge images and all extended assignments.
    good=0
    for extra in product(range(3),repeat=3):
        ext=[(a,b,f+(x,)) for (a,b,f),x in zip(edges,extra)]
        sol=[x for x in product(range(3),repeat=3) if all(f[x[a]]==x[b] for a,b,f in ext)]
        if sol:
            assert extra==(2,2,2) and sol==[(2,2,2)]
            good+=1
    assert good==1
    print('PASS diagrams:',count,'classification:',dict(sorted(hist.items())), 'max pruning rounds:',max_rounds)
    print('PASS prior reversible ternary:',dict(sorted(ph.items())))
    print('PASS lossy control and 27 one-fresh extension candidates')

if __name__=='__main__':
    run()

# Joint return separation: neither return is injective, but the tuple is.
returns = ((0,0,1), (0,1,0))
assert all(len(set(q)) < 3 for q in returns)
assert len(set(zip(*returns))) == 3
out = (0,1)
assert [x for x in range(2) if all(q[out[x]] == x for q in returns)] == [0]
assert [(x,y) for x,y in product(range(2),range(3))
        if out[x] == y and all(q[y] == x for q in returns)] == [(0,0)]
print('PASS jointly separating lossy return family')
