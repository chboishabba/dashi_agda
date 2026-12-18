"""DASHI reconstruction, base 4a782721. See Docs/proofs/GliderIndexTriangle.md.
Motivation from supplied images attributed to Jim Santsaver, Max and Ryan
Hendrix. The scores and transport tests below are DASHI extensions.
"""
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO
from itertools import permutations, product
import json
import check_hecke_glider_tiles as tiles
from check_glider_shtuka import register, mul, divide

LABELS = (1, 2, 3, 6)  # possible gcds at the target 72, carried as side data
I = tuple(range(len(LABELS)))


def chart(n):
    """Local addresses are ranks in the sorted polynomial register image."""
    return tuple(sorted(mul(register(tiles.index(n)), register(tiles.index(g)))
                        for g in LABELS))


def read(n, value):
    q, rem = divide(value, register(tiles.index(n)))
    if rem:
        raise ValueError('invalid local register')
    g = tiles.recover_index(q)
    if g not in LABELS:
        raise ValueError('invalid shared label')
    return g


def matrix(p):
    return tuple(tuple(int(p[i] == j) for j in I) for i in I)


def mm(a, b):
    return tuple(tuple(sum(a[i][j]*b[j][k] for j in I) for k in I) for i in I)


def triangle(a, b, c):
    return sum(a[i][j]*b[j][k]*c[k][i] for i, j, k in product(I, repeat=3))


def audit(edges, charts):
    # All indices below are local. Decode before testing the shared label.
    p, q, r = edges
    assert all(tuple(sorted(e)) == I for e in edges)
    assert all(tuple(sorted(row)) == LABELS for row in charts)
    closed = diagonal = joint = 0
    for i in I:
        j, k = p[i], q[p[i]]
        end = r[k]
        same = charts[0][i] == charts[1][j] == charts[2][k]
        returns = charts[3][end] == charts[0][i]
        closed += returns
        diagonal += same
        joint += same and returns
    return closed, diagonal, joint


def fire(marking, stage, src, dst):
    """A transition consumes one available token and produces one downstream."""
    if marking[stage, src] <= 0:
        raise ValueError('disabled transition')
    marking[stage, src] -= 1
    marking[stage+1, dst] += 1


def verify():
    identity = (LABELS,)*4
    perms = tuple(permutations(I))
    matrices = {p: matrix(p) for p in perms}
    pairs = {(p, q): mm(matrices[p], matrices[q]) for p, q in product(perms, repeat=2)}
    hist = Counter()
    repaired = {}
    paths = {i: set() for i in I}
    for edges in product(perms, repeat=3):
        p, q, r = edges
        score = audit(edges, identity)
        hist[score] += 1
        if score[0] == 4:
            # Prefix maps specify both internal wires for every source.
            second = tuple(q[p[i]] for i in I)
            inverse = tuple(second.index(i) for i in I)
            decoded = (p, tuple(second[p.index(i)] for i in I), inverse)
            assert decoded == edges
            assert (p, second) not in repaired
            repaired[p, second] = decoded
            for i in I:
                paths[i].add((p[i], second[i]))
        # tr(ABC) counts fixed points for permutation matrices.
        tr = sum(pairs[p, q][i][j]*matrices[r][j][i] for i, j in product(I, repeat=2))
        assert tr == score[0]
        # Marking equality can hold even if individual trajectories are wrong.
        assert Counter(r[q[p[i]]] for i in I) == Counter(I)
    assert sum(hist.values()) == 13824
    assert sum(v for (c, d, j), v in hist.items() if c == 4) == 576
    assert hist[4, 4, 4] == 1
    assert len(repaired) == 576 and all(len(s) == 16 for s in paths.values())
    swap = (1, 0, 3, 2)
    assert audit((swap, swap, I), identity) == (4, 0, 0)
    assert audit((I, I, swap), identity) == (0, 4, 0)
    # A dense contraction checks more than the permutation special case.
    a, b, c = (tuple(tuple(((i+2)*(j-s)+s) % 7 - 3 for j in I) for i in I) for s in (1, 2, 3))
    abc = mm(mm(a, b), c)
    assert triangle(a, b, c) == triangle(b, c, a) == sum(abc[i][i] for i in I)
    assert triangle(a, b, c) != triangle(a, c, b)
    # The copy tensor has just four nonzero entries on the same three labels.
    assert sum(i == j == k for i, j, k in product(I, repeat=3)) == 4
    # A conserved total permits a many-to-one transition too.
    marking = Counter({(0, i): 1 for i in I})
    for i in I:
        fire(marking, 0, i, 0)
    assert sum(marking.values()) == 4 and marking[1, 0] == 4
    try:
        fire(marking, 0, 0, 1)
    except ValueError:
        pass
    else:
        raise AssertionError('spent token accepted')


def attach(rows):
    assert tuple(row['n'] for row in rows) == tiles.PATH
    charts, edges = [], []
    for epoch, row in enumerate(rows):
        n = row['n']
        values = chart(n)[::-1] if epoch % 2 else chart(n)
        labels = tuple(read(n, v) for v in values)
        if epoch:
            edge = tuple(values.index(mul(v, row['multiplier'])) for v in previous)
            edges.append(edge)
        else:
            edge = I
        charts.append(labels)
        row['binding'] = dict(epoch=epoch, values=values, labels=labels, edge=edge)
        previous = values
    assert audit(edges, charts) == (4, 4, 4)
    # Return is measured after chart conversion, not equality of raw registers.
    assert chart(6) != chart(72)
    endpoint = tuple(charts[0].index(g) for g in charts[3])
    p, q, r = edges
    assert triangle(matrix(p), matrix(q), matrix(tuple(endpoint[r[i]] for i in I))) == 4
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    verify()
    buf = StringIO()
    with redirect_stdout(buf):
        tiles.main()
    print(json.dumps(attach(json.loads(buf.getvalue()))))
