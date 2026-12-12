"""Independent finite checks for the §151 coupled original interface.
No general SAT lower-bound or ordinary-machine clock claim.
"""
from itertools import product
import sympy as sp


def step(u, x):
    v = []
    for j, a in enumerate(u):
        v.append((a + x) % 3 if j == 0 else
                 (a + x * v[-1] + int(a == x)) % 3)
    return tuple(v)


def partition(d):
    start = (0,) * d
    seen, states, edges = {start: 0}, [start], []
    for u in states:
        row = []
        for x in range(3):
            v = step(u, x)
            if v not in seen:
                seen[v] = len(states)
                states.append(v)
            row.append(seen[v])
        edges.append(row)
    labels = [int(i == 0) for i in range(len(states))]
    sizes = [len(set(labels))]
    while True:
        keys = {}
        new = [keys.setdefault((labels[i], *(labels[j] for j in edge)), len(keys))
               for i, edge in enumerate(edges)]
        sizes.append(len(keys))
        if sizes[-1] == sizes[-2]:
            return len(states), sizes[-1], len(sizes) - 2
        labels = new


def main():
    assert step(step((0, 0), 0), 1) == (1, 0)
    assert step(step((0, 0), 1), 0) == (1, 1)
    assert [step(z, 1) for z in [(0, 0), (1, 1)]] == [(1, 1), (2, 1)]
    assert [step(z, 1) for z in [(0, 1), (1, 0)]] == [(1, 0), (2, 2)]
    matrices = []
    for x in range(3):
        a = sp.zeros(9)
        for u in product(range(3), repeat=2):
            v = step(u, x)
            a[3 * v[0] + v[1], 3 * u[0] + u[1]] = 1
        matrices.append(a)
    rank = (matrices[1] * matrices[0] - matrices[0] * matrices[1]).rank()
    assert rank == 3
    for weight, expected in [(1, [2, 54, 1436, 556033152155]),
                             (2, [3, 192, 12526, 836111542242203])]:
        transfer = weight * matrices[0] + matrices[1] + matrices[2]
        for n, e in zip([3, 6, 9, 27], expected):
            out = transfer ** n * sp.eye(9)[:, 0]
            assert out[0] == e and sum(out) == (weight + 2) ** n
    for d, e in zip([1,2,3,4,5,6,7,8,9,12,15],
                    [3,8,20,46,96,192,370,686,1267,7043,35238]):
        reachable, classes, depth = partition(d)
        assert reachable == classes == e
        print(d, reachable, classes, depth)
    print('PASS: concrete history, exact commutator rank, eight weighted matrix checks, eleven partitions')


if __name__ == '__main__':
    main()
