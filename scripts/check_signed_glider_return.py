"""DASHI extension of PR 93 and d2d391cb. See Docs/proofs/SignedGliderReturn.md.
Uses the original NumPy torus, SSP15 Conway seed and index-triangle matrix code.
"""
from collections import Counter
from itertools import product
import numpy as np
import ternary_life_game as life
from check_ssp15_life_compiler_20261212 import G, step as conway, shift
from check_glider_index_triangle import mm

CLASSIC = life.Rule(birth=(3,), survive=(2, 3), tie_mode="hold")
SIGNS = tuple(product((-1, 1), repeat=5))


def bit_step(live, positive):
    """Binary planes for occupation and positive sign, on the same torus."""
    def count(mask):
        return sum(np.roll(mask.astype(np.int8), (i, j), (0, 1))
                   for i, j in product((-1, 0, 1), repeat=2) if (i, j) != (0, 0))
    total = count(live)
    birth = ~live & (total == 3)
    keep = live & ((total == 2) | (total == 3))
    return keep | birth, (keep & positive) | (birth & (count(positive) >= 2))


def local_check():
    # All 3^9 patches, separated by a stride of three on the torus.
    patches = np.array(list(product((-1, 0, 1), repeat=9)), dtype=np.int8)
    grid = patches.reshape(-1, 3)
    ternary = life.step(grid, CLASSIC)[1::3, 1]
    mask, sign = bit_step(grid != 0, grid > 0)
    assert np.array_equal(ternary, np.where(sign, 1, -mask.astype(np.int8))[1::3, 1])
    assert (sign <= mask).all()
    # Odd multipliers and the low-bit test make hash and checker identical.
    for t in range(4):
        assert np.array_equal(life.tie_field((17,17), 'hash', t),
                              life.tie_field((17,17), 'checker', t))


def phases():
    board = G
    for _ in range(4):
        source = sorted(board)
        board = conway(board)
        wiring = []
        for cell in sorted(board):
            if cell in source:
                wiring.append((source.index(cell),))
            else:
                ns = tuple(i for i, p in enumerate(source)
                           if max(abs(x-y) for x, y in zip(p, cell)) == 1)
                assert len(ns) == 3
                wiring.append(ns)
        yield wiring
    assert board == shift(G, 1, 1)


def advance(signs, wiring):
    return tuple(1 if sum(signs[i] for i in parents) > 0 else -1
                 for parents in wiring)


def seed(signs):
    grid = np.zeros((17,17), dtype=np.int8)
    for (x, y), s in zip(sorted(G), signs):
        grid[y+6, x+6] = s
    return grid


def jump(signs, ticks, wiring):
    """Exact signed glider at a nonnegative tick on this 17x17 torus."""
    if ticks < 0:
        raise ValueError('negative time')
    periods, phase = divmod(ticks, 4)
    if periods:
        for link in wiring:
            signs = advance(signs, link)
    support = G
    for link in wiring[:phase]:
        signs = advance(signs, link)
        support = conway(support)
    out = np.zeros((17,17), dtype=np.int8)
    for (x,y), state in zip(sorted(support), signs):
        out[(y+6+periods)%17, (x+6+periods)%17] = state
    return out


def check_return():
    wiring = list(phases())
    table = {}
    images = [set() for _ in wiring]
    for signs in SIGNS:
        grid = seed(signs)
        support = G
        state = signs
        for t, link in enumerate(wiring):
            grid = life.step(grid, CLASSIC, t)
            support = conway(support)
            state = advance(state, link)
            images[t].add(state)
            assert np.count_nonzero(grid) == len(support) == 5
            assert tuple(grid[y+6, x+6] for x, y in sorted(support)) == state
        # Include time zero, all phases and a full torus wrap.
        trajectory = life.rollout(seed(signs), 75, CLASSIC)
        for time, expected in enumerate(trajectory):
            assert np.array_equal(jump(signs, time, wiring), expected)
        assert np.array_equal(jump(signs, 4+68*10**20, wiring), grid)
        table[signs] = state
        target = np.roll(seed(state), (1,1), (0,1))
        assert np.array_equal(grid, target)
        assert np.array_equal(life.rollout(grid, 4, CLASSIC)[-1],
                              np.roll(target, (1,1), (0,1)))
        for rule in (life.Rule(), life.Rule(tie_mode='hold')):
            other = life.rollout(seed(signs), 4, rule)[-1]
            assert not np.array_equal(other != 0, target != 0)
    assert list(map(len, images)) == [20,12,8,4]
    fibres = Counter(table.values())
    assert sorted(fibres.values()) == [2,2,14,14]
    assert all(table[t] == t for t in table.values())
    assert set(fibres) == {(a,b,a,b,b) for a,b in product((-1,1), repeat=2)}
    # Minimal sufficient observation for all signed frames from tick four.
    decode = {(a,b):(a,b,a,b,b) for a,b in product((-1,1), repeat=2)}
    assert all(decode[t[:2]] == t for t in table.values())
    print("phase images", list(map(len, images)), "preimage sizes", sorted(fibres.values()))


def bracket_check():
    # Column convention on a single 4-dimensional rational space.
    def perm(p):
        return tuple(tuple(int(p[j] == i) for j in range(4)) for i in range(4))
    a, b, c = map(perm, [(1,0,2,3), (0,2,1,3), (2,0,1,3)])
    assert mm(mm(a,b),c) == perm(range(4))
    # The (0,2) entry vanishes throughout their linear span.
    assert all(m[0][2] == 0 for m in (a,b,c))
    assert mm(a,b)[0][2]-mm(b,a)[0][2] == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions required')
    local_check()
    check_return()
    bracket_check()
    print('19683 local two-plane comparisons and commutator control passed')
