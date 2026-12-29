#!/usr/bin/env python3
"""DASHI TG159. Exact local C3 actors on the periodic Q8 Wilson fixture.

Reuses check_ym_original_c3_weighted_wilson_q8.py and TG156–158 at
7a902b23. The local permutation and bounds are DASHI extensions.
Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445.
Finite nonabelian check only. No continuum or spectral gap assertion.
"""
from itertools import combinations, product
from random import Random

import sympy as sp

from check_ym_original_c3_weighted_wilson_q8 import (
    BONDS, Q8, SITES, c3axis, c3field, c3site, gaugetransform, inv, mm,
    plaquette, realtrace, shift,
)


def rotate(edge):
    x, i = edge
    return c3site(x), c3axis(i)


def orbit(item, step):
    return item, step(item), step(step(item))


def corners(x, i, j):
    return (x, i), (shift(x, i), j), (shift(x, j), i), (x, j)


def charge(x, u):
    # Eisenstein integer a + b*zeta for a rotated plaquette combination.
    a, b, c = (realtrace(plaquette(u, x, i, c3axis(i))) for i in (1, 2, 3))
    return a - c, b - c


def private_actor(u, times):
    """Cycle three plaquettes via their private second links."""
    out = u.copy()
    for t in times:
        x = (t, 0, 0, 0)
        for i in (1, 2, 3):
            j = c3axis(i)
            a, e, b, c = corners(x, i, j)
            target = plaquette(u, x, j, c3axis(j))
            out[e] = mm(inv(u[a]), target, u[c], u[b])
    return out


def distance(x):
    return sum(min(i, 4 - i) for i in x[1:])


def rooted_paths():
    """Select one inward edge per non-root vertex in each radius-two ball."""
    tree = {}
    for x in SITES:
        if not 0 < distance(x) <= 2 or x in tree:
            continue
        assert len(set(orbit(x, c3site))) == 3
        i = next(j for j in (1, 2, 3) if x[j])
        if x[i] == 3:
            y, edge, forward = shift(x, i), (x, i), True
        else:
            y = tuple(v - (k == i) for k, v in enumerate(x))
            edge, forward = (y, i), False
        for a, b, e in zip(orbit(x, c3site), orbit(y, c3site), orbit(edge, rotate)):
            assert distance(b) == distance(a) - 1
            tree[a] = b, e, forward
    return tree


TREE = rooted_paths()
TREE_EDGES = {e for _, e, _ in TREE.values()}
INNER = {e for e in BONDS if e[1] and distance(e[0]) <= 2
         and distance(shift(*e)) <= 2}
CHORDS = INNER - TREE_EDGES


def ball_actor(u, times):
    """Cycle rooted non-tree links. Tree, exterior and cut stay fixed."""
    path = {x: (1, 0) for x in SITES if distance(x) == 0}
    for x in sorted(TREE, key=distance):
        y, e, forward = TREE[x]
        path[x] = mm(u[e] if forward else inv(u[e]), path[y])
    out = u.copy()
    for e in CHORDS:
        if e[0][0] in times:
            a, b = e[0], shift(*e)
            loop = mm(inv(path[c3site(a)]), u[rotate(e)], path[c3site(b)])
            out[e] = mm(path[a], loop, inv(path[b]))
    return out


def residual_plaquettes(actor):
    """Spatial plaquettes possibly changed after cancelling permuted terms."""
    moved = ({corners((0, 0, 0, 0), i, c3axis(i))[1] for i in (1, 2, 3)}
             if actor == private_actor else {e for e in CHORDS if e[0][0] == 0})
    residual = set()
    for x in SITES:
        if x[0]:
            continue
        for i, j in combinations((1, 2, 3), 2):
            edges = set(corners(x, i, j))
            permuted = (distance(x) == 0 if actor == private_actor else edges <= INNER)
            if not permuted and moved & edges:
                residual.add((x, i, j))
    return moved, residual


def trace(u, p):
    return realtrace(plaquette(u, *p)) // 2


def check_chords(u, w, moved, residual, electric, step):
    # Normalized SU(2) deficit s = 1 - Re Tr(P)/2 is half the
    # squared chord. On Q8 only 0, 1 and 2 occur.
    root = (0, 0, 0, 0)
    selected = {corners(root, i, c3axis(i))[1]: (root, i, c3axis(i))
                for i in (1, 2, 3)}
    for p in [*residual, *electric]:
        hit = moved.intersection(corners(*p))
        if not hit:
            assert trace(u, p) == trace(w, p)
            continue
        assert len(hit) == 1
        e, = hit
        old = [1 - trace(u, q) for q in (p, selected[e], selected[step(e)])]
        new = 1 - trace(w, p)
        # Exact sum of roots in Z[sqrt(2)], compared after squaring.
        n, m = old.count(1), old.count(2)
        assert new <= n*n + 2*m*m or (new - n*n - 2*m*m)**2 <= 8*n*n*m*m
        assert new <= 9 * max(old)


def check_two_hits(u, moved, electric):
    w = private_actor(u, (0, 1))
    touched = 0
    for p in electric:
        if not moved.intersection(corners(*p)):
            continue
        touched += 1
        i = next(j for j in (1, 2, 3) if c3axis(j) == p[2])
        old = [1 - trace(u, p)]
        for t in (0, 1):
            for k in (i, c3axis(i)):
                old.append(1 - trace(u, ((t, 0, 0, 0), k, c3axis(k))))
        new = 1 - trace(w, p)
        n, m = old.count(1), old.count(2)
        assert new <= n*n + 2*m*m or (new - n*n - 2*m*m)**2 <= 8*n*n*m*m
        assert new <= 25 * max(old)
    assert touched == 3


def check_axial_variance():
    # For S^3 Haar with a linear tilt t, verify the integration by parts
    # multiplier and the two nonnegative slack decompositions.
    y, z, t = sp.symbols('y z t', real=True)
    weight = sp.sqrt(1 - y*y) * sp.exp(t*y)
    score = lambda x: 3*x - t*(1 - x*x)
    assert sp.simplify(sp.diff((1-y*y)*weight, y) + score(y)*weight) == 0
    # Expectation of score(Y)*Y - (1-Y^2) vanishes.
    assert sp.expand((4+t)*(1-y*y) - 3 + score(y)*y - (1-y*y)
                     - t*(1-y)*(1-y*y)) == 0
    assert sp.expand((3+2*t)*(y-z)**2 - (score(y)-score(z))*(y-z)
                     - t*(2-y-z)*(y-z)**2) == 0
    assert sp.factor(1/(4+t) - 3/((4+t)*(3+2*t))) == 2*t/((4+t)*(3+2*t))


def check_actor(actor, rng):
    moved, residual = residual_plaquettes(actor)
    if actor == private_actor:
        assert (len(moved), len(residual)) == (3, 9)
    spatial = [(x, i, j) for x in SITES if not x[0]
               for i, j in combinations((1, 2, 3), 2)]
    electric = [(x, 0, i) for x in SITES if not x[0] for i in (1, 2, 3)]
    root = (0, 0, 0, 0)
    changed_action = changed_mark = nonzero = 0
    for _ in range(24):
        u = {e: rng.choice(Q8) for e in BONDS}
        gauge = {x: rng.choice(Q8) for x in SITES}
        w = actor(u, (0,))
        if actor == private_actor:
            check_two_hits(u, moved, electric)
            check_chords(u, w, moved, residual, electric, rotate)
            check_chords(u, actor(w, (0,)), moved, residual, electric, lambda e: rotate(rotate(e)))
        assert all(u[e] == w[e] for e in u.keys() - moved)
        assert actor(actor(w, (0,)), (0,)) == u
        assert actor(gaugetransform(u, gauge), (0,)) == gaugetransform(w, gauge)
        assert actor(c3field(u), (0,)) == c3field(w)
        # V = inverse global rotation followed by W on each spatial slice.
        def spectator(field):
            return c3field(c3field(actor(field, range(4))))

        v = spectator(u)
        assert spectator(spectator(v)) == u
        assert charge(root, v) == charge(root, u)
        a, b = charge(root, u)
        assert charge(root, w) == (b - a, -a)
        nonzero += bool(a or b)
        changed_mark += any(trace(v, p) != trace(u, p) for p in residual)
        # Twice the first-row log-weight change in units of beta.
        spatial_delta = sum(trace(w, p) - trace(u, p) for p in spatial)
        assert spatial_delta == sum(trace(w, p) - trace(u, p) for p in residual)
        electric_delta = sum(trace(w, p) - trace(u, p) for p in electric)
        assert abs(spatial_delta + 2 * electric_delta) <= 2 * (len(residual) + 2 * len(moved))
        changed_action += spatial_delta != 0
    assert changed_action and changed_mark and nonzero
    print(actor.__name__, "24 fields, changed spatial action", changed_action,
          "changed boundary mark", changed_mark, "row exponent", len(residual) + 2 * len(moved))


def run():
    check_axial_variance()
    rng = Random(158159)
    for actor in (private_actor, ball_actor):
        check_actor(actor, rng)
    # Exhaust all 512 private triplets at fixed noncommuting background.
    u = {e: rng.choice(Q8) for e in BONDS}
    edges = sorted(residual_plaquettes(private_actor)[0])
    images = set()
    for values in product(Q8, repeat=3):
        u.update(zip(edges, values))
        w = private_actor(u, (0,))
        images.add(tuple(w[e] for e in edges))
    assert len(images) == len(Q8) ** 3
    # If min/max = r, the conditional charged amplitude is at most
    # (1-r)/(1+2r). Check squared modulus and the order-three affinity.
    for a, b, c in product(range(1, 21), repeat=3):
        lo, hi = min(a, b, c), max(a, b, c)
        norm = a*a + b*b + c*c
        cross = a*b + b*c + c*a
        assert (norm - cross) * (hi + 2*lo)**2 <= (a+b+c)**2 * (hi-lo)**2
        assert cross * (hi*hi + 2*lo*lo) >= norm * lo * (2*hi + lo)
    print("PASS 512 private triplets and 8000 positive C3 orbits")


if __name__ == "__main__":
    run()
