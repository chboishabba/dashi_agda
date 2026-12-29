#!/usr/bin/env python3
"""Exact affine orbit as translation cosets. No point enumeration in acquire.
The finite linear-image traversal is capped; an unfinished traversal is unknown.
Signed words refer to invertible normalized root loops, not arbitrary fine edges.
"""
from itertools import product
import numpy as np


def inverse(A):
    n = len(A)
    R = np.column_stack((A, np.eye(n, dtype=np.int64))) % 3
    for j in range(n):
        k = next((k for k in range(j, n) if R[k, j]), None)
        if k is None:
            raise ValueError('noninvertible normalized generator')
        R[[j, k]] = R[[k, j]]
        R[j] = R[j] * R[j, j] % 3
        v = R[:, j].copy(); v[j] = 0
        R = (R - v[:, None] * R[j]) % 3
    return R[:, n:]


def undo(word):
    return tuple(-i for i in reversed(word))


def replay(generators, word, start):
    x = start.copy()
    for i in word:
        A, b = generators[i]
        x = (A @ x + b) % 3
    return x


class Basis:
    """Echelon basis with coordinates in independent original collision vectors."""
    def __init__(self, n):
        self.n = n
        self.rows = []
        self.words = []
        self.vectors = []

    def reduce(self, v):
        v = np.asarray(v, dtype=np.int64).copy() % 3
        coeff = np.zeros(self.n, dtype=np.int64)
        for p, row, c in self.rows:
            k = v[p]
            v = (v - k * row) % 3
            coeff = (coeff + k * c) % 3
        return v, coeff

    def add(self, v, word):
        residual, used = self.reduce(v)
        pivots = np.flatnonzero(residual)
        if not len(pivots):
            return
        p = int(pivots[0]); k = int(residual[p])
        c = -used; c[len(self.words)] += 1
        self.words.append(word)
        self.vectors.append(np.asarray(v, dtype=np.int64) % 3)
        self.rows.append((p, k * residual % 3, k * c % 3))
        self.rows.sort(key=lambda r: r[0])

    def word(self, v):
        remainder, coeff = self.reduce(v)
        if np.any(remainder):
            raise ValueError('outside translation subgroup')
        return tuple(i for w, k in zip(self.words, coeff) for _ in range(int(k)) for i in w)


class BudgetExceeded(Exception):
    pass


class Packet:
    def initialize(self, n, inputs):
        self.n = n; self.zero = np.zeros(n, dtype=np.int64)
        I = np.eye(n, dtype=np.int64)
        self.generators = {}
        for j, (A, b) in enumerate(inputs, 1):
            A = np.asarray(A, dtype=np.int64) % 3; b = np.asarray(b, dtype=np.int64) % 3
            B = inverse(A)
            self.generators[j] = A, b
            self.generators[-j] = B, (-B @ b) % 3
        self.basis = Basis(n)

    def close_translations(self, inputs):
        for v, w in zip(self.basis.vectors, self.basis.words):
            for j in range(1, len(inputs) + 1):
                A, _ = self.generators[j]
                self.basis.add(A @ v % 3, (-j,) + w + (j,))

    def __init__(self, n, inputs, cap=10000):
        self.initialize(n, inputs)
        I = np.eye(n, dtype=np.int64)
        key = lambda A: A.tobytes()
        # Representatives: matrix, displacement, positive generator word.
        reps = {key(I): (I, self.zero, ())}; queue = [reps[key(I)]]
        if cap < 1:
            raise BudgetExceeded('linear image budget exhausted')
        for A, b, w in queue:
            for j in range(1, len(inputs) + 1):
                B, c = self.generators[j]
                M = B @ A % 3; d = (B @ b + c) % 3; k = key(M)
                if k not in reps:
                    if len(reps) >= cap:
                        raise BudgetExceeded('linear image budget exhausted')
                    reps[k] = (M, d, w + (j,)); queue.append(reps[k])
                _, e, u = reps[k]
                # r_M^{-1}, then r_A, then g_j: a pure translation.
                self.basis.add((d - e) % 3, undo(u) + w + (j,))
        # Left multiplication places collisions on the LEFT of the representative.
        # Close their span under conjugation, retaining actual conjugate words.
        self.close_translations(inputs)
        self.linear_size = len(reps)
        self.cosets = {}
        for _, b, w in queue:
            z, _ = self.basis.reduce(b)
            self.cosets.setdefault(tuple(z), (b, w))
        self.size = len(self.cosets) * 3 ** len(self.basis.rows)

    def witness(self, target):
        target = np.asarray(target, dtype=np.int64) % 3
        z, _ = self.basis.reduce(target)
        if tuple(z) not in self.cosets:
            return None
        b, w = self.cosets[tuple(z)]
        word = w + self.basis.word((target - b) % 3)
        assert np.array_equal(replay(self.generators, word, self.zero), target)
        return word


class ResidualPacket(Packet):
    """Exact orbit via any witnessed normal translation subgroup.
    Only residual point cosets are traversed; no linear-group traversal.
    """
    def __init__(self, n, inputs, cap=10000):
        self.initialize(n, inputs)
        I = np.eye(n, dtype=np.int64)
        reps = {I.tobytes(): (self.zero, ())}
        for j in range(1, len(inputs) + 1):
            A, b = self.generators[j]
            e, u = reps.setdefault(A.tobytes(), (b, (j,)))
            self.basis.add((b - e) % 3, undo(u) + (j,))
        self.close_translations(inputs)
        self.cosets = {tuple(self.zero): (self.zero, ())}
        queue = [(self.zero, ())]
        if cap < 1:
            raise BudgetExceeded('residual orbit budget exhausted')
        for x, w in queue:
            for j in range(1, len(inputs) + 1):
                A, b = self.generators[j]
                y = (A @ x + b) % 3
                z, _ = self.basis.reduce(y); k = tuple(z)
                if k not in self.cosets:
                    if len(self.cosets) >= cap:
                        raise BudgetExceeded('residual orbit budget exhausted')
                    self.cosets[k] = (y, w + (j,)); queue.append(self.cosets[k])
        self.size = len(self.cosets) * 3 ** len(self.basis.rows)


def explicit(n, inputs):
    seen = {(0,) * n}; queue = list(seen)
    for x in queue:
        for A, b in inputs:
            y = tuple((A @ np.array(x, dtype=np.int64) + b) % 3)
            if y not in seen:
                seen.add(y); queue.append(y)
    return seen


def explicit_kernel(n, inputs):
    I = np.eye(n, dtype=np.int64); z = np.zeros(n, dtype=np.int64)
    key = lambda A, b: (tuple(A.flat), tuple(b))
    queue = [(I, z)]; seen = {key(I, z)}
    for A, b in queue:
        for B, c in inputs:
            M = B @ A % 3; d = (B @ b + c) % 3; k = key(M, d)
            if k not in seen:
                seen.add(k); queue.append((M, d))
    return {tuple(b) for A, b in queue if np.array_equal(A, I)}


def main():
    rng = np.random.default_rng(369)
    small = [(np.array([[a]]), np.array([b])) for a, b in product((1, 2), range(3))]
    cases = [(1, list(gs)) for gs in product(small, repeat=2)]
    for _ in range(250):
        gs = []
        for j in range(3):
            while True:
                A = rng.integers(0, 3, (2, 2))
                try: inverse(A); break
                except ValueError: pass
            gs.append((A, rng.integers(0, 3, 2)))
        cases.append((2, gs))
    recovered = rejected = kernel_checks = improved = 0
    for n, gs in cases:
        P = Packet(n, gs); Q = ResidualPacket(n, gs); ref = explicit(n, gs); K = explicit_kernel(n, gs)
        assert Q.size == P.size
        assert P.size == len(ref)
        raw = Basis(n)
        for A, b in gs:
            if np.array_equal(A, np.eye(n, dtype=np.int64)): raw.add(b, ())
        improved += len(P.basis.rows) > len(raw.rows)
        for x in product(range(3), repeat=n):
            w = P.witness(x); assert (w is not None) == (x in ref)
            assert (Q.witness(x) is not None) == (x in ref)
            z, _ = P.basis.reduce(x); assert (not np.any(z)) == (x in K)
            recovered += w is not None; rejected += w is None; kernel_checks += 1
    print('PASS', len(cases), 'small affine groups;', recovered, 'witnesses;', rejected, 'nonmembers;', kernel_checks, 'kernel checks;', improved, 'translation rank improvements')
    n = 96; I = np.eye(n, dtype=np.int64); zero = np.zeros(n, dtype=np.int64)
    # Reflections with the SAME linear part: no input is a translation.
    # Their differences generate 48 directions, without enumerating 3**48 points.
    gs = [(2 * I, zero)] + [(2 * I, I[i]) for i in range(48)]
    P = Packet(n, gs, cap=2)
    assert P.linear_size == 2 and len(P.basis.rows) == 48 and P.size == 3**48
    target = 2 * I[:48].sum(axis=0) % 3
    w = P.witness(target); assert w is not None and P.witness(I[48]) is None
    print('PASS hidden translations: linear image', P.linear_size, 'rank', len(P.basis.rows), 'orbit size', P.size, 'witness moves', len(w))
    # A nontrivial residual orbit: 48 translation directions and a two-point reflection.
    A = I.copy(); A[48, 48] = 2
    gs = [(I, I[i]) for i in range(48)] + [(A, I[48])]
    P = Packet(n, gs, cap=2)
    assert P.size == 2 * 3**48 and len(P.cosets) == 2
    assert P.witness((target + I[48]) % 3) is not None
    assert P.witness((target + 2 * I[48]) % 3) is None
    try: Packet(n, gs, cap=1)
    except BudgetExceeded: pass
    else: raise AssertionError('incomplete traversal must not certify nonmembership')
    print('PASS residual two-coset packet; size', P.size, '; budget refusal')
    Q = ResidualPacket(n, gs, cap=2)
    assert Q.size == P.size and len(Q.cosets) == 2
    assert Q.witness((target + 2 * I[48]) % 3) is None
    try: ResidualPacket(n, gs, cap=1)
    except BudgetExceeded: pass
    else: raise AssertionError('incomplete residual traversal must not certify')
    # 48 independent hidden sign flips: linear image contains at least 2**48
    # elements, but those flips fix the entire seed orbit. The direct
    # equal-linear-part collisions already give all 48 translations.
    gs = [(2 * I, zero)] + [(2 * I, I[i]) for i in range(48)]
    for i in range(48, 96):
        A = I.copy(); A[i, i] = 2; gs.append((A, zero))
    Q = ResidualPacket(n, gs, cap=1)
    assert len(Q.basis.rows) == 48 and len(Q.cosets) == 1 and Q.size == 3**48
    assert Q.witness(target) is not None and Q.witness(I[48]) is None
    print('PASS large linear-image specimen: at least', 2**48, 'linear elements; one residual coset')


if __name__ == '__main__':
    main()
