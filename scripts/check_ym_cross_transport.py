"""Exact tests of the reflected two-pin cost on a single periodic transfer.

DASHI extension of TG116 WT7–9, TG140 OD1–4 and TG141 OG1–5,
chboishabba/dashi_agda@5a58e8d0. Transfer background: M. Lüscher,
"Construction of a selfadjoint, strictly positive transfer matrix for
Euclidean lattice gauge theories", DOI 10.1007/BF01614090.
Finite rational controls only. No Wilson-law uniform estimate is assumed.
"""
from itertools import product

from sympy import Matrix, Rational, diag, ones, zeros


def dot(a, b):
    return sum(a.multiply_elementwise(b))


def ratio(a, b):
    return a.multiply_elementwise(b.applyfunc(lambda x: 1 / x))


def optimum(cost, m):
    inverse = cost.pinv()
    assert cost * inverse * m == m
    assert cost * inverse * cost == cost
    return (m.T * inverse * m)[0]


def fixture(K, b, u, v, H):
    """Evaluate endpoint extensions and independently sum all four ring pins."""
    n, h, L = K.rows, b // 2, u + 2 * b + v
    assert h > 0 and b == 2 * h and K.is_positive_definite and min(K) > 0
    T, S, M, W = K**h, K**b, K**(L-b), K**L
    Z = (K**(2*L)).trace()
    wall = W.multiply_elementwise(W) / Z
    overlap = M.multiply_elementwise(K**(L+b)) / Z
    assert sum(wall) == sum(overlap) == 1

    # Hilbert–Schmidt kernels below suppress 1/sqrt(Z) on both sides.
    J = H*S - S*H
    R = S*S*H + H*S*S - 2*S*H*S
    X = K**(u+h) * J * K**(v+h)
    Y = K**u * R * K**v
    D, E = dot(X, X) / Z, dot(Y, Y) / Z
    assert S*X - X*S == -T*Y*T
    f = ratio(X, W)
    r = -ratio(T*Y*T, K**(L+b))
    assert dot(r, overlap) == 0

    def center(g):
        return g - dot(g, overlap)*ones(n)

    mark = H.diagonal().T
    additive = center(-mark*ones(1, n) - ones(n, 1)*mark.T)
    joint = center(mark*mark.T)
    skew = mark*ones(1, n) - ones(n, 1)*mark.T
    probes = [additive, joint, skew, additive - 2*joint]
    padded = min(u, v) >= h
    if padded:
        # Three actual placements on the shorter bridge, no inverse transfer.
        sharp = -ratio(K**(u-h) * R * K**(v-h), M)
        assert dot(sharp, overlap) == 0
        probes.append(sharp)

    z = [M.multiply_elementwise(g) for g in probes]
    a = [ratio(S*q, W) for q in z]
    b_ext = [ratio(q*S, W) for q in z]
    t = [T*q*T for q in z]
    count = len(probes)

    def gram(left, right):
        return Matrix(count, count, lambda i, j: dot(
            left[i].multiply_elementwise(right[j]), wall))

    plus = [x+y for x, y in zip(a, b_ext)]
    minus = [x-y for x, y in zip(a, b_ext)]
    C, N, P = gram(plus, plus), gram(minus, minus), 4*gram(a, b_ext)
    m = Matrix([dot(r.multiply_elementwise(g), overlap) for g in probes])
    assert m == Matrix([dot(f.multiply_elementwise(g), wall) for g in minus])
    assert m == Matrix([-dot(Y, g)/Z for g in t])
    assert P == C-N == Matrix(count, count, lambda i, j: 4*dot(t[i], t[j])/Z)
    assert P == P.T and P.rank() < count

    # The second feature reads the reflected short arc. An unreversed one
    # changes the sign for a pure skew probe and would give a negative cost.
    ring = zeros(count)
    for x, z0, y, w in product(range(n), repeat=4):
        weight = S[x, z0]*M[z0, y]*S[y, w]*M[w, x]/Z
        ring += weight * Matrix([g[z0, y] for g in probes]) * Matrix(
            [[g[x, w] for g in probes]])
    assert 4*ring == P
    if D:
        assert skew.T == -skew and ring[2, 2] > 0
        residuals = [g-f*m[i]/D for i, g in enumerate(minus)]
        assert N-m*m.T/D == gram(residuals, residuals)

    # Even the nonlinear Jensen bound from the sum metric is dominated.
    old, new = optimum(C, m), 4*optimum(P, m)
    if D:
        assert 0 < old < D
        assert 4*old <= 4*old*D/(D-old) <= new <= E
    else:
        assert old == new == E == 0
    if padded:
        assert t[-1] == -Y and m[-1] == E and P[-1, -1] == 4*E
        assert P[:, -1] == 4*m and new == E
    return D, E, new, bool(D and new > 4*old*D/(D-old))


def main():
    # No diagonalization. Include a repeated eigenvalue and a nonconstant
    # Perron mode, both orientations of unequal pads and a commuting mark.
    K1 = (2*diag(1, 1, 1) + ones(3))/5
    K2 = Matrix([[6, 1, 2], [1, 4, 1], [2, 1, 5]])/10
    strict = 0
    for K, (b, u, v) in product((K1, K2), ((2, 0, 0), (2, 1, 1),
                                           (2, 2, 3), (2, 3, 2), (4, 2, 2))):
        improved = fixture(K, b, u, v, diag(-2, 1, 3))[-1]
        # Both unpadded fixtures improve even without the sharp test.
        # Repeated eigenvalues leave a single active contrast when padded.
        assert improved == (u == v == 0 or K == K2)
        strict += improved
    fixture(K1, 2, 1, 1, diag(1, 1, 1))

    # Sharp acquisition can still collapse relative to the decrement.
    previous = 1
    for n in (8, 32, 128, 512):
        K = Matrix([[2*n-1, 1], [1, 2*n-1]])/(2*n)
        D, E, new, _ = fixture(K, 2, 1, 2, diag(-1, 1))
        y = Rational(n-1, n)**2
        assert 0 < new/D == E/D == (1-y)**2/y < previous
        previous = E/D
    print(f"Reflected cross transport PASS, 15 exact fixtures, "
          f"{strict}/10 strict improvements over sum-metric Jensen on three states")


if __name__ == "__main__":
    main()
