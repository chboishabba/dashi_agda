#!/usr/bin/env python3
"""Exact endpoint/interior insertion checks for the finite CSK seam.

This is the finite matrix regression from PR #1589 commit
1ded9af15e74b85ea3f10f61cb47b8a6925483a9. It checks the Wilson derivative
formula, the conditional seam variance decomposition, and centering. It is
finite algebra only; it is not a uniform physical reserve proof.
"""

import sympy as s


checks = 0


def check(left, right):
    global checks
    assert left == right, (left, right)
    checks += 1


def run(K, O):
    """Run the full first/second derivative and centering identities."""
    global checks
    size = K.rows
    one = s.eye(size)
    K1 = (O * K + K * O) / 2
    K2 = (O**2 * K + 2 * O * K * O + K * O**2) / 4

    for n in range(1, 8):
        # P, Q, R are the zeroth, first, and second derivatives of K_t^n.
        P, Q, R = one, s.zeros(size), s.zeros(size)
        for _ in range(n):
            P, Q, R = P * K, Q * K + P * K1, R * K + 2 * Q * K1 + P * K2
        interior = sum(
            (K**r * O * K ** (n - r) for r in range(1, n)),
            s.zeros(size),
        )
        check(Q, (O * P + P * O) / 2 + interior)

        # The conditional score and variance identities use the actual
        # transfer weights P[x,y]^2 and retain every interior insertion.
        Z = s.trace(P**2)
        Z1 = 2 * s.trace(P * Q)
        Z2 = 2 * s.trace(Q * Q + P * R)
        g = s.Matrix(size, size, lambda i, j: Q[i, j] / P[i, j])
        v = s.Matrix(size, size, lambda i, j: R[i, j] / P[i, j] - g[i, j] ** 2)

        def mean(function):
            return sum(P[i, j] ** 2 * function(i, j)
                       for i in range(size) for j in range(size)) / Z

        mean_g = mean(lambda i, j: g[i, j])
        variance_g = mean(lambda i, j: (g[i, j] - mean_g) ** 2)
        check(Z1 / Z, 2 * mean_g)
        check(Z2 / Z - (Z1 / Z) ** 2,
              2 * mean(lambda i, j: v[i, j]) + 4 * variance_g)
        check(mean(lambda i, j: 2 * (g[i, j] - mean_g)), 0)


# Positive rational kernels and noncommuting insertion generators.  The
# several fixtures prevent the identity from being an artefact of one diagonal
# O or one two-state transfer.
run(s.Matrix([[3, 1], [1, 2]]), s.diag(2, -1))
run(s.Matrix([[4, 1, 2], [1, 5, 1], [2, 1, 3]]),
    s.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]]))
run(s.Matrix([[5, 2, 1], [2, 4, 2], [1, 2, 6]]),
    s.Matrix([[1, 2, 1], [2, -2, 1], [1, 1, 0]]))

print(f"{checks} exact insertion checks PASS")
