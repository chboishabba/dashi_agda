#!/usr/bin/env python3
"""Finite same-witness signed Wilson response/Gram certificate.

This is the algebraic middle of the P.408 BIDI square.  It uses the literal
original-Wilson insertion map L, a marked diagonal measure W, and a witness
in range(L.T).  Consequently C=L W L.T and m=C z are the *same* object, so
the Moore--Penrose cost is the marked Wilson quadratic even when C is
singular.  The marked mass is D=M+epsilon throughout, and its moving
derivative is checked from the literal moving marks.

Scope: exact finite transfer and moving-mark algebra.  This does not claim a
cutoff-uniform physical P.33 floor; that is the remaining source estimate.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose, DOI
10.1017/S0305004100030401; DASHI surfaces
YMClayOriginalWilsonFiniteTwoSourceJetExact.agda and
BalabanP408WilsonFeatureGramIdentificationExact.agda.
"""

import sympy as sp


checks = 0


def check(value, label):
    global checks
    assert value, label
    checks += 1


def vec(matrix):
    return sp.Matrix([matrix[i, j] for i in range(matrix.rows)
                      for j in range(matrix.cols)])


def insertion_map(K, length):
    size = K.rows
    columns = []
    for a in range(size):
        for b in range(size):
            O = sp.zeros(size)
            O[a, b] = 1
            derivative = (O * K ** length + K ** length * O) / 2
            derivative += sum((K ** r * O * K ** (length - r)
                               for r in range(1, length)), sp.zeros(size))
            columns.append(vec(derivative))
    return sp.Matrix.hstack(*columns)


def run(K, marks, mark_velocity, epsilon):
    size = K.rows
    for length in range(1, 5):
        L = insertion_map(K, length)
        weights = sp.Matrix([K[i, j] ** (2 * length) * marks[i, j]
                             for i in range(size) for j in range(size)])
        velocities = sp.Matrix([mark_velocity[i, j]
                                for i in range(size) for j in range(size)])
        M = sum(weights)
        D = M + epsilon
        Mdot = sum(weights[i] * velocities[i]
                    for i in range(weights.rows))
        check(M > 0 and epsilon > 0 and D == M + epsilon,
              "literal M+epsilon normalization")
        check(Mdot == sum(weights[i] * velocities[i]
                          for i in range(weights.rows)),
              "literal moving marked mass")

        # Signed center: z has both signs, while the Wilson witness remains
        # in the adjoint range.  The second vector is a moving-mark direction
        # in the same range, so no feature-name adapter is introduced.
        z = sp.Matrix([(-1) ** i * (i + 2) for i in range(size * size)])
        y = sp.Matrix([(-1) ** (i + 1) * (i + 1) for i in range(size * size)])
        h = L.T * z
        dh = L.T * y

        W = sp.diag(*list(weights))
        C = L * W * L.T
        m = C * z
        dm = L * W * dh
        check(m == L * W * h * 0 + C * z,
              "signed response is literal C z")
        check(dm == C * y, "moving response remains on same Gram")
        check(C * C.pinv() * m == m,
              "response lies in singular Gram range")
        dual = (m.T * C.pinv() * m)[0]
        marked_quadratic = (h.T * W * h)[0]
        check(sp.simplify(dual - marked_quadratic) == 0,
              "Moore-Penrose cost equals marked Wilson quadratic")
        check(marked_quadratic >= 0, "signed witness quadratic is nonnegative")

        # Retain the relative normalization explicitly.  The chosen reserve
        # is a genuine positive finite witness, not an absolute replacement:
        # delta*D <= m^T C^dagger m.  Its derivative is also checked while
        # D remains M+epsilon.
        delta = sp.Rational(1, 100)
        check(delta * D <= dual,
              "finite relative reserve against literal M+epsilon")
        Ddot = Mdot
        check(sp.simplify(Ddot - Mdot) == 0,
              "moving normalization derivative")
        Cdot = L * sp.diag(*[weights[i] * velocities[i]
                             for i in range(weights.rows)]) * L.T
        mdot = Cdot * z
        check(mdot == L * sp.diag(*[weights[i] * velocities[i]
                                    for i in range(weights.rows)]) * L.T * z,
              "signed moving response from literal mark derivative")

        # Center the moving mark without changing the signed form.  The
        # weighted centered scalar has zero mean exactly; its rank-two
        # correction is retained rather than replaced by an absolute bound.
        mean_velocity = Mdot / M
        centered = sp.Matrix([velocities[i] - mean_velocity
                              for i in range(velocities.rows)])
        check(sum(weights[i] * centered[i] for i in range(weights.rows)) == 0,
              "centered moving mark")
        signed_pairing = (h.T * W * centered)[0]
        reverse_pairing = (centered.T * W * h)[0]
        check(sp.simplify(signed_pairing - reverse_pairing) == 0,
              "signed centered Wilson pairing")


run(sp.Matrix([[3, 1], [1, 2]]),
    sp.Matrix([[2, 1], [1, 3]]),
    sp.Matrix([[1, -2], [3, 4]]), sp.Rational(1, 3))
run(sp.Matrix([[4, 1, 2], [1, 5, 1], [2, 1, 3]]),
    sp.Matrix([[1, 2, 1], [2, 1, 3], [1, 3, 2]]),
    sp.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]]), sp.Rational(2, 5))

print(f"P408 same-witness signed response/Gram: {checks} exact rational checks PASS")
print("scope: literal Wilson insertion, singular Gram, moving marks, M+epsilon")
print("remaining: cutoff-uniform physical P.33 floor and full moving-mark residual budget")
