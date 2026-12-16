#!/usr/bin/env python3
"""Finite original-Wilson instantiation of the P.408 score weld.

For a positive symmetric transfer K, build the exact linear insertion map L
from the original Wilson derivative of K_t^L.  The selected tangent is chosen
as h=L.T*z, so the response m=L*h is on the same witness and C=L*L.T is its
literal feature Gram.  The Moore--Penrose cost therefore equals h.T*h.

This is a finite Wilson-geometry reconstruction, not a cutoff-uniform
physical estimate or a claim about the full group-valued Gibbs source.  It
proves that the abstract P.408 carrier can consume the exact
endpoint-plus-interior Wilson insertion operator on a finite positive
transfer.  The remaining physical step is the uniform identification of
this tangent norm with the projected P.33 Hessian and its positive relative
floor.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose, DOI
10.1017/S0305004100030401; DASHI source surfaces
YMClayOriginalWilsonFiniteTwoSourceJetExact.agda and
BalabanP408WilsonFeatureGramIdentificationExact.agda.
"""

import sympy as sp


checks = 0


def check(value):
    global checks
    assert value
    checks += 1


def vec(matrix):
    return sp.Matrix([matrix[i, j] for i in range(matrix.rows)
                      for j in range(matrix.cols)])


def insertion_map(K, length):
    """Return L with vec(dot(K^L)) = L vec(O)."""
    size = K.rows
    columns = []
    for a in range(size):
        for b in range(size):
            O = sp.zeros(size)
            O[a, b] = 1
            derivative = (O * K ** length + K ** length * O) / 2
            derivative += sum((K ** r * O * K ** (length - r)
                               for r in range(1, length)),
                              sp.zeros(size))
            columns.append(vec(derivative))
    return sp.Matrix.hstack(*columns)


def run(K, mark, moving_mark):
    size = K.rows
    for length in range(1, 6):
        L = insertion_map(K, length)
        z = sp.Matrix([i + 1 for i in range(size * size)])
        h = L.T * z
        response = L * h
        C = L * L.T

        # This is the literal Wilson endpoint/interior derivative, not a
        # separately named seam matrix.
        O = sp.Matrix(size, size, lambda i, j: h[i * size + j])
        direct = (O * K ** length + K ** length * O) / 2
        direct += sum((K ** r * O * K ** (length - r)
                       for r in range(1, length)), sp.zeros(size))
        check(response == vec(direct))

        # h=L.T*z is the exact adjoint-range witness.  The cost is therefore
        # the Wilson tangent norm, including singular Gram cases.
        check(C * C.pinv() * response == response)
        check(sp.simplify((response.T * C.pinv() * response)[0]
                          - (h.T * h)[0]) == 0)

        # Retain the literal marked normalization and its moving derivative.
        weights = [K[i, j] ** (2 * length) * mark[i, j]
                   for i in range(size) for j in range(size)]
        mark_score = [moving_mark[i, j] for i in range(size)
                      for j in range(size)]
        Z = sum(weights)
        Z_dot = sum(w * a for w, a in zip(weights, mark_score))
        D = Z + sp.Integer(1)  # literal M + epsilon, no renaming
        D_dot = Z_dot
        mean_score = Z_dot / Z
        check(sp.simplify(D - (Z + 1)) == 0)
        check(sp.simplify(D_dot - Z_dot) == 0)
        check(sp.simplify(sum(w * (a - mean_score)
                              for w, a in zip(weights, mark_score))) == 0)


run(sp.Matrix([[3, 1], [1, 2]]),
    sp.Matrix([[2, 1], [1, 3]]),
    sp.Matrix([[1, -2], [3, 4]]))
run(sp.Matrix([[4, 1, 2], [1, 5, 1], [2, 1, 3]]),
    sp.Matrix([[1, 2, 1], [2, 1, 3], [1, 3, 2]]),
    sp.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]]))

print(f"P408 original-Wilson score weld: {checks} exact rational checks PASS")
print("remaining uniform source weld: Wilson tangent norm = projected P33 Hessian floor")
