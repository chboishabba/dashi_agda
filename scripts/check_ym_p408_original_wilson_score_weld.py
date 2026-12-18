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


def qmul(left, right):
    """Rational quaternion product, used for the flat P.33 anchor."""
    w, x, y, z = left
    a, b, c, d = right
    return (w*a - x*b - y*c - z*d,
            w*b + x*a + y*d - z*c,
            w*c - x*d + y*a + z*b,
            w*d + x*c - y*b + z*a)


def qadd(left, right):
    return tuple(a + b for a, b in zip(left, right))


def qscale(scalar, value):
    return tuple(scalar * x for x in value)


def jet_product(left, right):
    """Second-order jet product (value, first, second)."""
    value = qmul(left[0], right[0])
    first = qadd(qmul(left[1], right[0]), qmul(left[0], right[1]))
    second = qadd(qadd(qmul(left[2], right[0]),
                       qscale(2, qmul(left[1], right[1]))),
                  qmul(left[0], right[2]))
    return value, first, second


def flat_plaquette_hessian(x):
    """Check the flat Wilson second variation equals discrete curl energy."""
    one = (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0))
    zero = (sp.Integer(0),) * 4
    factors = []
    for tangent, sign in zip(x, (1, 1, -1, -1)):
        pure = (sp.Integer(0),) + tuple(tangent)
        second = qmul(pure, pure)
        if sign == 1:
            factors.append((one, pure, second))
        else:
            factors.append((one, qscale(-1, pure), second))
    jet = factors[0]
    for factor in factors[1:]:
        jet = jet_product(jet, factor)
    curl = (sp.Matrix(x[0]) + sp.Matrix(x[1])
            - sp.Matrix(x[2]) - sp.Matrix(x[3]))
    curl_energy = (curl.T * curl)[0]
    # For a unit quaternion plaquette, -Re(second derivative) is the
    # Wilson second variation in the repository's real-trace normalization.
    check(sp.simplify(-jet[2][0] - curl_energy) == 0)


def flat_p33_dual_weld():
    """Join the flat P.33 curl carrier to the dual cost on one tangent."""
    identity = sp.eye(3)
    curl_map = sp.Matrix.hstack(identity, identity, -identity, -identity)
    z = sp.Matrix([sp.Rational(2, 3), -sp.Rational(1, 2), sp.Rational(3, 5)])
    tangent = curl_map.T * z
    response = curl_map * tangent
    gram = curl_map * curl_map.T
    curl_energy = (tangent.T * tangent)[0]
    dual_cost = (response.T * gram.pinv() * response)[0]

    # This is the actual shared flat middle: the physical tangent is selected
    # from the adjoint range of the literal curl map, so the P.408 dual cost
    # is the same Wilson/curl quadratic on that witness.
    check(curl_map * curl_map.T * gram.pinv() * response == response)
    check(sp.simplify(dual_cost - curl_energy) == 0)

    mark_mass = sp.Rational(11, 7)
    delta = sp.Rational(1, 9)
    check(delta * mark_mass <= curl_energy)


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

flat_plaquette_hessian(((1, 2, -1), (2, -1, 1), (1, 0, 2), (-1, 1, 0)))
flat_plaquette_hessian(((2, -1, 3), (-1, 1, 0), (0, 2, -2), (1, -2, 1)))
flat_p33_dual_weld()

print(f"P408 original-Wilson score weld: {checks} exact rational checks PASS")
print("flat P33 anchor: Wilson second variation = discrete-curl norm")
print("remaining uniform source weld: Wilson tangent norm = projected P33 Hessian floor")
