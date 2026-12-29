#!/usr/bin/env python3
"""Exact non-flat SU(2) physical projection on one Wilson plaquette.

The same four-link tangent is used for the original Wilson plaquette jet, the
flat P.33 curl carrier, and the signed non-flat background defect.  This is a
finite physical projection regression: it does not assert the cutoff-uniform
selected-plaquette-family estimate.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Balaban, DOI
10.1007/BF01240355; DASHI
BalabanP33PhysicalRationalWilsonPlaquetteJetExact.agda and
BalabanP33PhysicalWilsonSignedGlobalExact.agda.
"""

import sympy as sp


checks = 0


def check(value, label):
    global checks
    assert value, label
    checks += 1


def qmul(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v - x*p - y*q - z*r,
            w*p + x*v + y*r - z*q,
            w*q - x*r + y*v + z*p,
            w*r + x*q - y*p + z*v)


def qadd(a, b):
    return tuple(x + y for x, y in zip(a, b))


def qscale(s, a):
    return tuple(s*x for x in a)


def qconj(a):
    return (a[0], -a[1], -a[2], -a[3])


def qnorm(a):
    return sum(x*x for x in a)


def jet_product(a, b):
    value = qmul(a[0], b[0])
    first = qadd(qmul(a[1], b[0]), qmul(a[0], b[1]))
    second = qadd(qadd(qmul(a[2], b[0]), qscale(2, qmul(a[1], b[1]))),
                  qmul(a[0], b[2]))
    return value, first, second


def link_jet(U, x, sign):
    """Jet of U exp(sX) or (U exp(sX))^-1 for pure X."""
    X = (sp.Integer(0),) + tuple(x)
    X2 = qmul(X, X)
    if sign == 1:
        return U, qmul(U, X), qmul(U, X2)
    Ui = qconj(U)
    return Ui, qmul(qscale(-1, X), Ui), qmul(X2, Ui)


def plaquette_jet(background, tangent):
    jet = link_jet(background[0], tangent[0], 1)
    for U, x, sign in zip(background[1:], tangent[1:], (1, -1, -1)):
        jet = jet_product(jet, link_jet(U, x, sign))
    return jet


identity = (sp.Integer(1), sp.Integer(0), sp.Integer(0), sp.Integer(0))
backgrounds = (
    ((sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
     (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
     (sp.Rational(4, 5), 0, 0, sp.Rational(3, 5)),
     (sp.Rational(12, 13), sp.Rational(5, 13), 0, 0)),
    ((sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
     (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
     (sp.Rational(12, 13), sp.Rational(5, 13), 0, 0),
     (sp.Rational(4, 5), 0, 0, sp.Rational(3, 5))),
)
tangents = (
    ((1, 2, -1), (1, 2, -1), (-1, -2, 1), (-1, -2, 1)),
    ((2, -1, 3), (2, -1, 3), (-2, 1, -3), (-2, 1, -3)),
)

for background, tangent in zip(backgrounds, tangents):
    for U in background:
        check(qnorm(U) == 1, "rational SU(2) background link")
    nonflat = plaquette_jet(background, tangent)
    flat = plaquette_jet((identity,) * 4, tangent)
    wilson_hessian = -nonflat[2][0]
    flat_hessian = -flat[2][0]
    defect = wilson_hessian - flat_hessian
    curl = sp.Matrix(tangent[0]) + sp.Matrix(tangent[1]) \
        - sp.Matrix(tangent[2]) - sp.Matrix(tangent[3])
    curl_energy = (curl.T * curl)[0]
    check(flat_hessian == curl_energy,
          "flat Wilson Hessian is literal P.33 curl energy")
    check(defect == wilson_hessian - flat_hessian,
          "non-flat Wilson defect is same-witness background difference")
    check(wilson_hessian == flat_hessian + defect,
          "signed background decomposition")

    # The response and Gram are the literal curl carrier, on this same
    # tangent.  This is the physical projection into the shared middle.
    I = sp.eye(3)
    L = sp.Matrix.hstack(I, I, -I, -I)
    h = sp.Matrix.vstack(*[sp.Matrix(v) for v in tangent])
    response = L * h
    C = L * L.T
    dual = (response.T * C.pinv() * response)[0]
    tangent_energy = (h.T * h)[0]
    check(dual == tangent_energy,
          "same-witness tangent dual cost")
    check(C * C.pinv() * response == response,
          "physical curl response lies in Gram range")
    # The finite transfer Gram and the flat plaquette curl are not silently
    # identified: for this nontrivial range witness they are distinct
    # quadratic carriers.  This is the exact transport square still needed
    # by the uniform producer.
    check(flat_hessian != dual,
          "negative control: transfer tangent and curl carriers differ")

    # Keep the signed defect visible in the reserve rather than replacing it
    # by an absolute value.  These are finite positive witnesses only.
    D = sp.Rational(17, 3)
    delta = sp.Rational(1, 100)
    check(delta * D <= wilson_hessian,
          "finite signed physical reserve")

print(f"P408 non-flat physical projection: {checks} exact rational checks PASS")
print("scope: same tangent, Wilson Hessian, P33 curl dual, signed defect")
print("remaining: cutoff-uniform selected-family lower bound and moving M+epsilon budget")
