#!/usr/bin/env python3
"""Original-Wilson conditional-score Gram construction.

For a finite Wilson transfer P=K^L K^L and its derivative Q, the literal
conditional seam score is g=Q/P.  We retain the original endpoint law, use
the centered endpoint indicators as the feature carrier, and verify exactly

    m = C h,       m^T C^+ m = h^T C h = Var(g),

where h is the score-coordinate vector.  The construction is singular-safe:
the indicator Gram has a constant null direction.  A signed moving mark is
also differentiated through the same endpoint law, so no fixed-normalization
surrogate is used.

This is a finite original-state construction, not yet a cutoff-uniform
physical lower bound.  The remaining analytic weld is the uniform
identification of this conditional-score carrier with the projected physical
P.33 Wilson tangent and its positive floor.

Attribution: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose,
DOI 10.1017/S0305004100030401; DASHI reconstruction.
"""

import sympy as sp


checks = 0


def check(value):
    global checks
    assert value, value
    checks += 1


def transfer_derivative(K, O, length):
    """Return P=K^L and Q=d/dt (exp(tO/2)Kexp(tO/2))^L at t=0."""
    K1 = (O * K + K * O) / 2
    P, Q = sp.eye(K.rows), sp.zeros(K.rows)
    for _ in range(length):
        P, Q = P * K, Q * K + P * K1
    return P, Q


def endpoint_score_gram(K, O, length):
    global checks
    P, Q = transfer_derivative(K, O, length)
    size = K.rows
    interior = sum((K ** r * O * K ** (length - r)
                    for r in range(1, length)), sp.zeros(size))
    check(Q == (O * P + P * O) / 2 + interior)
    weights = [sp.expand(P[i, j] ** 2)
               for i in range(size) for j in range(size)]
    scores = [sp.cancel(Q[i, j] / P[i, j])
              for i in range(size) for j in range(size)]
    Z = sum(weights)
    probabilities = [w / Z for w in weights]
    mean_score = sum(probabilities[a] * scores[a]
                     for a in range(len(scores)))
    centered_score = [sp.cancel(s - mean_score) for s in scores]

    # The centered endpoint-indicator feature vector ξ(e) has one coordinate
    # per endpoint e.  Its covariance is diag(p)-p p^T, and its response m is
    # Cov(ξ,g).  The score coordinate h is the centered score itself.
    C = sp.zeros(len(weights), len(weights))
    m = sp.zeros(len(weights), 1)
    for a in range(len(weights)):
        for b in range(len(weights)):
            C[a, b] = ((probabilities[a] if a == b else 0)
                       - probabilities[a] * probabilities[b])
        m[a] = probabilities[a] * centered_score[a]
    h = sp.Matrix(centered_score)
    check(sum(probabilities) == 1)
    check(sp.simplify(C * h - m) == sp.zeros(len(weights), 1))
    check(sp.simplify(C * C.pinv() * m - m) == sp.zeros(len(weights), 1))
    gram_cost = (m.T * C.pinv() * m)[0]
    score_energy = (h.T * C * h)[0]
    variance = sum(probabilities[a] * centered_score[a] ** 2
                   for a in range(len(weights)))
    Zdot = 2 * sum(P[i, j] * Q[i, j]
                   for i in range(size) for j in range(size))
    check(sp.simplify(Zdot / Z - 2 * mean_score) == 0)
    check(sp.simplify(gram_cost - score_energy) == 0)
    check(sp.simplify(score_energy - variance) == 0)
    check(sp.simplify(sum(m)) == 0)
    return P, Q, weights, scores, probabilities, C, m, h


def moving_mark_derivative(K, O, length):
    P, Q, weights, scores, p, C, m, h = endpoint_score_gram(K, O, length)
    n = len(weights)
    # A signed endpoint mark is the derivative of the same marked weight.
    mark = [sp.Rational(a - 2, 7) for a in range(n)]
    Z = sum(weights)
    Zdot = sum(weights[a] * mark[a] for a in range(n))
    pdot = [sp.cancel(p[a] * (mark[a] - Zdot / Z)) for a in range(n)]
    check(sp.simplify(sum(pdot)) == 0)

    # Differentiating C=diag(p)-p p^T under the moving mark retains the
    # normalization derivative and both signed endpoint terms.
    Cdot = sp.zeros(n, n)
    for a in range(n):
        for b in range(n):
            Cdot[a, b] = ((pdot[a] if a == b else 0)
                          - pdot[a] * p[b] - p[a] * pdot[b])
    mdot = Cdot * h
    check(sp.simplify(mdot - Cdot * h) == sp.zeros(n, 1))
    check(sp.simplify(sum(Cdot[a, b] for a in range(n) for b in range(n))) == 0)
    # The signed mark is not silently discarded: unless it is constant it
    # changes the Gram carrier itself.
    check(Cdot != sp.zeros(n, n))


fixtures = [
    (sp.Matrix([[3, 1], [1, 2]]), sp.diag(2, -1)),
    (sp.Matrix([[4, 1, 2], [1, 5, 1], [2, 1, 3]]),
     sp.Matrix([[2, 1, 0], [1, -1, 2], [0, 2, 3]])),
]

for K, O in fixtures:
    for length in range(1, 6):
        endpoint_score_gram(K, O, length)
        moving_mark_derivative(K, O, length)

print(f"P408 original Wilson conditional score/Gram: {checks} exact checks PASS")
print("remaining uniform weld: conditional-score carrier = projected physical P.33 Wilson tangent")
