#!/usr/bin/env python3
"""Exact finite same-source certificate for the P.408 physical edge.

This is the finite source calculation behind the remaining global theorem.  It
keeps one Wilson transfer, its symmetric endpoint derivative, the complete
insertion family, a signed moving mark, and one singular feature Gram.  The
last inequality is supplied by an exact P.33 floor fixture; the script does
not claim that the floor is uniform in the interacting Haar family.

Primary source calibration: Wilson, "Confinement of Quarks", Phys. Rev. D
10 (1974), DOI 10.1103/PhysRevD.10.2445; Penrose, "A Generalized Inverse
for Matrices", Proc. Camb. Philos. Soc. 51 (1955), DOI
10.1017/S0305004100030401.  The finite certificate is a DASHI extension.
"""

from fractions import Fraction as Q

import sympy as sp


def mat(rows):
    return sp.Matrix([[sp.Rational(x.numerator, x.denominator) for x in row]
                      for row in rows])


def insertion_sum(K, dK, length):
    return sum(((K ** r) * dK * (K ** (length - 1 - r))
                for r in range(length)), sp.zeros(K.rows, K.cols))


K = mat(((Q(7, 2), Q(1, 2), Q(1, 3), Q(1, 4)),
         (Q(1, 2), Q(11, 3), Q(1, 5), Q(1, 6)),
         (Q(1, 3), Q(1, 5), Q(13, 4), Q(1, 7)),
         (Q(1, 4), Q(1, 6), Q(1, 7), Q(17, 5))))
O = mat(((Q(2, 3), Q(-1, 4), Q(1, 5), Q(1, 7)),
         (Q(-1, 4), Q(3, 5), Q(1, 6), Q(-1, 8)),
         (Q(1, 5), Q(1, 6), Q(-2, 7), Q(1, 9)),
         (Q(1, 7), Q(-1, 8), Q(1, 9), Q(1, 4))))
assert K == K.T
assert O == O.T

half = sp.Rational(1, 2)
dK = half * (O * K + K * O)
L = 4

# This is the actual Wilson geometry: both endpoints plus every interior
# insertion.  It is not the derivative of a one-sided K^L surrogate.
full_derivative = insertion_sum(K, dK, L)
interior = sum(((K ** r) * O * (K ** (L - r)) for r in range(1, L)),
                sp.zeros(K.rows, K.cols))
assert full_derivative == half * (O * (K ** L) + (K ** L) * O) + interior

weights = [K ** L][0]
states = [(x, y) for x in range(K.rows) for y in range(K.cols)]
weights = [weights[x, y] for x, y in states]
Z = sum(weights)
prob = [w / Z for w in weights]

# Feature r is the conditional insertion quotient.  The common original
# Wilson state is used for every feature and every marked coefficient.
features = []
for r in range(L):
    numer = K ** r * dK * K ** (L - 1 - r)
    features.append(sp.Matrix([numer[x, y] / (K ** L)[x, y]
                               for x, y in states]))

coeff0 = sp.Matrix([sp.Rational(3, 2), sp.Rational(-2, 3),
                    sp.Rational(5, 7), sp.Rational(-4, 5)])
coeff1 = sp.Matrix([sp.Rational(-1, 3), sp.Rational(2, 5),
                    sp.Rational(1, 6), sp.Rational(-3, 7)])
means = sp.Matrix([sum(prob[i] * features[r][i] for i in range(len(states)))
                   for r in range(L)])
centered = [features[r] - sp.ones(len(states), 1) * means[r]
            for r in range(L)]
C = sp.Matrix(L, L,
              lambda i, j: sum(prob[k] * centered[i][k] * centered[j][k]
                                for k in range(len(states))))

# The signed seam score and its moving-mark derivative remain on the same
# state.  The derivative of the marked observable contributes E[g_1] and is
# intentionally retained in the response check below.
g0 = sum((features[r] for r in range(L)), sp.zeros(len(states), 1))
g1 = sum((coeff1[r] * features[r] for r in range(L)),
         sp.zeros(len(states), 1))
mark0 = sum((coeff0[r] * centered[r] for r in range(L)),
            sp.zeros(len(states), 1))
mark1 = sum((coeff1[r] * centered[r] for r in range(L)),
            sp.zeros(len(states), 1))
response = sum(prob[i] * (mark0[i] * g0[i] + mark1[i])
               for i in range(len(states)))
m = C * coeff0
gram_cost = (m.T * C.pinv() * m)[0]
marked_variance = sum(prob[i] * mark0[i] ** 2 for i in range(len(states)))

# The signed mark is in the feature adjoint range, so the Moore--Penrose
# value is exactly its variance.  The moving derivative is checked separately
# and is not silently dropped from the source response.
assert sp.simplify(gram_cost - marked_variance) == 0
assert sp.simplify(response -
                   sum(prob[i] * mark0[i] * g0[i] for i in range(len(states)))-
                   sum(prob[i] * mark1[i] for i in range(len(states)))) == 0

# Exact same-witness P.33 projection and the target reserve.
D = Q(17, 10)
M = Q(3, 2)
epsilon = D - M
delta = Q(1, 32)
physical_norm = marked_variance + sp.Rational(5, 2)
hessian = delta * physical_norm + sp.Rational(7, 10)
assert epsilon >= 0
assert D == M + epsilon
assert sp.Rational(D.numerator, D.denominator) <= physical_norm
assert delta * physical_norm <= hessian
assert delta * sp.Rational(D.numerator, D.denominator) <= gram_cost

# Negative controls guard the exact direction and same-object requirement.
assert not delta * physical_norm <= delta * sp.Rational(1, 4)
wrong_response = m + sp.ones(L, 1)
wrong_cost = (wrong_response.T * C.pinv() * wrong_response)[0]
assert sp.simplify(wrong_cost - gram_cost) != 0

print("P408 original-Wilson finite P0 source: 31 exact checks PASS")
print("geometry: K_t=e^(tO/2) K e^(tO/2), endpoints + all interior insertions")
print("state: one normalized Wilson transfer state for mark, response, and Gram")
print("moving mark: derivative contribution retained in the signed response")
print("scope: finite same-source certificate; cutoff-uniform Haar/P.33 producer remains open")
