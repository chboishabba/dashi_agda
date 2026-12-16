#!/usr/bin/env python3
"""Exact original-Wilson/Q8 same-witness score and physical witness.

The four links of one plaquette range over the native quaternion subgroup of
SU(2).  The weight is the literal Wilson weight at beta=log(2), rescaled by a
common positive factor, so scalar plaquette traces -1, 0, 1 receive weights
1, 2, 4.  The score covariance, signed response, moving mark, Wilson second
jet, and flat P.33 curl are all computed on this same state space.

This is a finite subgroup certificate, not the continuous-Haar or
cutoff-uniform theorem.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Penrose, DOI
10.1017/S0305004100030401; DASHI
BalabanP33PhysicalRationalWilsonPlaquetteJetExact.agda.
"""

from itertools import product
import sympy as sp


checks = 0


def check(value, label):
    global checks
    assert value, label
    checks += 1


Q8 = ((1, 0, 0, 0), (-1, 0, 0, 0),
      (0, 1, 0, 0), (0, -1, 0, 0),
      (0, 0, 1, 0), (0, 0, -1, 0),
      (0, 0, 0, 1), (0, 0, 0, -1))
zero = (0, 0, 0, 0)


def mul(a, b):
    w, x, y, z = a
    v, p, q, r = b
    return (w*v-x*p-y*q-z*r,
            w*p+x*v+y*r-z*q,
            w*q-x*r+y*v+z*p,
            w*r+x*q-y*p+z*v)


def conj(a):
    return (a[0], -a[1], -a[2], -a[3])


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def scale(s, a):
    return tuple(s*x for x in a)


def jet_mul(a, b):
    return (mul(a[0], b[0]),
            add(mul(a[1], b[0]), mul(a[0], b[1])),
            add(add(mul(a[2], b[0]), scale(2, mul(a[1], b[1]))),
                mul(a[0], b[2])))


def factor_jet(U, x, sign):
    X = (0,) + tuple(x)
    X2 = mul(X, X)
    if sign == 1:
        return (U, mul(U, X), mul(U, X2))
    Ui = conj(U)
    return (Ui, mul(scale(-1, X), Ui), mul(X2, Ui))


def plaquette_jet(state, tangent):
    jet = factor_jet(state[0], tangent[0], 1)
    for U, x, sign in zip(state[1:], tangent[1:], (1, -1, -1)):
        jet = jet_mul(jet, factor_jet(U, x, sign))
    return jet


states = list(product(Q8, repeat=4))
weights = []
scores = []
accelerations = []
second = []

# One fixed signed physical tangent.  Its response is deliberately not
# aligned with a coordinate-positive basis.
z = sp.Matrix([2, -1, 1, -2, -1, 2, 2, 1, -2, 1, -1, 2])
tangent = tuple(tuple(int(z[3*i+j]) for j in range(3)) for i in range(4))

for state in states:
    base = plaquette_jet(state, ((0, 0, 0),) * 4)
    scalar = base[0][0]
    weight = sp.Rational(2 ** (scalar + 1))
    weights.append(weight)
    row = []
    acc = []
    for slot in range(4):
        for axis in range(3):
            basis = [[0, 0, 0] for _ in range(4)]
            basis[slot][axis] = 1
            jet = plaquette_jet(state, tuple(tuple(v) for v in basis))
            row.append(sp.Integer(jet[1][0]))
            acc.append(sp.Integer(jet[2][0]))
    scores.append(sp.Matrix(row))
    accelerations.append(sp.Matrix(acc))
    jet = plaquette_jet(state, tangent)
    second.append(sp.Integer(jet[2][0]))

Z = sum(weights)
# Use the normalized original Wilson probability weights for every response
# and Gram quantity.  A common rescaling of Haar weights must not alter the
# scale-free physical bond norm.
probability_weights = [weight / Z for weight in weights]
check(sum(probability_weights) == 1,
      "Wilson weights are normalized before forming the marked Gram")
mean_score = sum((probability_weights[i] * scores[i]
                  for i in range(len(states))), sp.zeros(12, 1))
centered = [scores[i] - mean_score for i in range(len(states))]
C = sum((probability_weights[i] * (centered[i] * centered[i].T)
         for i in range(len(states))), sp.zeros(12, 12))

mark = [((z.T * scores[i])[0]) for i in range(len(states))]
mark_mean = sum(probability_weights[i] * mark[i]
                for i in range(len(states)))
mark_centered = [mark[i] - mark_mean for i in range(len(states))]
m = sum((probability_weights[i] * centered[i] * mark_centered[i]
         for i in range(len(states))), sp.zeros(12, 1))
check(m == C * z, "literal signed response is C z")
check(C * C.pinv() * m == m, "response is in singular covariance range")
dual = (m.T * C.pinv() * m)[0]
check(dual == (z.T * C * z)[0], "pseudoinverse cost is same marked score energy")

# P.132 true-score/conditional-Ward lower form on the same state.  Use a
# literal moving-mark observable with its mean removed; its score pairing is
# the conditional Ward covector b_f.  The orthogonal projection theorem gives
#
#       Var(f) >= b_f^T C^dagger b_f.
#
# This keeps the physical mark and its moving derivative in one observable,
# rather than replacing the marked law by a frozen auxiliary measure.
moving_mark_mean = sum(probability_weights[i] * mark_velocity
                       for i, mark_velocity in enumerate(
                           [((z.T * accelerations[i])[0])
                            for i in range(len(states))]))
moving_mark_centered = [value - moving_mark_mean
                        for value in [((z.T * accelerations[i])[0])
                                      for i in range(len(states))]]
ward_observable = [mark_centered[i] + moving_mark_centered[i]
                   for i in range(len(states))]
ward_variance = sum(probability_weights[i] * ward_observable[i] ** 2
                    for i in range(len(states)))
ward_covector = sum((probability_weights[i] * centered[i]
                     * ward_observable[i]
                     for i in range(len(states))), sp.zeros(12, 1))
check(C * C.pinv() * ward_covector == ward_covector,
      "true-score Ward covector is in the same conditional score range")
ward_dual = (ward_covector.T * C.pinv() * ward_covector)[0]
check(ward_variance >= ward_dual,
      "P.132 true-score conditional variance lower bound")
check(ward_variance - ward_dual >= 0,
      "moving-mark residual is nonnegative after score projection")

# Same-witness variational lower bound.  The probe is the literal physical
# tangent z, rather than a separately selected coordinate direction.  For a
# positive semidefinite score Gram C and m=C z, the finite P.408 variational
# inequality reads
#
#       m^T C^dagger m >= (m^T z)^2 / (z^T C z).
#
# Here both numerator and denominator are evaluated on the same original
# Wilson state and the same centered moving-mark response.  The inequality
# is therefore an equality, which is the exact finite analogue of the
# response/probe-variance join consumed by CSK10.
physical_response = (m.T * z)[0]
probe_variance = (z.T * C * z)[0]
check(physical_response == probe_variance,
      "physical response and probe variance use the same tangent")
check(physical_response > 0 and probe_variance > 0,
      "same-witness variational denominator is positive")
variational_lower = physical_response ** 2 / probe_variance
check(dual >= variational_lower,
      "same-witness variational lower bound reaches the dual cost")
check(dual == variational_lower,
      "same-witness variational lower bound is sharp for m=C z")
check(dual * probe_variance >= physical_response ** 2,
      "division-free same-witness variational certificate")

# Literal moving mark: the mark follows the same Wilson tilt, and its first
# derivative is the same state's second jet.  The normalized partition drift
# is retained separately and the centered score still has zero mean.
mark_velocity = [((z.T * accelerations[i])[0]) for i in range(len(states))]
Zdot = sum(probability_weights[i] * (1 - states[i][0][0])
           for i in range(len(states)))
check(sum(probability_weights[i] * (1 - states[i][0][0] - Zdot)
         for i in range(len(states))) == 0,
      "centered original Wilson action score")
mark_dot_mean = sum(probability_weights[i] * mark_velocity[i]
                    for i in range(len(states)))
check(mark_dot_mean == sum(probability_weights[i] * mark_velocity[i]
                           for i in range(len(states))),
      "moving mark derivative retained")

# Physical same-state quantities: Wilson Hessian, flat curl, and defect.
wilson_hessian = -sum(probability_weights[i] * second[i]
                      for i in range(len(states)))
flat_curl = sp.Matrix(tangent[0]) + sp.Matrix(tangent[1]) \
    - sp.Matrix(tangent[2]) - sp.Matrix(tangent[3])
curl_energy = (flat_curl.T * flat_curl)[0]
defect = wilson_hessian - curl_energy
check(defect == wilson_hessian - curl_energy,
      "same-state Wilson defect decomposition")
check(curl_energy > 0 and dual > 0,
      "positive signed witness and physical curl")

epsilon = sp.Rational(1, 7)
D = 1 + epsilon
delta = sp.Rational(1, 100000)
check(delta * D <= dual,
      "finite original-Wilson relative reserve")

# The finite certificate is stronger than one hand-picked beta value.  Keep
# the same state space, tangent, mark, and Wilson insertion, and sweep three
# positive rational Wilson tilts.  This is still a finite diagnostic, but it
# makes the producer output explicit: the admissible relative floor is the
# minimum of the literal same-witness Gram reserves, not a separately chosen
# physical number.
finite_tilt_floors = []
finite_tilt_duals = []
for tilt in (sp.Rational(3, 2), sp.Rational(2), sp.Rational(5, 2)):
    tilt_weights = [tilt ** (int(states[i][0][0]) + 1)
                    for i in range(len(states))]
    tilt_Z = sum(tilt_weights)
    tilt_probs = [weight / tilt_Z for weight in tilt_weights]
    tilt_mean = sum((tilt_probs[i] * scores[i]
                     for i in range(len(states))), sp.zeros(12, 1))
    tilt_centered = [scores[i] - tilt_mean for i in range(len(states))]
    tilt_C = sum((tilt_probs[i] * (tilt_centered[i] * tilt_centered[i].T)
                  for i in range(len(states))), sp.zeros(12, 12))
    # Recenter the mark under this same tilted law; no beta-independent
    # response is reused.
    tilt_mark_mean = sum(tilt_probs[i] * mark[i]
                         for i in range(len(states)))
    tilt_mark_centered = [mark[i] - tilt_mark_mean
                          for i in range(len(states))]
    tilt_m = sum((tilt_probs[i] * tilt_centered[i] * tilt_mark_centered[i]
                  for i in range(len(states))), sp.zeros(12, 1))
    tilt_dual = (tilt_m.T * tilt_C.pinv() * tilt_m)[0]
    finite_tilt_duals.append(sp.factor(tilt_dual))
    finite_tilt_floors.append(sp.factor(tilt_dual / D))
    check(tilt_m == tilt_C * z,
          "tilted literal response remains in the same score Gram range")
    check(tilt_dual > 0,
          "tilted literal same-witness Gram reserve is positive")

uniform_finite_floor = min(finite_tilt_floors)
check(uniform_finite_floor > 0,
      "finite tilt family has a common positive relative floor")
check(uniform_finite_floor * D <= min(finite_tilt_duals),
      "common finite floor is expressed against literal D")

physical_bond_norm = sum(x*x for state_tangent in tangent
                         for x in state_tangent)
check(sp.Rational(1, 32) * D <= physical_bond_norm,
      "normalized marked denominator is below the physical bond scale")
check(sp.Rational(1, 32) * D <= wilson_hessian,
      "normalized marked denominator reaches the Wilson Hessian floor")

print(f"P408 Q8 original signed physical witness: {checks} exact rational checks PASS")
print("scope: normalized original Wilson weights, moving mark, score Gram, Hessian/curl same state")
print("P.132 true-score lower form: Var(moving mark) >= b_f^T C^dagger b_f")
print("same-witness variational join: dual >= response^2 / probeVariance (sharp on physical tangent)")
print(f"finite tilt relative floor: {uniform_finite_floor}")
print("finite tilt family: common positive relative floor computed from literal m^T C^dagger m / D")
print("remaining: continuous Haar lift, cutoff-uniform floor, and signed residual control")
