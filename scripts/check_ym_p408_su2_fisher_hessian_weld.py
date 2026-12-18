#!/usr/bin/env python3
"""Exact SU(2) conditional Fisher/Hessian weld.

For a one-link Haar conditional written as q in S^3 with density
rho(q)=exp(kappa*q0), the tangent field X_i=q0*d_i-qi*d_0 is divergence-free.
Applying Haar integration by parts to X_i(q_i*rho) gives

    kappa E[qi^2] = E[q0].

The literal Wilson score is -kappa*qi and the Wilson second variation is
kappa*q0, so their same-law Fisher variance and expected Hessian coincide.
This is a local source weld, not yet the full lattice/cutoff-uniform
projection: assembling simultaneous physical tangents still requires the
actual conditional martingale or signed cross-term estimate.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Hall, DOI
10.1007/978-3-319-13467-3; DASHI SU(2) Haar/tangent reconstruction.
"""

import sympy as sp


q0, qi, kappa = sp.symbols("q0 qi kappa", real=True)
rho = sp.exp(kappa * q0)


def tangent(poly):
    return sp.expand(q0 * sp.diff(poly, qi) - qi * sp.diff(poly, q0))


checks = 0


def check(value, label):
    global checks
    if sp.simplify(value) != 0:
        raise AssertionError(f"{label}: {sp.simplify(value)}")
    checks += 1


# The pointwise divergence calculation is exact before integration.
ibp_integrand = tangent(qi * rho)
check(ibp_integrand - (q0 - kappa * qi**2) * rho,
      "SU(2) tangent derivative of qi times Wilson density")

# Haar integration by parts has zero integral for this divergence-free field.
# Keep the expectation symbols abstract: this is the analytic step, not a
# finite Taylor or numerical quadrature surrogate.
E_q0, E_qi2 = sp.symbols("E_q0 E_qi2", real=True)
# The zero-integral premise is the source-level Haar IBP lemma; retain its
# resulting relation explicitly rather than pretending SymPy integrated an
# exponential over S^3.
haar_ibp_relation = sp.Eq(E_q0, kappa * E_qi2)

score = -kappa * qi
hessian = kappa * q0
score_variance = kappa**2 * E_qi2
expected_hessian = kappa * E_q0

# Substitute the exact Haar-IBP relation into the two physical quantities.
check(score_variance.subs(E_qi2, E_q0 / kappa) - expected_hessian,
      "conditional Fisher equals Wilson Hessian")

# The normalized moving-mark rule is an independent same-law identity.  For
# positive Z(t), N(t)/Z(t) differentiates into a direct mark term plus the
# centered score covariance; no normalization term is dropped.
u = sp.symbols("u", real=True)
Z, Zdot, H, Hdot, meanH = sp.symbols(
    "Z Zdot H Hdot meanH", nonzero=True)
N = Z * meanH
Ndot = Z * Hdot + Zdot * H
quotient_derivative = sp.diff((N + u * Ndot) / (Z + u * Zdot), u).subs(u, 0)
centered_rule = Hdot + (Zdot / Z) * (H - meanH)
check(quotient_derivative - centered_rule,
      "normalized moving-mark derivative")

# A physical tangent with independent local colour components inherits the
# local identity componentwise.  This is the exact finite assembly rule; the
# global Wilson proof still has to show that the simultaneous conditional
# score has no uncontrolled cross-term loss after the P.33 projection.
components = sp.symbols("h0:3", real=True)
local_fisher = sum((h * h * score_variance for h in components))
local_hessian = sum((h * h * expected_hessian for h in components))
check(local_fisher.subs(E_qi2, E_q0 / kappa) - local_hessian,
      "componentwise physical tangent Fisher/Hessian weld")

# The finite simultaneous-link assembly is the literal sum over the same
# conditional fibres.  This checks the algebra exported by the Agda family
# theorem without replacing the interacting cross-term estimate by an
# independent witness.
family_kappas = sp.symbols("kappa0:4", positive=True)
family_q0 = sp.symbols("q0_0:4", real=True)
family_qi2 = sp.symbols("qi2_0:4", nonnegative=True)
family_fisher = sum((family_kappas[i]**2 * family_qi2[i]
                     for i in range(4)))
family_hessian = sum((family_kappas[i] * family_q0[i]
                      for i in range(4)))
family_substitution = {
    family_q0[i]: family_kappas[i] * family_qi2[i]
    for i in range(4)
}
check((family_fisher - family_hessian).subs(family_substitution),
      "finite simultaneous-link Fisher/Hessian sum")

print(f"P408 SU2 conditional Fisher/Hessian weld: {checks} exact symbolic checks PASS")
print("local result: literal Wilson score Fisher equals expected Wilson Hessian")
print("family result: finite simultaneous-link sum preserves the same identity")
print("remaining global step: cutoff-uniform P33 projection and signed cross terms")

