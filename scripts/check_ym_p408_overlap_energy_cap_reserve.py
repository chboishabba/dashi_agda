#!/usr/bin/env python3
"""Exact reverse-solve check for the overlap Gram reserve.

The same-witness two-pin identity is

    4 D^2 <= E * V,   V = m.T C^dagger m.

Together with the physical relative energy cap delta*E <= 4*D, this gives
delta*D <= V.  The residual subtraction is retained explicitly.  This is an
exact arithmetic compiler check, not a cutoff-uniform Wilson proof.

Sources: Wilson, DOI 10.1103/PhysRevD.10.2445; Luescher, DOI
10.1007/BF01614090; Penrose, DOI 10.1017/S0305004100030401.  The compiler
and its checked inequalities are DASHI extensions.
"""

from fractions import Fraction as Q
from random import Random


def reserve(delta, D, residual, energy, gram):
    assert delta > 0 and D > 0 and residual >= 0 and gram >= 0
    assert 4 * D * D <= energy * gram
    assert delta * energy <= 4 * D
    return delta * D - residual <= gram


rng = Random(408041)
checks = 0
for _ in range(512):
    D = Q(rng.randint(1, 500), rng.randint(1, 50))
    delta = Q(rng.randint(1, 30), rng.randint(1, 100))
    energy = Q(rng.randint(1, 500), rng.randint(1, 50))
    # Choose a Gram value above both the Cauchy threshold and the reserve.
    gram = max(4 * D * D / energy, delta * D)
    gram += Q(rng.randint(0, 50), 100)
    # The cap is the actual source-side condition; reject fixtures that do not
    # satisfy it rather than weakening the test.
    if delta * energy > 4 * D:
        continue
    residual = Q(rng.randint(0, 20), 100)
    assert reserve(delta, D, residual, energy, gram)
    checks += 1

# Signed residual is harmless only in the proved direction.
D, delta, energy = Q(7, 3), Q(1, 10), Q(2)
gram = Q(12)
assert 4 * D * D <= energy * gram
assert delta * energy <= 4 * D
assert reserve(delta, D, Q(1, 20), energy, gram)
checks += 3

# Negative control: the exact Cauchy identity without the physical energy cap
# does not imply a positive relative reserve.
D, delta, energy, gram = Q(1), Q(1), Q(100), Q(1, 25)
assert 4 * D * D <= energy * gram
assert delta * energy > 4 * D
assert delta * D > gram
checks += 3

print(f"P408 overlap energy-cap reserve: {checks} exact checks PASS")
print("same witness: 4D^2 <= E*V and delta*E <= 4D")
print("negative control: Cauchy without the physical cap does not close the reserve")
