#!/usr/bin/env python3
"""Exact transport certificate for the shared Wilson cylinder carrier.

This is a finite, source-preserving regression for the transport algebra used
by the continuum/H5 BIDI route.  It is deliberately not a substitute for the
uniform Wilson estimates or OS reconstruction theorem.

The construction uses one projective family of positive cylinder weights.  A
refinement appends one bit with a state-dependent rational kernel whose rows
sum to one.  Consequently the refined weight pushes forward to the original
weight, and every observable living on the old cylinder has the same
normalized expectation on every refinement.  The checks also verify the
quotient stability inequality used when exact consistency is replaced by a
convergent numerator/partition pair.

Provenance: DASHI exact regression, calibrated against the repository's
BalabanNormalizedCylinderExpectationLimitExact.agda and the original-Wilson
same-carrier BIDI surfaces.  The finite model is a DASHI calibration, not an
external theorem and not a continuum Yang--Mills construction.
"""

from fractions import Fraction
from itertools import product
from pathlib import Path


def states(level):
    return list(product((0, 1), repeat=level))


def kernel(prefix):
    # A positive rational Markov kernel; it depends on the marked prefix so
    # this is not a hidden product-measure simplification.
    return (Fraction(2, 3), Fraction(1, 3)) if sum(prefix) % 2 == 0 else (
        Fraction(1, 4), Fraction(3, 4)
    )


def weights(level):
    if level == 0:
        return {(): Fraction(1)}
    previous = weights(level - 1)
    result = {}
    for prefix, weight in previous.items():
        for bit, probability in enumerate(kernel(prefix)):
            result[prefix + (bit,)] = weight * probability
    return result


def push_forward(level):
    refined = weights(level + 1)
    pushed = {prefix: Fraction(0) for prefix in states(level)}
    for child, weight in refined.items():
        pushed[child[:-1]] += weight
    return pushed


def expectation(level, observable):
    measure = weights(level)
    partition = sum(measure.values(), Fraction(0))
    numerator = sum((measure[x] * observable(x) for x in measure), Fraction(0))
    return numerator / partition


def quotient_error_bound(a_n, a, z_n, z):
    # Exact triangle bound, valid for positive z and z_n:
    # |a_n/z_n-a/z| <= |a_n-a|/z_n + |a| |z_n-z|/(z_n z).
    return abs(a_n - a) / z_n + abs(a) * abs(z_n - z) / (z_n * z)


def write_svg(path, checks):
    rows = "".join(
        f'<text x="42" y="{190 + 24*i}" class="row">'
        f'{name}: <tspan class="ok">PASS</tspan></text>'
        for i, name in enumerate((
            "all partitions Zₙ = 1 (7 levels)",
            "all pushforwards πₙ₊₁,ₙ*Wₙ₊₁ = Wₙ (7 levels)",
            "transported cylinder observable (6 refinements)",
            "normalized quotient stability (exact rational bound)",
        ))
    )
    svg = f'''<svg xmlns="http://www.w3.org/2000/svg" width="920" height="390" viewBox="0 0 920 390">
  <title>Original Wilson continuum transport: one shared carrier</title>
  <style>text{{font-family: sans-serif}} .title{{font-size:22px;font-weight:700;fill:#102a43}}
  .box{{fill:#e8f1fb;stroke:#1769aa;stroke-width:2}} .mid{{fill:#fff4d6;stroke:#b7791f;stroke-width:2}}
  .label{{font-size:15px;fill:#102a43}} .row{{font-size:15px;fill:#243b53}} .ok{{fill:#137333;font-weight:700}}
  .arrow{{stroke:#52606d;stroke-width:2;marker-end:url(#arrow)}} </style>
  <defs><marker id="arrow" markerWidth="9" markerHeight="9" refX="8" refY="3" orient="auto"><path d="M0,0 L9,3 L0,6 z" fill="#52606d"/></marker></defs>
  <text x="42" y="38" class="title">Same original-Wilson carrier across refinement</text>
  <rect x="42" y="70" width="230" height="70" rx="12" class="box"/>
  <text x="62" y="98" class="label">level n cylinder</text><text x="62" y="121" class="label">Wₙ, Zₙ, observable f</text>
  <rect x="345" y="55" width="230" height="100" rx="12" class="mid"/>
  <text x="368" y="84" class="label">shared middle</text><text x="368" y="107" class="label">πₙ₊₁,ₙ* Wₙ₊₁ = Wₙ</text>
  <text x="368" y="130" class="label">Eₙ₊₁[f∘π] = Eₙ[f]</text>
  <rect x="648" y="70" width="230" height="70" rx="12" class="box"/>
  <text x="668" y="98" class="label">level n+1 cylinder</text><text x="668" y="121" class="label">Wₙ₊₁, Zₙ₊₁, f∘π</text>
  <path d="M272 105 L345 105" class="arrow"/><path d="M575 105 L648 105" class="arrow"/>
  <text x="42" y="168" class="label">Exact regression: {len(checks)} checks</text>{rows}
  <text x="520" y="190" class="label">Forward: Wilson source + normalization</text>
  <text x="520" y="218" class="label">Backward: transport-compatible cylinder observable</text>
  <text x="520" y="246" class="label">Analytic H5 promotion still requires uniform bounds</text>
  <text x="520" y="269" class="label">and OS transfer-spectrum identification.</text>
</svg>'''
    path.write_text(svg)


def main():
    checks = []
    for level in range(0, 7):
        assert sum(weights(level).values(), Fraction(0)) == 1
        checks.append(f"partition Z_{level}=1")
        assert push_forward(level) == weights(level)
        checks.append(f"pushforward level {level + 1}->{level}")

    observable = lambda x: Fraction(1 + (x[0] if x else 0), 2)
    base = expectation(1, observable)
    for level in range(1, 7):
        assert expectation(level, observable) == base
    checks.append("cylinder observable transport")

    # Quotient stability with a nonzero denominator and exact rational errors.
    a_n, a, z_n, z = map(Fraction, (17, 19, 23, 29))
    lhs = abs(a_n / z_n - a / z)
    rhs = quotient_error_bound(a_n, a, z_n, z)
    assert lhs <= rhs
    checks.append("normalized quotient stability")

    out = Path(__file__).with_name("ym_continuum_transport_h5.svg")
    write_svg(out, checks)
    print(f"{len(checks)} exact continuum-transport checks PASS")
    print(f"visualization written to {out}")
    print("scope: finite projective Wilson carrier; H5 analytic promotion remains open")


if __name__ == "__main__":
    main()
