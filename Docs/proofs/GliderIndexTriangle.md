# Return, shared labels and the triangle contraction

DASHI extension of [4a782721](https://github.com/chboishabba/dashi_agda/commit/4a782721eb98f34ccec98bd2ea70e626b6ac2538), 18 December 2026.
The [Agda source](../../DASHI/ArithmeticGeometry/GliderIndexTriangleExact.agda)
uses AttributedSourceCore, ScientificWorkAttributionExact and
SnowballAttributionProvenanceInvariantExact under the [source policy](../SourceAttributionPolicy.md).
The names below are screenshot credits only. No original post URL was
verified. The locators identify supplied evidence, not publication dates.

| Displayed credit | Supplied file | Bounded use |
|---|---|---|
| Jim Santsaver (@santsaver) | image(20261218-044925).webp | Proposal relating Petri conservation, recursive identity, proper time and FVR. Motivates separate checks. |
| Max (@Maxwh18) | image(20261218-044934).webp | Visual interpretation of matrix multiplication as a triangle. |
| Ryan Hendrix (@WhatMathMeans) | image(20261218-044958).webp | Juxtaposition of a three-map return with a shared-index tensor. |

These images do not establish priority, equivalence of the named programmes,
a commutator representation, or a definition of physical fidelity. The
counts, tests and four-label construction here are DASHI work.

## Three different questions

For Petri background see T. Murata, [Petri nets: Properties, analysis
and applications](https://doi.org/10.1109/5.24143), 1989. Our finite
net has one place per stage and slot. Each enabled firing removes one
token and deposits one token. The all-ones row annihilates every incidence
column. Four sources can still feed one destination. Even a permutation
of four unit tokens preserves the unlabelled marking while changing paths.

For maps p=μ₃, q=μ₂, r=μ₁, compare each initial label i with j=p(i),
k=q(j) and l=r(k), after converting each stage to its declared label
chart. The [checker](../../scripts/check_glider_index_triangle.py) returns
three exact counts over four inputs. They count l=i, i=j=k, and both.
Dividing each by four gives three separate fractions. These are proposed
diagnostics only. The screenshot supplies no operational FVR formula.

A swap of two disjoint pairs followed by its inverse and identity scores
(4,0,0). Identity twice followed by that swap scores (0,4,0).
Checking all three local label equalities implies return of the label
by transitivity. State identity further requires an injective decoder
on the starting chart. The Agda module proves this implication and
the converse last-edge condition given the diagonal and state identity.
It uses the earlier consumer bridge for a two-history obstruction and repair.

## Matrix multiplication and equality

For the graph interpretation see M. Christandl and J. Zuiddam,
[Tensor surgery and tensor rank](https://doi.org/10.1007/s00037-018-0164-8),
Computational Complexity 28, 27–56 (2019), [preprint](https://arxiv.org/abs/1606.04085).
The matrix triangle contracts Σ Aᵢⱼ Bⱼₖ Cₖᵢ = tr(ABC).
Its three edge indices can vary independently. For row-source permutation
matrices the trace counts returning inputs. In contrast the three-leg
copy tensor δᵢⱼδⱼₖ retains only a common index. With four labels there
are 64 index triples versus four diagonal triples. The matrix tensor
has three paired-index legs, whereas the copy tensor has three single-index
legs. No equality of tensor types is assumed. A dense integer example
checks cyclic invariance and rejects arbitrary interchange of two factors.

## Exact repair cost on a fixed common chart

For d labels all (d!)³ triples of permutations preserve the total.
Precisely (d!)² have identity composite because the last map must invert
the first two together. Only the all-identity triple also fixes every
intermediate label. With the endpoint fixed, the two prefix permutations
p and s=q∘p are free. They reconstruct q=s∘p⁻¹ and r=s⁻¹. Thus recovering
the whole closed history requires exactly (d!)² tags. Recovering just the
two intermediate labels for one specified input requires d² tags since
the two permutations can send it independently to arbitrary labels.

For d=4 the checker exhausts 13824 triples, reconstructs all 576 closed
histories and finds all 16 intermediate pairs for each fixed input. This
requires 10 and 4 fixed-width bits respectively, with no efficiency claim.
The separate Boolean question of whether a path stayed diagonal needs
only a flag. These counts concern the stated permutation model.

## Same labels in different storage orders

The four possible gcd labels of the earlier [Hecke experiment](HeckeGliderTiles.md)
are side information about the target 72. They are not inferred from each
earlier index. At stage n represent g by M(n)M(g) with the existing
[GL1 register](GliderShtuka.md). Division by M(n) and decoding recovers g.
Store the four words in alternating ascending and descending order to
force nonidentity slot permutations. Multiplication by M(n'/n) gives the
next representation. The last stage is compared with the first after
decoding. Neither the polynomial, the clock nor the full arithmetic state
returns. The epoch is a discrete execution counter, not physical proper time.

The [local recursive host](../../scripts/check_recursive_hecke_tiles.mjs)
checks epoch, label set, polynomial words, edge permutation, actual
transport and each local label. It compares endpoints independently.
A resealed, cancelling pair of swaps passes endpoint equality and fails
the intermediate check. A duplicate target, stale epoch and false chart
also fail. These extend the prior six rejection cases.

## RSA and quantum evidence boundary

The existing [Shor/RSA join](../../docs/shor_rsa_quantum_join.md) separates
finite certificates from quantum probability and physical execution.
[ShorCertifiedInputCostBoundaryExact](../../DASHI/Crypto/ShorCertifiedInputCostBoundaryExact.agda)
also separates a supplied input from evidence of its acquisition and cost.
Here the checked label is supplied explicitly. Token conservation,
a successful return and a worker receipt confer no post-quantum security,
hardware or resource guarantee. No cryptographic code changed.

## Reproduction

    python3 scripts/check_glider_index_triangle.py
    node scripts/check_recursive_hecke_tiles.mjs
    DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh DASHI/ArithmeticGeometry/GliderIndexTriangleExact.agda

Python and Node checks passed, including all ten rejections. The wrapper
stopped before elaboration because Agda and Nix were absent. The Agda
source has no kernel acceptance receipt. No first-publication claim.
