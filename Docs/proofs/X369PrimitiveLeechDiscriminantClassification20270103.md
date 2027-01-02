# X369 primitive punctured-Leech discriminant certificate

## Scope

This is the first consumer-side cut after the positive rank-six
`3·standard → W_L` intertwiner. It classifies the primitive closure of that
image as a concrete sublattice of the repository's Construction-A Leech
carrier. It does not promote the result to a named catalogue lattice, a QEC
code, or a Monster/Griess representation.

The executable owner is:

```text
scripts/check_x369_primitive_leech_discriminant.py
```

It reuses the existing exact membership predicate, rank-six intertwiner,
Smith saturation calculation, and complete norm-four Leech-shell owner.

## Paid invariants

Let `L` be the primitive rank-six closure and `G` its physical Leech Gram
matrix.

| invariant | exact value |
| --- | --- |
| rank | `6` |
| determinant / discriminant | `15552 = 2^6 · 3^5` |
| Smith invariants of `G` | `(2, 2, 6, 6, 6, 18)` |
| discriminant group | `Z/2 ⊕ Z/2 ⊕ (Z/6)^3 ⊕ Z/18` |
| minimum physical norm | `4` |
| kissing number | `12` |
| norm-four shell families | `8` `two_four` + `4` `octad` |
| named catalogue isometry class | deliberately not asserted |

The discriminant quadratic form is retained exactly as

```text
q([x]) = xᵀ G⁻¹ x  (mod 2Z),   [x] ∈ L*/L.
```

The checker emits `G⁻¹`, so the form is an executable rational object rather
than a prose label. The pairwise inner products of the twelve norm-four
vectors are:

```text
(-4): 6,   (-2): 12,   0: 36,   (+2): 12.
```

This rejects the casual identification with a direct `A₂³` presentation:
the determinant and shell data do not match that direct sum. It is not enough,
by itself, to assign a different named isometry class.

## Actor action

The existing `W_L` and `S_L` actors preserve `G` on the primitive basis and
obey:

```text
W_L³ = 1,   S_L² = 1,   S_L W_L S_L = W_L².
```

The induced action on `L*/L` is contragredient, `A ↦ A⁻ᵀ`, and is emitted by
the checker together with the primitive-basis action. The discriminant form is
therefore now an actor-bearing finite object, not only an order calculation.

## What this closes

Step 1 of the consumer roadmap is paid for the selected primitive carrier:

1. primitive closure is explicit;
2. discriminant group structure is explicit;
3. quadratic-form input is explicit;
4. the existing `S₃ × C₂` actor action descends to the discriminant;
5. the complete norm-four shell and kissing number are checked.

## What remains

The next cut is the Step 2 consumer adapter:

1. split the discriminant group into its 2-primary and 3-primary parts;
2. compute the induced quadratic/bilinear form on the 3-primary part;
3. enumerate isotropic and maximal isotropic subgroups under the selected
   form;
4. only then define a ternary/GKP-style encoding and calculate rate/distance;
5. compare its decoder/noise behaviour with named six-dimensional baselines.

No QEC parameter, threshold, or physical claim is made until those adapter
conditions are paid.
