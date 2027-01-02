# X369 primitive-Leech 3-primary isotropic cut

## Scope

This checker is the next consumer cut after the primitive rank-six
discriminant classification. It works with the exact presentation

```text
D = L*/L = Z^6 / G Z^6
q([y]) = yᵀ G⁻¹ y mod 2Z
```

for the primitive Gram matrix `G`, extracts the 3-primary component, and
enumerates its q-isotropic subgroups. The executable owner is:

```text
scripts/check_x369_primitive_leech_3primary.py
```

## Exact result

| object | result |
| --- | --- |
| 3-primary group | `(Z/3)^3 ⊕ Z/9` |
| order / exponent | `243` / `9` |
| 3-torsion layer | `(Z/3)^4`, order `81` |
| q-zero elements in `D₃` | `27` |
| q-zero elements in `D₃[3]` | `27` |
| q-values on `D₃[3]` | `0:27`, `2/3:36`, `4/3:18` |
| all q-isotropic subgroups | `1` trivial, `13` of order `3`, `4` of order `9` |
| maximal q-isotropic subgroups | `4`, all order `9` |
| `W_L/S_L`-invariant isotropic subgroups | trivial plus one order-`3` subgroup |
| invariant maximal isotropic subgroups | **none** |

The unique nontrivial invariant subgroup has representatives, in the
discriminant presentation used by the checker,

```text
(6,0,0,0,0,0), (12,0,0,0,0,0).
```

It is fixed setwise by both actors; `W_L` fixes its two nonzero elements and
`S_L` exchanges them. The corresponding even overlattice has discriminant

```text
15552 / 3² = 1728.
```

The four order-nine maximal isotropic subgroups would give discriminant
`15552 / 9² = 192`, but none is invariant under the selected `W_L/S_L`
action.

## Interpretation boundary

This is a concrete obstruction to an actor-symmetric **maximal** isotropic
extension on the selected primitive carrier. It is not a no-go for every QEC
construction: a non-maximal invariant isotropic subgroup exists, and a QEC
adapter may use a different bilinear/symplectic structure or relax full
`W_L/S_L` invariance.

No rate, distance, decoder threshold, or physical code claim is made here.
Those require an explicit encoding/noise/readout contract after the
discriminant form is fixed.
