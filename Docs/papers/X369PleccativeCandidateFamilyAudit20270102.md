# X369 pleccative candidate-family audit

**Date:** 2027-01-02  
**Scope:** the explicit actor families already present in dashi_agda.

This audit is deliberately finite. It checks the six explicit actor families P^i Q^j and the selected intrinsic Eisenstein actor W (and W^2). It does not enumerate Co_0, and it does not invent a source-to-Leech coordinate map.

## Existing family result

The six coordinate actors already supplied by the repository satisfy:

- order-three/order-two C3 x C2 relations;
- mutual commutation;
- preservation of the selected common-glue lattice presentation.

They therefore provide a compatible **coordinate C6 action**.

However, the order-three member has a nonzero real fixed space. It is not a fixed-point-free Eisenstein complex structure of the type supplied by the intrinsic actor W.

The intrinsic actor W (and W^2) satisfy:

- order three;
- real orthogonality;
- fixed rank zero;
- integral action on the concrete Leech presentation.

But the selected W route fails both selected compatibility conditions:

- it does not preserve the selected E8^3 common glue;
- it does not commute with the selected coordinate P,Q actors.

## Exact conclusion

| Candidate family | Common glue | C6 commutation | Fixed-point-free order-three actor |
| --- | ---: | ---: | ---: |
| P^i Q^j, 0 <= i < 3, 0 <= j < 2 | yes | yes | no |
| W, W^2 | no | no | yes |

Thus the checked family contains:

- a compatible coordinate C6 action;
- a compatible fixed-point-free Eisenstein actor;
- but no single actor satisfying both roles.

This does **not** prove a universal Co_0 obstruction. It proves only that the already-present explicit candidates separate at this boundary.

## What remains genuinely unpaid

The repo still lacks a source-specific map

    {X369 signed source generators} -> {one certified Leech actor family}

that proves lattice membership, real bilinear-form/norm preservation, glue transport, and generator intertwining.

The existing native X369 generators are sourceRotate, sourceMirror, and sourceNegative in DASHI/Cognition/PNF/X369OriginalSignedSourceGridAutomorphismExact.agda. Their finite grid automorphism laws are already proved there, but the module explicitly does not assert a Leech action.

The next theorem is therefore one of:

1. construct that source-to-actor alignment for a wider certified family; or
2. prove that no actor in a specified finite family can satisfy the source, glue, and commutation laws.

The Monster/VOA/Griess weld and the 196884 representation calculation remain downstream of this source-action boundary.
