# X369 → pleccative → Leech: selected-path max-cut

**Date:** 2027-01-02  
**Status:** exact finite obstruction certificate  
**Scope:** the selected X369 source-action / Eisenstein actor / Construction-A Leech route

This note records the result of the max-cut after reusing the repository's existing X369, Golay, Eisenstein, Leech, Monster, and VOA/Griess owners. It does not recreate any of those classical or already-formalized constructions.

## Result

For the selected intrinsic order-three Eisenstein actor W:

- W^3=1;
- W is fixed-point-free over the real 24-dimensional Leech carrier;
- the concrete Leech membership and minimum-shell checks pass;
- the selected common E8^3 glue is **not** preserved;
- the selected coordinate C6 actors do **not** commute with W;
- the phase-equivariant E8^3→Λ24 transport exists modulo 3^k at every checked depth, but is not an integral real isometry;
- the full Monster intertwiner is not inhabited.

The repository now exposes these checks through:

- scripts/check_x369_pleccative_max_cut.py
- scripts/check_pleccative_intrinsic_leech_ramification.py
- scripts/check_pleccative_e8_leech_phase_3adic_isometry.py
- scripts/check_pleccative_actual_monster_actor_recognition.py

## Exact obstruction

Let K be the selected common-glue/chamber subcarrier used by the E8^3 comparison, and let W be the selected intrinsic Eisenstein rotation. The finite checker produces an explicit witness

$$x∈K,\\qquad Wx∉K.$$

Therefore

$$W(K)≠K.$$

Consequently, the following **specific** identification is impossible:

$$\\text{selected X369 coordinate }C_6\\;≡\\;W\\quad\\text{inside the selected common }E_8^3\\text{ glue}.$$

The contradiction is direct: a glue-preserving intertwiner would transport the source glue to K, while the selected actor sends a member of K out of K.

This is a sharp obstruction to the selected chart/actor choice. It is not a universal theorem that no X369 action can ever act on the Leech lattice. A different integral actor, a different explicit glue chart, or a different source action may still work; that alternative must be constructed rather than inferred from order, dimension, or phase notation.

## What the 3-adic result does and does not give

The existing phase checker constructs T_k modulo 3^k satisfying

$$T_k W_{E_8^3}\\equiv W_{Λ}T_k\\pmod{3^k}$$

and preserves the relevant bilinear form modulo 3^k through Newton correction. This is a genuine phase-equivariant local result.

It does **not** supply

$$T^\\mathsf{T}G_{Λ}T=G_{E_8^3}$$

over the integral real lattice, nor does it identify the original common ambient chart. Thus the local 3-adic transport cannot be promoted to the integral Leech bridge without a new global witness.

## What is already paid

The following are not remaining problems:

- X369's finite signed S3 source generators and their native-grid adjacency preservation;
- the 3^9 native source geometry;
- explicit ternary Golay and Mathieu owners;
- the concrete Construction-A Leech carrier and membership checks;
- the selected intrinsic Eisenstein order-three Leech actor;
- selected C6 common-glue/chamber checks;
- phase-equivariant 3-adic transport;
- existing Base369/3B and literal VOA/Griess action/product interfaces.

## Downstream consequences

The Monster/VOA steps remain downstream:

1. no X369-specific source-to-Leech action map has been admitted for this selected path;
2. no X369-specific map into the genuine Griess carrier has been inhabited;
3. the pants/trialectic seam has not been shown to preserve the Griess mode-one product;
4. 196884=(5·2)3^9+(3·2)3^2 remains exact typed arithmetic, not a character decomposition.

The correct next positive theorem is therefore one of:

- construct an alternative integral actor and an explicit source-action intertwiner that preserves the chosen glue and bilinear form; or
- change the glue/chart and prove the complete source-to-lattice map; or
- formalize the failure of the X369 generators to preserve the selected glue as the source-side obstruction.

Only after one of those is paid should the Griess product weld and character trace be attempted.

## Attribution boundary

This result does not claim new Golay, Leech, Eisenstein, Monster, VOA, or Griess mathematics in isolation. The possible new result is the X369-specific positive intertwiner or the exact obstruction to it. The certificate preserves the repository's attribution and fail-closed rules.
