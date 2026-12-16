# P.408 GB3 same-witness dual and remaining reserve

This source surface is recovered from the pinned P.408 owner branch
`origin/agent/ym-p408-physical-cell-determinant-20261209` at commit
`1ded9af15e`. Wilson, Lüscher, and Bałaban are source calibration; the
finite dual identities and scope correction below are DASHI constructions.

## Same overlap object

On the original overlap law

`π_* = K^(L_bridge-b) K^(L_bridge+b) dm² / Z`,

let `L Z = K^b Z`, `R Z = Z K^b`, `A = L-R`, and `S = L+R`. The two
operators commute. For the two existing conditional extensions from the
overlap to the original cut pair, define

`r = (A_ext* - B_ext*) f`, `g_J = E[r | J]`,

where `J` is the admitted geometric sigma-field. The physical test
`z_g = K^(L_bridge-b) g_J / sqrt(Z)` gives the same-object identities

`Re <X, (L-R) z_g> = ||g_J||²`,

`|| (L+R) z_g || ≤ 2 ||g_J||`.

Therefore the complete physical response obeys

`E ≥ ||g_J||²`.

This is the missing useful direction for CSK10: it supplies sign and the
physical cost on the original overlap law, without a pin-to-time shortcut or
a new shorter-period normalization.

## Exact remaining weld

The dual construction does not prove the strict physical margin. The required
same-witness producer is still

`||g_J||² ≥ δ_G D - r D`, with `D = M+ε`,

where `r` pays moving-mark, normalization, and ordered-limit losses. Equivalently
one may prove the original far-band alternative. The finite parity and
visibility controls do not imply this lower bound: soft two-state transfers
make the normalized quotient tend to zero, and an abstract positive parity
channel can have negative signed numerator. Those are diagnostics, not Wilson
counterexamples.

The exact finite regression is
[`check_ym_gb3_same_witness.py`](../../scripts/check_ym_gb3_same_witness.py).
It validates the dual identities and negative controls only; it does not
close the uniform Wilson reserve or the Clay endpoint.

## Five-role boundary

Once the indexed reserve is inhabited, the existing CSK10 bidi consumer feeds
the cutoff-uniform mass-gap role. The other four Clay roles still require their
same-construction continuum, local/OPE/stress, and nontriviality inputs. The
five-role compiler already composes those inputs without a new endpoint
adapter.

Primary source attribution: Wilson, *Confinement of Quarks*, Phys. Rev. D 10
(1974), DOI [10.1103/PhysRevD.10.2445](https://doi.org/10.1103/PhysRevD.10.2445);
Lüscher, Commun. Math. Phys. 85 (1982), DOI
[10.1007/BF01614090](https://doi.org/10.1007/BF01614090). The dual construction
and its formal status are DASHI extensions, not claims that those sources prove
the P.408 reserve.
