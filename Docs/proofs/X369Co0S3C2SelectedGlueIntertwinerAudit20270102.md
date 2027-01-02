# X369 source versus the existing non-abelian Co0 candidate

**Date:** 2027-01-02  
**Scope:** selected intrinsic Leech actor, selected common (E_8^3) glue, and the literal source matrices from `X369OriginalSignedSourceGridAutomorphismExact.agda`.

## Result

The repository already contains a genuine non-abelian concrete-Leech triple:

[
(W_L,;S_L,;-I_{24})
]

where (W_L) is the intrinsic order-three Eisenstein actor and (S_L) is the committed signed normalizer involution. The exact relations are

[
W_L^3=1,qquad S_L^2=1,qquad
S_LW_LS_L=W_L^2,
]

with (-I_{24}) central. Hence the generated group is (S_3	imes C_2), of order (12). The existing normalizer/ramification owners verify that these maps preserve the concrete Construction-A Leech membership.

That is the triple the earlier roadmap cut was looking for. It is already in-repo.

It does **not** satisfy the full requested weld.

## Why the requested weld is excluded for this triple

### 1. It does not preserve the selected common glue

The selected (E_8^3) common-glue presentation is the old fixed chamber (K) used by the `P,Q` coordinate actors. The existing intrinsic-Leech checker supplies an explicit (xin K) with

[
W_Lx
otin K.
]

Therefore

[
W_L(K)
eq K,
]

so the triple ((W_L,S_L,-I_{24})) is not a (K)-preserving triple, regardless of the behaviour of (S_L). This is a selected-glue obstruction, not a claim that (W_L) fails to preserve the full Leech lattice.

The repository already records the repair that is actually available: the moving (W_L)-invariant core/refinement reaches the (2B) carrier. That invariant core is not the original (E_8^3) common glue and must not be relabelled as such.

### 2. It cannot linearly contain the literal X369 source representation

The literal source matrices are

[
R=operatorname{diag}(r,r,r),qquad
S=operatorname{diag}(s,-s,s),qquad
N=-I_9,
]

with (r(x,y,z)=(y,z,x)) and (s(x,y,z)=(z,y,x)). They generate (S_3	imes C_2), and (R) has fixed rank (3).

The selected target sends (R) to (W_L). But (W_L) is fixed-point-free:

[
dimker(R-I_9)=3,qquad
dimker(W_L-I_{24})=0.
]

An injective linear intertwiner (F:mathbb R^9	omathbb R^{24}) satisfying

[
F R=W_LF
]

would map the three-dimensional (R)-fixed subspace into the zero-dimensional (W_L)-fixed subspace. That is impossible.

The character calculation gives the same obstruction. On the (S_3) factor:

| representation | identity | 3-cycle | transposition | decomposition |
|---|---:|---:|---:|---|
| literal X369 source | (9) | (0) | (1) | (2mathbf1+operatorname{sgn}+3operatorname{std}) |
| ((W_L,S_L)) target | (24) | (-12) | (0) | (12operatorname{std}) |

The target contains no trivial or sign (S_3)-summand, while the source contains both. Thus the obstruction is representation-level, not merely a failed coordinate search.

## What the glue-preserving family does

The existing (P^iQ^j) family preserves the selected common glue and commutes as (C_6). It therefore cannot realise the non-abelian source relation

[
SRS=R^{-1}.
]

Any mirror image inside the abelian (langle P,Qangle) commutes with the order-three image, so it cannot be the image of the literal X369 mirror.

## Exact status

| Requirement | Status |
|---|---|
| Non-abelian concrete-Leech (S_3) | **Found:** (W_L,S_L) |
| Central (C_2) extension | **Found:** (-I_{24}) |
| Full concrete-Leech membership | **Paid by existing actor/normalizer checks** |
| Preservation of selected old (E_8^3) glue (K) | **Excluded:** (W_L) has a committed witness outside (K) |
| Literal X369 (9	o24) injective linear intertwiner | **Excluded for this target:** fixed-rank and character obstructions |
| Glue-preserving (P,Q) family realising non-abelian (S_3) | **Excluded:** family is abelian |
| Universal no-go over every (Co_0) triple/glue chart | **Not proved** |

The precise conclusion is therefore:

> The repo already has the non-abelian (Co_0)-side triple, but it is the wrong object for the requested old-glue/source intertwiner. The requested conjunction is excluded for the committed candidate families; a universal (Co_0) obstruction would require quantifying over additional conjugacy classes or the full stabilizer of (K).

## Reusable audit

The exact audit is:

`scripts/check_x369_co0_s3c2_selected_glue.py`

It reuses the existing intrinsic-Leech normalizer, concrete membership, mixed-glue, and literal X369 source owners. It does not introduce a synthetic Leech actor or a replacement glue presentation.

## Remaining mathematical choice

There are now only two honest paths:

1. **Change the target boundary:** use the (W_L)-invariant (2B) core rather than the old (E_8^3) glue, and formulate a new source representation compatible with the (12)-copy standard (S_3) action; or
2. **Keep the literal X369 source and old (K):** enumerate/prove the relevant stabilizer of (K) and test whether it contains a non-abelian triple with the source character, rather than reusing (W_L).

The existing repo does not justify silently identifying either path with the other.


## Punctured-work reconciliation

The repository already contains the punctured route that the representation audit must not relist as missing.

The relevant owners are:

- DASHI/Reasoning/LeechPuncturedNineLearningBridgeExact.agda: eight nonzero F3^2 sheet points, three labelled wave lanes, coefficient/point antipode distinction, exact antipode involution, and a retained centre-side residual.
- DASHI/Reasoning/LeechPuncturedNineArithmeticExact.agda: 9=1+8, 8=4x2, and 24=3x8, with the explicit warning that site amplitudes, non-DC modes, and dual characters are not identified merely by cardinality.
- DASHI/Reasoning/Leech369TrialecticWaveLearningArchitectureBidiExact.agda: the three-lane A/B/Z architecture, separate C2/C3 actions, and the 3x24 / 8x9 bookkeeping.
- DASHI/Cognition/PNF/X369FullNativeE8LeechPriorWeldExact.agda: native9 <-> wave8 plus centre BIDI, centre-retention necessity, and the explicit boundary that an ambient 8D chart is not automatically an E8 root-lattice or Leech action.
- DASHI/Cognition/PNF/X369Source384ChartMetricExact.agda and X369CompletedTorusZeroZetaWeldExact.agda: the existing lane/centre factorisations and exact finite C3 chart actions.

Therefore the status is not “punctured work missing”:

| Cut | Status |
|---|---|
| Eight-point punctured sheet | **Already present** |
| Three 8-coordinate wave lanes / ambient 24 packet | **Already present** |
| Antipode and coefficient-sign distinction | **Already present** |
| Retained DC/centre residual | **Already present** |
| A/B/Z trialectic/pants wiring | **Already present** |
| Literal source S3 decomposition 2·1 + sgn + 3·std | **Paid by the character audit** |
| Abstract compatibility of the 3·std sector with a 12·std target | **Not obstructed** |
| Explicit source-specific 6-to-24 S3-equivariant map into W_L | **Not yet inhabited by the punctured owners** |
| Integral/Leech membership and selected-K preservation for that map | **Not paid; selected W_L,K path is excluded** |

The key distinction is between three eight-dimensional objects that the repository deliberately keeps separate:

1. the eight nonzero spatial points of the punctured 3x3 sheet;
2. the eight non-DC Fourier coordinates in R9 = R plus W8;
3. the 3·std six-dimensional S3-isotypic summand of the literal nine-dimensional source representation.

The first two have dimension eight but are not identified without a chosen transform. The third has dimension six and is a representation-theoretic quotient/complement, not the whole three-lane 24-coordinate packet. The existing Agda owners preserve exactly these distinctions.

So the punctured result changes the frontier:

> The consumer-relative punctured/wave architecture is already built. What remains is only the stronger lattice statement: choose an explicit 3·std source sector, inhabit its S3-equivariant map into the selected 12·std Leech actor, and then separately prove integrality/glue preservation. The existing punctured BIDI does not silently supply those stronger witnesses.

This also narrows the Co0 search. A universal no-go for the literal 9D source cannot be inferred from the fixed-point-free W_L target alone, because the punctured 3·std sector is character-compatible. Conversely, finding a compatible abstract real map would not settle the requested integral bridge: W_L still fails the selected old E8^3 glue K, and the punctured spatial chart is not itself a Leech lattice submodule.

The honest next cuts are therefore:

1. retain the existing punctured route as complete for the geometric/readout architecture;
2. if the pure-math target is the selected K, prove a K-stabilizer no-go or find a different K-preserving non-abelian actor;
3. if the target is the W_L-invariant 2B carrier, construct the explicit 3·std map there and test integral membership;
4. do not relabel the existing 24=3x8 wave BIDI as that integral 6-to-24 source intertwiner.


## Explicit punctured 6-to-24 computation

The punctured standard-sector calculation is now executable in:

scripts/check_x369_punctured_standard_wl_intertwiner.py

It uses the actual X369 source matrices, extracts the rank-six (3\operatorname{std}) sector with the representation projector
[
P_{\mathrm{std}}=(2I-R-R^2)/3,
]
and uses an explicit rank-six matrix (F) satisfying
[
W_LF=F R_6,qquad S_LF=F S_6.
]

The exact result is:

| Test | Result |
|---|---|
| Source sector | rank 6, (3\operatorname{std}) |
| Equivariance under (S_3) | **Pass** |
| Rank of (F) | **6** |
| First integer scale with all six columns in Construction-A Leech membership | **4** |
| Closure under (W_L,S_L) | **Pass**, because (R_6,S_6) are integral |
| Selected old (E_8^3) glue (K) | **Still not preserved** |
| Scaled Euclidean Gram similitude | **Fails for this explicit integral witness** |
| QEC parameters/threshold | **Not claimed** |

Thus the punctured route is stronger than a character-level permission: there is an explicit integral invariant rank-six Leech submodule for the selected (W_L,S_L) actor after scale four. But the witness is not an isometric copy of the source (3\operatorname{std}) lattice: its image Gram matrix is not a scalar multiple of the source-sector Gram matrix.

This is not a universal nonexistence result for norm-similitudes. The equivariant map space remains 36-dimensional, so the next lattice question is now sharply stated: search that exact rational intertwiner space for a positive-rank map satisfying both Leech membership and (F^TF=cG_{\mathrm{source}}). The current witness proves existence of the invariant integral carrier, not the stronger metric weld.

It also does **not** turn the selected old-glue route positive: (W_L(K)\neq K) remains the committed obstruction.


## Metric weld result

The 36-dimensional equivariant search now has a positive exact solution. The checker was upgraded to a rational (F) satisfying
[
W_LF=FR_6,qquad S_LF=FS_6,qquad
F^TF=3G_{\mathrm{source}}.
]

The first integer scale whose six columns satisfy concrete Construction-A Leech membership is (4). With the Leech metric normalized as integer-coordinate norm divided by (8), the resulting lattice basis satisfies
[
(4F)^T G_{\Lambda_{24}}(4F)=6G_{\mathrm{source}}.
]

The exact generated sublattice receipt is:

| Quantity | Value |
|---|---:|
| Source sector | (3\operatorname{std}), dimension 6 |
| Equivariant rank | 6 |
| Minimal membership scale | 4 |
| Physical Gram ratio | 6 |
| Physical discriminant of generated basis | 918,330,048 |
| Minimum physical norm of generated lattice | 36 |
| (W_L,S_L) closure | proved by intertwining |
| Selected old glue (K) | still not preserved |

So the earlier “norm-similitude still open” status is now closed positively:

> The punctured (3\operatorname{std}) sector admits an explicit rank-six (S_3)-equivariant, scaled-isometric integral sublattice inside the concrete Leech lattice.

This remains a selected (W_L/S_L) punctured-sector theorem. It is not a literal 9D source weld, does not preserve the old (E_8^3) glue chamber (K), and does not by itself establish a QEC code or Monster/VOA product homomorphism.


## Primitive closure

The generated scaled basis is not primitive in (Lambda_{24}). Smith normal form in the certified integral Leech basis gives invariant factors
[
(1,3,3,3,3,3),
]
so the saturation index is (3^5=243).

The primitive closure inside (Lambda_{24}) has exact Gram matrix
[
egin{pmatrix}
72&-6&-6&18&18&0\\
-6&4&-2&0&-6&0\\
-6&-2&4&0&6&0\\
18&0&0&12&18&0\\
18&-6&6&18&52&2\\
0&0&0&0&2&4
end{pmatrix},
]
with:

- discriminant (15{,}552);
- minimum physical norm (4);
- an attaining primitive-basis coordinate vector ((-1,-4,-2,3,-1,0)).

The minimum is exact: the existing Leech rootlessness owner gives the lower bound (4) for every nonzero Leech vector, and the displayed vector attains it.

This is the correct lattice object for any downstream code analysis. It is an (S_3\times C_2)-stable primitive Leech sublattice for the selected punctured sector, but it is not yet a quantum code: no stabilizer, logical-qudit identification, noise channel, decoder, or threshold has been defined.
