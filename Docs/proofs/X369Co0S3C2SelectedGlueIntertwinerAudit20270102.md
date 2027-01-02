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
