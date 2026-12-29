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
# GB6–8 — actual dual parity obstruction and same-F OPE adapter

15 December 2026. Entry #1589 f4dc1d7f, 948 commits, mergeable.
Johl Brown / DASHI, ChatGPT-assisted. Reuse TG139 GB1–5,
TG140 OD1–5, TG116 WT7–11, TG143, PM17 and original P.408.
Classical spectral calculus and conditional expectation adjoints;
Wilson/Luscher/Balaban and JMD provenance retained. Pinned external
yang-mills-group/YM@55ba9fc36293b3f4d52c6b1f813169a0be76ee98:
AcceptanceSpec.lean c8ba61da441bd8052877d789d2f67de78a4cccd6,
CombinedAcceptance.lean 2b22d1c94ca5b21fdfaae89e97e6c05ad7096af9,
OPESpec.lean c470f0afb57744ce2f0596e97033de747de5fa5f,
OPECheck.lean 87baa3e02f36aee7b611bac2fe940c504c01c87c.
Credit original donor and review authors; no independent derivation of
their source theorems. New work is the exact scope correction,
proposed dual countercontrols and same-witness source adapter.

## GB6. Actual commuting left/right transfer; parity does not pay GB3

On Hilbert–Schmidt kernels let L Z=K^b Z, R Z=Z K^b,
A=L-R, S=L+R, C=A/S on the positive joint support.
These commute exactly: [R,L]=0. Theta is kernel adjoint
(or real transpose in the real control); Theta A Theta=-A,
Theta S Theta=S. Equal-pad self-adjoint real mark gives skew X,
and Theta A X=+A X. L²-R² maps odd to even, not to zero.
For a reflection-even B preserving the parity of X, proposed
z=A B X gives

  Re<X,A z>=Re<A² X,B X>,    S z=(L²-R²) B X.

No general positivity from B>=0, and no commutator remains
in the second identity. A vanishing diagonal pairing against X
is not a vanishing vector or its norm.

Two-state strictly positive symmetric transfer eigenvalues 1,rho,
b>=1, t=rho^b; in paired ij,ji coordinates choose X=(1,-1),
D=2, B=I. Then S z=(1-t²)(1,1) !=0,
<X,A z>=(1-t)² D, and exact normalized dual quotient equals
(1-t)/(1+t). It tends to zero at a soft transition. In this
fixture E/D=(1-t)²/t and Jensen GB2 is equality. The best
possible dual quotient over arbitrary admissible z is
||C X||/sqrt(D) (density of range S on joint positive support).
This is the already supplied TG139 converse, not a way to
manufacture a common physical lower bound. Reflection parity
or rescaling z cannot evade it.

Even numerator sign can fail when a channel carries >D/2.
Use a finite strictly positive symmetric stochastic K with
orthogonal eigendirections (1,1,1),(1,1,-2),(1,-1,0) and
eigenvalues 1,7/8,1/4 respectively. In the two orthonormal skew
pair directions joining the first eigendirection to the others,
take b=1, X=(3,1), B=orthogonal projection onto (3,-1).
Then D=10, <X,BX>=32/5 (>D/2), but
  <A²X,BX>=-27/80.
Extend B as a parity-preserving positive contraction, complement
I-B gives exact visibility cover. These are abstract finite
positive transfer/channel controls, NOT actual Wilson/PS7 channels
or counterexamples to Wilson mass gap. They disprove inference
from visibility, positivity and parity alone.

## GB7. Reuse already-owned TG140 projected physical dual

The actual overlap law is pi_*=K^(L_bridge-b) K^(L_bridge+b) dm²/Z,
not a fresh shorter-period law. Let A_ext,B_ext be TG140's two
conditional extensions from this overlap to the original cut pair.
For f=W X, r=(A_ext^*-B_ext^*) f, any admitted geometric
sigma-field J on overlap, g_J=E[r|J]. The actual test
z_g=K^(L_bridge-b)g_J/sqrt(Z) gives exactly
  Re<X,(L-R)z_g>=||g_J||²,
  ||(L+R)z_g||<=2||g_J||.
Hence E>=||g_J||². This already supplies sign and physical cost,
without proposed squared-contrast ansatz or pin-to-time shortcut.
Required forward estimate remains ||g_J||²>=delta_G D on
the actual late slow witness, or a direct original P.408/GB3 OR route.
No claim of additional contraction merely from pads or parity.
The regularizer and full signed PM59/62 restoration remain fallback.
PM17 all-group faithful representation uses the induced normalized
trace Lie metric, matrix Casimir C_rho=-sum v_a², d=dim G,
Lambda=||C_rho||, 0<=Z_e<=Lambda X_e and
Q_e+h_e+d B=(2B+Lambda) X_e. For irreducible rho C_rho=d I;
for reducible rho keep the actual matrix Casimir and normal component.
Neither this local identity nor group classification supplies a
uniform all-group electric comparison or GB3 lower bound.
G-dependent constants also include metric, representation, support,
moment, calibration and clock bounds; not only Coxeter and center.

## GB8. Same-F OPE adapter already available in pinned source

CombinedAcceptance g hg b is
 exists C : Family g.core, C.path.levels.clock.kernel.penalty=b
 and forall p : Extraction.Order, exists q,S,
 F : Spec.Final C (p.refine q) S, Accepted hg F.
The source theorem calls YangMills.constructed once, then
accepted_of_source on the SAME F. Accepted.source is
SourceConclusions hg F, including witnesses L,Q,M,X and
hpublic : (YangMills.hierarchy F Q).Properties o.per
alongside contacts, Independent.Core, reconstruction, every-phase
axioms, separated/nested OPE, trace, contact and first-order clauses.
OPECheck.from_source takes T.OperatorProductExpansion and proves
CommonOPE T. OPECheck.constructed itself applies from_source hT.ope
to T.Properties. Thus taking T=YangMills.hierarchy F Q and applying
from_source hpublic.ope is the minimal same-F composition.
Do NOT use the separate existential OPE.constructed.
No new diagonal compactness or selection is needed for this
specific join. The source hpublic already lives on the selected
F and Q. CommonOPE gives explicit radii before phase and positions,
coefficient and controlled remainder with given degree labels.
The scope does not prove explicit perturbative coefficients or
the full independent all-field OS interface.
The draft DonorSameWitnessOPE.lean contains commonOPE_of_accepted
and combined_acceptance_with_commonOPE with exactly the existing
family/order/table/F plus that hierarchy. It is source-written
against the pinned donor signatures, not compiled here (Lean/Lake
unavailable). Do not represent it as a verified donor modification.
Independent proof of source semantic scope, full all-field
physical correspondence, contact/normalization at required scope,
same-H/coverage and trust remain. Supersedes the previous
roadmap wording treating the OPE witness identification itself
as an unconstructed mathematical lemma; only the minimal adapter
and its actual verification are required for that particular join.
The review's warning about splicing two existential endpoints
remains correct.

## Verification and exact remaining cut

scripts/check_ym_gb3_same_witness.py: 340 exact rational assertions
PASS locally, OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s.
Executed blob f8abcbe826e74da69161aa43640819f7cf2346ba.
No full continuous Wilson equilibrium, new strict physical
attenuation, formal kernel, CI or independent acceptance.
B2/L5 sole selected dynamical theorem OPEN. Both Clay flags false.
