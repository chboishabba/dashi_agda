# P.408 CSK10 round plan

This roadmap governs the 16 December 2026 CSK10 algebra-to-physics weld. It
is intentionally narrower than the full P.408 roadmap: it records what this
round can close and the exact evidence still required for physical promotion.
The detailed proof map is [here](../physics/YMClayP408CSK10BidiProofMap20261216.md).
The full five-role dependency view is [here](../diagrams/YMClayFiveRoleBidi.svg)
with its [PlantUML source](../diagrams/YMClayFiveRoleBidi.puml).

## Control card

- O: the P.408 Wilson transfer owners, the CSK8–10 seam surfaces, the existing
  normalized Wilson/marked-cluster Agda owners, and the GB1 backward receiver.
- R: establish a same-object signed estimate for the complete CSK8 response
  relative to the literal `M+ε`, or preserve the obligation with its exact
  prerequisites and no false promotion.
- C: `P408CSK10SignedCenter.lean`, the CSK10 insertion regression, the P.408
  proof map, and the existing Wilson marked-source modules.
- S: insertion and centering algebra are paid at finite level; the physical
  relative estimate, moving-mark joint control, and common witness floor are
  not paid.
- L: `openState → partialPaid → conditional → closed`; `blocked` is reserved
  for a proved no-go, not for an unfinished estimate.
- P: formalize the exact algebra, audit existing same-object owners, and keep
  the physical bridge as an explicit field until a literal estimate inhabits it.
- G: no Agda/Lean typecheck in this round by request; Python/SymPy checks may
  validate finite algebra only. Clay flags remain false until the physical
  relative field and backward floor are both admitted.
- F: the missing evidence is a cutoff/volume-uniform signed bound on the
  complete moving-mark CSK8 response divided by the same `M+ε`.

The owner audit narrows the next physical target to the GB3-style
same-witness quantity `‖g_J‖₂²` on the literal overlap law. No named GB3/TG141
owner document is present in the current checkout; the available CSK10
scripts are finite diagnostics only. A bound of the
form `δ_G D − rD ≤ ‖g_J‖₂²`, with `D = M+ε` and `r` paying moving-mark and
normalization residuals, composes directly with the typed theorem
`gb3VisibilitySuppliesForwardFloor` in the sibling Lean surface
`../dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean`.

The indexed producer boundary is now explicit in
`P408CSK10Indexed.lean`'s `CSK10IndexedPhysicalReserveFamily`. For every admitted late index it keeps
the same `D`, `E`, effective cost, literal normalization, moving-mark,
normalization, and ordered-limit residuals. Its `featureAt` and `paidRouteAt`
constructors transport one index into the existing feature/GB3 route and the
existing backward consumer without changing the witness. This closes the
representation part of the five-step lift; it does not claim the fields
`reserve` or `gb3Receiver`, which remain the analytical P0 premises.
`indexedReserveFamilyContradicts` is the family-level consumer: once those
premises and a universal same-family slow receiver are supplied, it selects
one admitted index and applies the scalar contradiction without changing its
marks or normalization.

The L5 normal form is implemented separately in
`../dashi_lean4/YangMills/CSK10/P408CSK10L5Budget.lean`. It keeps gross margin,
moving, normalization, collective, and ordered-limit losses distinct, proves
the exact net reserve from the raw signed budget, and then feeds the indexed
bidi consumer. The collective `rawReserve` remains the unproved physical
premise. Its finite arithmetic regression is
`scripts/check_ym_csk10_l5_budget.py`.

## Collective-skew audit

The recoverable CSK10 source at commit `1ded9af15e` was replayed through its
collective-skew checker: matrix jets, endpoint moments, log-curvature controls,
periodic bridge controls, four conditional seam laws, moving normalized
responses, and class-sector comparisons all pass. This closes the diagnostic
surface, not the producer. The source itself states that CSK1–CSK10 control
upper moments and exact signed decomposition; they do not imply a positive
relative reserve. Therefore the remaining P0 work is genuinely coercive:
prove a lower bound for the collective signed response on the same marked
late witness, or prove one of the already typed far-band/direct-response
exclusions. No additional seam identity or normalization repair is pending.
The exact negative control
`scripts/check_ym_csk10_coercivity_gap.py` records why finite nonzero support,
fixed upper moments, and a shrinking far-band share cannot be promoted into
that lower bound.

The geometric hyperfabric route is now explicit: TG141's actual feature
dictionary produces `V = mᵀ C† m`, and the GB3 receiver gives `E ≥ 4V`.
Therefore `δ_G D ≤ V` on the same witness is sufficient. The static additive
`H` route is not sufficient by itself: its true transport cost can scale as
`D²/E` on a slow witness, so it remains a negative control.

The signed opposite-edge Ward frame supplies a nearby, but not yet identical,
route. Its same-measure diagonal response and bounded probe Gram give the
finite variational pattern `response² / probeVariance ≤ effectiveCost` for a
score that is actually in the elementary-plaquette mark span. The new sibling
Lean record `CSK10WardFrameVisibilityData` and exact receipt
[`check_ym_csk10_ward_frame_route.py`](../../scripts/check_ym_csk10_ward_frame_route.py)
keep the conversion to a relative floor explicit. The remaining weld is now
precise: identify the complete moving CSK10 seam score with that span, and pay
the coefficient mass and probe-variance budgets against the same literal
`D=M+ε`. A Ward lower frame for unrelated elementary marks cannot discharge
this field; the retained zero-response negative control demonstrates why.

The route is now available at the indexed bidi boundary as
`CSK10IndexedWardFrameFamily` in
`../dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean`. Its projection uses
the new `.wardFrame` forward route and preserves the index-local `D`, `E`, net
delta, moving-mark residual, and normalization residual before the backward
receiver. The exact route regression is
[`check_ym_csk10_indexed_ward_frame.py`](../../scripts/check_ym_csk10_indexed_ward_frame.py).
This closes the route-dispatch defect; it does not populate the family.

The uniformity quantifier is now explicit in the sibling Lean surface as
`CSK10UniformWardFrameProducer`: one positive `deltaG` must dominate every
index-local net delta before the family can be promoted to the P0 reserve.
Its effective-cost and forward-floor projections preserve each index's
literal `D`. The exact monotonicity regression is
[`check_ym_csk10_uniform_ward_producer.py`](../../scripts/check_ym_csk10_uniform_ward_producer.py).
The negative control retains pointwise-positive but shrinking deltas, so this
wrapper closes a quantifier defect without claiming uniform physical
inhabitation.
The uniform wrapper now projects through `.uniformWard`, so the shared paid
route and its backward threshold consume `deltaG` itself rather than silently
falling back to an index-local delta. A separate uniform residual budget is
required at the same boundary.

The direct P33 branch now has the same family-level weld through
`CSK10UniformP33Producer`. It transports the selected P33 bond-to-marked-D
floor, requires one common `deltaG` below all local deltas, and pays the
moving-mark, normalization, and ordered-limit residuals before entering the
shared `.uniformP33` backward route. The exact regression is
[`check_ym_csk10_indexed_routes.py`](../../scripts/check_ym_csk10_indexed_routes.py).
The common producer remains an open physical premise: pointwise positive
P33 floors, finite rational checks, and the bond-to-D inequality do not imply
a cutoff/volume-uniform positive lower bound.

The P33 adapter is now source-shaped as well: `CSK10UniformP33BondProducer`
accepts one common Hessian floor against the physical bond norm and performs
the explicit bond-to-literal-`D` transport before `.uniformP33`. This removes
the local-delta relabelling defect; it does not prove the common bond floor or
identify the selected owner with CSK10's moving marked witness.

The TG142 fallback now has the corresponding indexed weld in
`CSK10UniformFarBandProducer`. Its common coefficient is bounded below every
local `gain·kappa`, while the route preserves the literal far-band `D` and
the moving/normalization/ordered-limit residual budget before the GB1 receiver.
The same regression covers both uniform route constructors. This closes the
fallback quantifier and dispatch surface, including its ordered-limit `o(1)`
residual, not the physical far-band-share estimate.

The TG141 same-object feature branch now has the corresponding
`CSK10UniformSameObjectFeatureProducer`: it transports one common net
signed-centered coefficient through `.uniformFeature`, while retaining the
literal `D` and the ordered-limit residual. This completes the uniform route
surface for the primary feature, Ward/span, far-band, and direct-P33
alternatives; it does not supply any of their common physical reserves.

The Ward constants are also exposed in their source-faithful scaling. The
sibling Lean record `CSK10WardFrameRelativeData` and
[`check_ym_csk10_ward_frame_scaling.py`](../../scripts/check_ym_csk10_ward_frame_scaling.py)
implement the exact implication
`response ≥ αD`, `probeVariance ≤ βD`, and
`response² ≤ effectiveCost·probeVariance` ⇒
`effectiveCost ≥ (α²/β)D`. The former response-normalized route is a special
case. This removes a hidden rescaling assumption; the complete CSK10 seam
score must still be identified with the same Ward span.

## Latest PR owner audit

The local remote ref `origin/pr/1589` was inspected without pulling or
checking it out. Its tip is `1ded9af15e`, and it contains the later PM/CSK
owners [Physical marked score](https://github.com/chboishabba/dashi_agda/blob/1ded9af15e74b85ea3f10f61cb47b8a6925483a9/Docs/physics/YMClayP408PhysicalMarkedScore20261215.md),
[separated score bands](https://github.com/chboishabba/dashi_agda/blob/1ded9af15e74b85ea3f10f61cb47b8a6925483a9/Docs/physics/YMClayP408SeparatedScoreBands20261216.md),
and [collective skew](https://github.com/chboishabba/dashi_agda/blob/1ded9af15e74b85ea3f10f61cb47b8a6925483a9/Docs/physics/YMClayP408CollectiveSkew20261216.md) on that
branch. Those sources materially strengthen the forward audit: they retain
the complete spatial score, moving marks, pressure contacts, and spectral
crossing terms on the original transfer. Their stated acceptance boundary is
also explicit: they do not prove a uniform physical relative reserve or the
strict signed crossing bound needed for `D=M+ε`. They are therefore recovered
prior art and candidate inputs, not an already-available inhabitant of the
indexed Ward or TG141 family. This audit prevents reopening those derivations
and keeps the remaining P0 target at the actual same-object coercive step.

## Step-five compiler crosswalk

The repository's authoritative five-role endpoint is
`DASHI/Physics/YangMills/YangMillsClayTopDownFiveTheoremClosureExact.agda`;
the direct-source wrapper is
`DASHI/Physics/YangMills/YangMillsDirectSourceOSLiteralClayMaxCutExact.agda`.
CSK10 supplies only the dynamical input boundary for the cutoff-uniform mass
gap role. The exact crosswalk is:

| Endpoint role | CSK10 relation | Current status |
| --- | --- | --- |
| Structural/group base | same compact-simple carrier and physical index discipline | existing compiler input; full instantiation open |
| Weak-coupling/RG construction | ordered cutoff/volume family index | not supplied by CSK10 |
| Cutoff-uniform physical mass gap | indexed L5 reserve plus GB1 contradiction | reserve/continuum transfer open |
| Unified continuum/OS construction | same-family limit and reconstructed Hamiltonian | open input to the compiler |
| Local fields/OPE/stress/Ward | same continuum actor and local correspondence | open input to the compiler |
| Interacting nontriviality | same-limit nontrivial field family | open input to the compiler |

This prevents a common category error: a proved CSK10 finite or indexed
contradiction would discharge the selected mass-gap producer only after its
same-family continuum and source applicability are established. It would not,
by itself, inhabit the other Clay roles.

The executable boundary audit
[`check_ym_csk10_five_role_boundary.py`](../../scripts/check_ym_csk10_five_role_boundary.py)
checks all six typed records, their 33 required fields, same-`Y`/all-group
quantification, and the final evidence/solution compiler. It deliberately
asserts that the physical five-role instantiation remains conditional. This
is the acceptance gate for the “all five” handoff, not a claim that the five
physical theorems have already been proved.

The source-owner companion audit
[`check_ym_csk10_five_role_source_handoff.py`](../../scripts/check_ym_csk10_five_role_source_handoff.py)
now checks the actual T1--T5 constructors used by the direct-source compiler:
finite RG, cutoff-uniform gap, unified continuum/OS, local/OPE/stress/Ward,
and same-system nontriviality. It records the asymmetric bidi state correctly:
the compiler and each vertical constructor are machine-checked, while the
physical leaves remain conditional until the same literal construction `Y` is
inhabited. Thus completing T1--T5 means discharging those named leaves, not
replacing the compiler with a second endpoint theorem.

The TG142-shaped route supplies a direct completion edge only conditionally in
the current checkout. If its physical crossing estimate is paired with a
uniform far-band share `D_far ≥ κD`, then
the exact gain `R^b + R^(-b) − 2` gives the same positive forward floor. The
formal composition is `farBandSuppliesForwardFloor`; the far-band share, like
the feature certificate, remains an actual physical input and is not inferred
from finite support or nonzero spectral coupling.

The pinned isotropic-clock control is now a required scope guard: its 49 exact
assertions give `E/D ~ t^(-4)` on the tested strip, while the earlier
anisotropic mixed-strip diagnostic is not on the fixed physical clock. Neither
finite recovery result can be promoted to the physical certificate.

## Lean elaboration audit

The two source files were moved to the sibling Lean repository at
`../dashi_lean4/YangMills/CSK10/`. Direct Lean 4.28 elaboration succeeds for
both `P408CSK10Bidi.lean` and `P408CSK10SignedCenter.lean` using the existing
cached Mathlib closure. The proof-search pass caught and repaired three
implementation defects: invalid grouped structure-field declarations, record
literals using `=` instead of `:=`, and a signed-centering expansion that had
omitted the seam-independent `4 m̄²F` term before applying the normalization.
This is kernel evidence for the algebraic/relation layer only; it does not
inhabit the physical reserve field.

The indexed family extension was added after the first audit. Its acceptance
criterion is stronger than a finite fixture: a single index must produce a
`CSK10FeatureVisibilityData`, a paid route, and therefore a same-witness
`CSK10SameWitnessData`. The family theorem still stops at the explicit
physical premises, so the status remains `openState` until a uniform producer
inhabits them. The exact rational projection regression is
`scripts/check_ym_csk10_indexed_family.py`.

The direct family-to-middle weld is now explicit as
`CSK10IndexedPaidRouteFamily.toIntermediateAt`. It accepts a same-index GB1
backward requirement only with proof arguments for equal `D`, `E`, `delta`,
and the moving/normalization remainder identity; `intermediateContradicts`
then applies the existing contradiction theorem. This closes the indexed
representation gap in step 2 without fabricating those physical equalities.
The family theorem `intermediateFamilyContradicts` lifts the same weld over
the ordered index before choosing a nonempty late witness. The
`CSK10BidiIntermediateFamily` record stores those middle objects as a first-
class family, so the representation cannot collapse back to a scalar helper.

The backward edge is now typed symmetrically by
`CSK10IndexedGB1Receiver`: it retains the GB1 ratio and rate `o(1)` residual,
constructs each route-local backward requirement, and feeds
`CSK10BidiIntermediateFamily.toIntermediateFamily`. The receiver still
requires the physical slow-witness inequalities; it does not assert them.

The receiver now exposes `thresholdAt` and
`thresholdFamilyContradicts`, so step 3 is an explicit route-local
`CSK10ThresholdData` construction rather than an implicit rate comparison.
The GB1 ratio, moving/normalization residuals, and strict positive-delta
margin remain visible in the threshold fields.

## Refreshed remote-owner audit

The remote P.408 history was refreshed at
`origin/agent/ym-p408-physical-cell-determinant-20261209` after the CSK10
commit. The newer owners `OddSlabResponse`, `SeparatedScoreBands`,
`SharpPolarIncrement`, `RadialMarkedStress`, and `CollectiveSkew` were read
through their conclusions. They pay additional finite or local signed
identities, but each explicitly retains the same physical B2/L5 obligation:
the complete moving-mark response must have a strict relative reserve on the
literal slow witness. In particular, the odd-slab conditional transform has
zero-frequency exterior covariance, the sharp-polar block has coincident
near-window modes, and the radial contact terms cancel against the Ward
response rather than creating an independent floor. These are owner-audit
facts, not new negative theorems.

This prevents a stale-owner error in the bidi graph. The forward node is not
closed by adding all five analyses; it is closed only by an inhabited
`CSK10PhysicalRequirement` with the same `D=M+ε`, paid moving-mark residual,
and effective-cost or far-band lower bound. The backward GB1 receiver remains
the same-witness consumer. Clay's official scope reference is
[Jaffe--Witten, Yang--Mills existence and mass gap]
(https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf).

## Recovered GB3 same-witness owner

The recovered owner is now linked as
[`YMClayP408GB3SameWitness20261215.md`](../physics/YMClayP408GB3SameWitness20261215.md).
Its exact dual construction uses the original overlap law and proves
`E ≥ ‖g_J‖²` for the same physical response. The executable regression is
[`check_ym_gb3_same_witness.py`](../../scripts/check_ym_gb3_same_witness.py).
TG141 remains recoverable at commit `5a58e8d0ef` and TG142 at commit
`41eb2c580d`; their common conclusion is unchanged: the uniform lower bound
`‖g_J‖² ≥ δ_G D − rD` on the literal moving witness is still open. This is
substantive forward-edge progress, but it is not a positive reserve by itself.

## External proof-source audit

The external-source check does not supply a missing producer for the forward
node. Clay's current problem page still states that no proof of the required
four-dimensional existence and mass-gap property is known
([Clay problem status](https://www.claymath.org/millennium/yang-mills-the-maths-gap/)).
The available lattice-reduction literature is conditional: the one-scale
and strong-coupling arguments explicitly leave the physical-unit,
continuum/weak-coupling transport as an additional hypothesis or open step
([conditional lattice mass-gap reduction](https://airr.science/papers/ARR-2026-46C3FRWKDN91YBNR/versions/v1/ARR-2026-46C3FRWKDN91YBNR-v1.pdf),
[one-scale reduction](https://www.preprints.org/manuscript/202611.1282/v1)).

Accordingly, those sources can calibrate the proposed block/far-band route but
cannot inhabit `CSK10PhysicalRequirement`: none supplies the literal
same-witness inequality `δ_G D ≤ mᵀ C† m` with moving marks, `M+ε`
normalization, and the backward GB1 witness. A recent constructive claim for a
specific gauge group is likewise not an accepted all-group Clay certificate;
it is recorded only as a claim and is not imported as a proof source
([Jacobsen, arXiv:2506.00284](https://doi.org/10.48550/arXiv.2506.00284)).
This is a fail-closed source decision, not a no-go theorem: the P0 physical
reserve remains `openState` until a same-object producer is found or proved.

## Lanes and acceptance

1. **Owner audit:** reuse existing same-measure Wilson and marked-cluster
   modules; success means no conditional shell theorem is mislabeled as the
   CSK10 physical weld.
2. **Algebra surface:** prove the centered signed-Gram identity and preserve
   the insertion equality as a separate bridge; success means no absolute-value
   or normalization substitution is introduced.
3. **Finite diagnostics:** run the signed-centering and insertion regressions,
   including a negative control; success means exact identities pass while the
   relative estimate remains visibly open.
4. **Human-facing proof map:** maintain the linked PlantUML and accessible SVG/
   HTML surface; success means the forward construction and backward receiver
   are readable without specialist context.
5. **GB3 composition:** preserve the actual overlap-law normalization and
   reduce the remaining physical obligation to a lower bound for `‖g_J‖₂²`;
   success means the receiver is reused without inventing a second witness.
6. **Feature hyperfabric:** use the actual response/transport Grams and
   Moore–Penrose effective cost; success means a same-witness `δ_G D ≤ V`
   certificate, not merely a signed probe response.
7. **TG142 far-band edge:** if the feature certificate is not the shortest
   physical payment, prove the uniform `D_far/D` share on the same witness and
   feed it through the exact crossing gain; do not count this as a second
   dynamical theorem.
8. **Indexed lift:** quantify the producer over the ordered cutoff/volume/late
   witness family and use `featureAt`/`paidRouteAt` to feed the exact same
   backward receiver. Success means the contradiction is uniform over the
   family; it does not permit selecting a new witness after the forward bound.

## Promotion decision

Promote only the algebraic weld as `partialPaid`. Keep the physical bridge at
`openState`. Do not promote a positive floor, a Clay solution, or a continuum
claim from the finite checks. The next admissible implementation round must
produce a literal same-object bound, not another abstract inverse or a weaker
absolute diagnostic.

## Producer-boundary audit

The current checkout was re-audited against the endpoint constructors. The
direct-source compiler still receives `sameHGapForEveryLiteralGroup` as an
input, and the pinned construction still stores `gap` as a field of
`PinnedYangMillsConstruction`; neither is an inhabited producer of the gap.
The corresponding audit is `scripts/check_ym_csk10_clay_producer_boundary.py`.

This fixes the bidirectional completion route in one sentence:

`same-witness CSK10 reserve` → `CSK10BidiIntermediate` → `GB1 receiver`
→ `CutoffUniformPhysicalMassGap` → `five-role Clay compiler`.

The first arrow is the only unpaid CSK10 arrow. It must preserve the literal
`D = M + ε`, moving-mark and normalization residuals, the same late witness,
and a common positive reserve for every compact-simple group and ordered
cutoff/volume family. Once that object is supplied, the existing Lean
consumer and Agda endpoint adapters are the correct downstream route; adding
another endpoint adapter would not reduce the mathematical gap.

## Same-object semantic audit

The existing Wilson owners were checked against the CSK10 symbols. The finite
two-source owner
[`YMClayOriginalWilsonFiniteTwoSourceJetExact.agda`](../../DASHI/Physics/YangMills/YMClayOriginalWilsonFiniteTwoSourceJetExact.agda)
proves that the normalized one- and mixed two-source jets are computed on the
same original finite Wilson measure. The marked-cluster owner supplies the
corresponding formal connected-jet compiler. The selected P33 owners prove a
Wilson second-variation floor on a selected physical tangent carrier.

Those are compatible source surfaces, but no existing declaration identifies
all three of the following objects:

1. the CSK10 insertion score from the explicit `K^r O K^(L-r)` seam sum;
2. the complete signed CSK8 response `E` used by the GB1 receiver; and
3. the selected P33 Wilson Hessian, with the literal moving marked
   normalization `D = M + ε`.

Consequently the field `p33HessianToResponse` in the sibling Lean bridge is a
genuine physical identification obligation, not a definitional conversion.
The same-measure theorem pays only the measure identity. It does not pay the
response identity, the moving-mark derivative transport, or the uniform
relative lower bound. This is the precise forward-side weld required before
the existing `CSK10BidiIntermediate` can be inhabited; no new endpoint
compiler is needed.

The sibling Lean surface now also exposes this weld as
`CSK10SameObjectFeatureVisibilityData` in
`../dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean`: the literal Gram
quadratic, the effective cost, the conditional dual norm, `D`, and `E` are
fields of one record, with explicit equalities/inequalities between them.
The forward-floor theorem now derives the complete chain
`δD−rD ≤ mᵀ C† m ≤ ‖g_J‖² ≤ E`; it cannot accept a direct visibility premise
that bypasses the Gram object. This is a fail-closed model of the required
same-witness weld. The route projection uses the net delta `δ−r`, while the
paid-route projection carries `r_move+r_norm` separately into the backward
receiver; it therefore does not silently demand the stronger gross floor
`δD≤E`. This remains a model, not an inhabitation of the physical premises.
The regression
`scripts/check_ym_csk10_gb3_visibility.py` checks that the typed boundary
continues to expose these same-object fields.
The named consumer `sameObjectFeatureVisibilityContradictsBackward` then
applies the existing GB1 receiver to that exact projected route; the only
uninhabited input left on this branch is the indexed physical producer data
itself.

## Indexed route normalization

The Lean family surface now has a route-polymorphic middle object,
`CSK10IndexedPaidRouteFamily`, alongside the feature-reserve family. Each
index may use either the TG141 effective-cost route or the TG142 far-band
route, but both are converted to the same paid route contract before the GB1
receiver is applied. The route family preserves `D`, `E`, `delta`, and the
moving-mark/normalization residuals at that index; it cannot switch witnesses
or normalizations between the two edges. The exact arithmetic regression is
`scripts/check_ym_csk10_indexed_routes.py`.

This closes a representation defect in the bidi architecture, not the
physical theorem: the feature reserve, far-band share, and direct P33 Hessian
are separate candidate producers, and at least one must still be proved
uniformly. The indexed P33 boundary is
`CSK10IndexedP33Family` in `../dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean`;
its `p33At` and `toPaidRouteFamily` projections preserve the selected
background, response, normalization, and residuals at every index.

## Existing G2 construction: direction audit

The strongest nearby prior construction is
`DASHI/Physics/YangMills/BalabanLiteralWilsonDegreeOneG2CompilerExact.agda`.
It is useful source-aligned geometry: the selected-region route collapses the
Green system to charge-relative raw bounds and a literal Wilson-gradient
bound. However, its certified fields are upper bounds and its endpoint closes
an upper residual against charge. The CSK10 forward edge requires the opposite
kind of information, namely a positive lower reserve
`delta_G * D <= mᵀ C† m` with the same `D = M + ε`.

The companion
`BalabanKKTGramPseudoinversePositiveExact.agda` proves only
`0 <= mᵀ C† m`; positivity does not imply a relative coercive floor. The
exact guard `scripts/check_ym_csk10_g2_direction.py` records this direction
mismatch. Therefore the G2 route can become a producer only after a new
same-object identification and lower-bound estimate are supplied; relabeling
its upper control as the CSK10 reserve would be unsound.

The mismatch is stronger for the selected P33 tangent: its first-zero
conditions place the tangent in the constraint kernel, whereas the KKT Gram
energy is evaluated on a constraint image. The exact one-dimensional control
[`check_ym_csk10_p33_gram_direction.py`](../../scripts/check_ym_csk10_p33_gram_direction.py)
has `L=0`, nonzero tangent `h`, `m=Lh=0`, positive P33-style Hessian floor,
and zero `mᵀC†m`. This is not a Wilson counterexample; it proves only that
the existing P33 and KKT declarations do not identify the CSK10 response.
The producer must therefore define `m` as the actual signed physical response
and establish its visibility on the same marked normalization.

The existing [P.33 true-score comparison](../physics/YMClayTerminalTrueScoreQuotient20261207.md)
gives the useful candidate transport
`mᵀA†m ≥ ‖b_f‖²/24` on the informative conditional score block. The exact
composition check
[`check_ym_csk10_true_score_route.py`](../../scripts/check_ym_csk10_true_score_route.py)
verifies that this reaches the CSK10 net floor whenever the actual seam mark
supplies `‖b_f‖²/24 ≥ (δ−r)D`, while its zero-covector case remains a negative
control. Thus the remaining analytic target is now a concrete score-covector
visibility estimate on the literal moving witness; no inverse theorem or P33
Hessian relabelling is being substituted.

## CSK10 conditional-span weld

The latest source audit fixes the direction of the remaining P0 task. The PR
definition `O = Σ c_p O_p` concerns the unconditioned spatial multiplier. The
actual CSK10 seam score is the entrywise quotient of the complete Wilson
insertion kernel by `K^L`, so interior insertions, half-endpoints, and moving
marks can create components not represented by endpoint action scores.

The typed middle object is now
`CSK10PhysicalInsertionSpanBridge` in
`../dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean`. It accepts the two
requirements needed by the bidi route: (i) the complete conditional score is
in the elementary-plaquette Ward span, and (ii) the insertion identity is for
the same marked normalization. Its quantitative fields then feed the general
`(alpha^2/beta)D` Ward floor and the existing GB3 receiver without changing
`D = M + epsilon`.

The bridge was tightened to preserve the actual receiver chain: the Gram
quadratic `mᵀC†m` must first be bounded by the same-object conditional dual
norm `‖g_J‖²`, which is then bounded by physical `E`. Any effective-cost floor
that reaches `E` directly is now rejected by the formal surface.

The signed-centering Lean surface was audited for the same bypass and repaired:
its physical bridge now derives the signed forward bound through the Gram cost
and conditional dual norm. The exact requirement regression checks the new
chain while retaining the open-reserve negative control.

The P33 direct-Hessian route received the same ordered-limit repair: scalar
and indexed P33 bridges now retain an explicit nonnegative asymptotic residual
inside the common paid budget. This prevents the direct alternative from
silently dropping the `o(1)` term while the CSK10 span route retains it.

The P33 same-object contract was tightened again after rereading the Agda
owner: the certified Hessian is relative to the P33 physical bond norm, not
definitionally to CSK10 `D=M+ε`. The scalar and indexed Lean bridges now
require an explicit `D ≤ p33BondNormSq` transport before constructing the
CSK10 forward floor.
The exact P33 regression includes a negative control for the opposite ordering,
so this transport cannot be waived by a positive Hessian calculation alone.

The finite receipt
[`check_ym_csk10_seam_span_bridge.py`](../../scripts/check_ym_csk10_seam_span_bridge.py)
is a negative control against endpoint-additive substitution. It passes the
exact insertion formula and exhibits a nonzero rectangle defect in a positive
three-state example. Therefore the next physical proof must establish the
full conditional elementary-plaquette span, not merely rewrite `O` as a
plaquette sum. The bridge remains uninhabited until that estimate and the
relative residual budget are proved.

The sibling Lean audit
[`check_ym_csk10_typed_span_boundary.py`](../../scripts/check_ym_csk10_typed_span_boundary.py)
found an additional implementation defect: the current span bridge stores
`scoreInElementaryPlaquetteSpan : Prop` and
`conditionalInsertionIdentity : Prop` without a state space, mark basis,
coefficient map, or equality tying them to the actual insertion score. The
quantitative consumer does not use either field. This is a fail-closed
representation finding, not a physical no-go result. The replacement must
carry typed score functions, an elementary-plaquette basis and coefficients,
and a same-object equality to the original Wilson inserted bridge before the
Ward route can be promoted.

The replacement surface is now modelled in the sibling Lean file
`../dashi_lean4/YangMills/CSK10/P408CSK10TypedSpan.lean`. Its
`CSK10TypedConditionalInsertionSpan` requires actual state and mark spaces,
elementary-plaquette basis functions, coefficients, and pointwise span and
insertion equalities. `CSK10TypedResponseIdentification` additionally ties
the conditional score to one response functional and derives the inserted-score
response by congruence from the pointwise insertion equality. This removes a
duplicate response premise. It is a stricter, source-shaped input to the
existing route. `CSK10TypedPhysicalSpanBridge` now carries that identification
together with the Ward/Gram quantities, literal `D`, physical `E`, `delta`,
`M`, `epsilon`, and both residuals. It requires the explicit same-object
identities `D = normalization` and `normalization = M + epsilon`, plus
`epsilon ≥ 0`. It now also names the literal Gram quadratic `mᵀC†m` through
`gramQuadratic` and requires its equality with `effectiveCost`; the typed
`gramQuadraticFloor` theorem exposes the exact P0 endpoint. The paired
`paidGramQuadraticFloor` theorem keeps the moving/normalization remainder on
that same endpoint, including the explicit ordered-limit `o(1)` residual,
before it is compared with the backward receiver. Its
`forwardFloor` and `paidForwardFloor` feed the same relative consumer. It is
intentionally not wired as a completed physical
producer until an owner supplies these fields on the moving Wilson witness.

The typed producer now has a named direct handoff to
`CSK10BidiIntermediateFamily`: `toBidiIntermediateFamily` consumes the
indexed GB1 receiver and reuses its definitionally same `D`, `E`, `delta`, and
paid residual fields, while `bidiContradicts` closes the middle-to-backward
composition. This is the requested forward → intermediate → backward weld;
it remains conditional because the typed physical producer itself is not yet
inhabited.

Because the generic legacy route does not carry `M` and `epsilon`, the typed
handoff now also constructs `CSK10TypedBidiIntermediateFamily`. Its core is
the existing same-witness middle, while its attached fields retain
`D = M + epsilon` and `epsilon ≥ 0`; its contradiction theorem delegates only
the arithmetic conclusion to the core. This prevents the literal
normalization identity from being lost at the adapter boundary.

The same file now contains `CSK10UniformTypedPhysicalSpanProducer`. It lifts
the typed object over the cutoff/volume/late-witness index, requires one common
positive `deltaG`, and derives both the pointwise forward floor and the
same-`D` paid floor. Its exact regression retains a shrinking-local-delta
negative control, so pointwise positivity cannot be promoted to uniformity.
The typed producer also exposes `toLegacyProducer`, which transports the
typed family into `CSK10UniformPhysicalInsertionSpanProducer` and therefore
into the existing indexed paid-route/GB1 consumer. The adapter preserves the
literal `D`, response, residuals, and common `deltaG`; it does not create the
typed physical witness.
With an indexed `CSK10IndexedGB1Receiver`, the typed producer now reaches the
existing `CSK10BidiIntermediate` contradiction through an explicit
`contradicts` theorem. This closes the forward → middle → backward composition
for the typed object; only inhabitation of its physical fields remains.

The ordered-family surface now consumes this bridge directly. In
`../dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean`,
`CSK10IndexedPhysicalInsertionSpanFamily` stores the complete same-object
insertion bridge at every cutoff/volume/witness index, while
`CSK10UniformPhysicalInsertionSpanProducer` carries one common `deltaG`, a
uniform comparison with each local `alpha^2/beta`, and a common residual
budget. Its `.uniformPhysicalSpan` route preserves the literal `D` and feeds
the existing paid-route/GB1 receiver. The producer now also carries and pays
an indexed nonnegative asymptotic residual in that same common budget. The
exact producer receipt audits this direct path. The analytic span and reserve
premises remain open.

## Closest existing lower-bound route

The strongest currently available lower-bound geometry is the selected P33
route: `BalabanP33Path4SignedRemainderCoercivityExact.agda`,
`BalabanSelectedPhysicalTangentHessianExact.agda`, and
`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda`.
Together they prove a genuine positive Wilson Hessian floor on a selected
physical tangent carrier. This is materially closer to the CSK10 forward edge
than the G2 upper-bound compiler.

The P33 family owner is now narrowed further. `BalabanP33UniformSelectedMinimizerJointProducerExact.agda`
constructs the selected joint extraction from a same-background
`JointExtractionCore` and a uniform selected-region enclosure; the vertical
conversion to the literal plaquette family is machine-checked. The certified
owner route in `BalabanSelectedBackgroundCertifiedOwnerPlaquetteExact.agda`
then converts rational owner enclosures to the literal family. The remaining
source leaf is the uniform enclosure itself, not arbitrary witness invention.

It is not yet the CSK10 producer. The exact missing bridge is the conjunction
of four same-object identifications: P33 bond norm with literal `D = M + ε`,
P33 Wilson second variation with CSK10 `E`, the selected tangent/plaquette
family with the moving marked late witness. The P33 Hessian floor is now a
direct forward-floor route; it must not be identified with the TG141
effective cost or GB3 response without a separate theorem. The audit
`scripts/check_ym_csk10_p33_lower_bridge.py` guards this distinction.

The next P0 implementation should attack these identifications on the actual
source carrier. If all four are established, the existing indexed paid-route
family and GB1 receiver close the bidi edge without another abstract inverse
theorem.

The formal contract for this weld is now
`../dashi_lean4/YangMills/CSK10/P408CSK10P33Bridge.lean`. Its
`CSK10P33SameObjectBridge` requires the P33 floor, an explicit Hessian-to-`E`
response domination, literal normalization, and both residual budgets;
`p33Data`, `paidRoute`, and
`p33BridgeProducesSameWitness` then reuse the existing CSK10 middle and
backward consumers. The contract is a precise acceptance surface, not an
assertion that those physical same-object fields are already inhabited. Its
exact arithmetic/source regression is
`scripts/check_ym_csk10_p33_bridge.py`.
