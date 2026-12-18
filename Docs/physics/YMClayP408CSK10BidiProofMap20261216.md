# P.408 CSK10 bidirectional proof map

16 December 2026. This is a DASHI control surface for the CSK10 weld. The
Wilson and Lüscher transfer context is source calibration ([Wilson,
DOI 10.1103/PhysRevD.10.2445](https://doi.org/10.1103/PhysRevD.10.2445);
[Lüscher, DOI 10.1007/BF01614090](https://doi.org/10.1007/BF01614090)). The
centered-Gram identity and the proof map below are DASHI extensions, not claims
that those sources prove the P.408 physical estimate.

The governing round plan is [the CSK10 roadmap](../roadmaps/YMClayP408CSK10RoundPlan20261216.md).
The refreshed visual route is [the five-role bidi diagram](../diagrams/YMClayFiveRoleBidi.svg):
it shows the valid true-score transport and the rejected P33-to-Gram shortcut
as separate branches before the shared intermediate node.

## Plain-language result

The seam score has two parts: a mean score shared by the whole marked bridge,
and a centered fluctuation `q` that depends on the two seam states. The exact
algebra removes the seam-independent square from the signed response. It does
not, by itself, make the remaining signed response small compared with the
literal marked normalization `M+ε`.

## Forward edge

| object | current owner | state |
|---|---|---|
| physical half-transfer insertion | CSK10 / `check_ym_seam_insertions.py` | finite exact |
| seam score and variance split | CSK9 | finite-cutoff exact |
| signed centered Gram expansion | `P408CSK10SignedCenter.lean` | source-written algebra |
| shared separator and floor/receiver contradiction | `P408CSK10Bidi.lean` | exact geometry + implication |
| original Wilson same-measure two-source jet | `YMClayOriginalWilsonFiniteTwoSourceJetExact.agda` | existing conditional source surface |
| marked cluster-to-shell compiler | `BalabanWilsonMarkedClusterJetExact.agda` | existing conditional source surface |

The forward requirement is stronger: bound the complete signed CSK8 response,
including `k`, `l`, moving marks, and outside levels, after division by the
same literal `M+ε`.

The bidi middle node is therefore a three-part requirement, not a renamed
scalar inequality:

1. `D` is definitionally the literal marked normalization `M+ε`;
2. the moving-mark residual and normalization residual are separately retained
   and their sum is paid on that same `D`; and
3. the complementary-arc effective cost satisfies
   `mᵀ C† m ≥ δ_G D`, or the equivalent same-object far-band share
   `D_far ≥ κD`.

The new `CSK10PhysicalRequirement` record in the sibling Lean surface
`../dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean` makes these obligations
explicit. Its exact implication is only `δ_G D-rD ≤ mᵀC†m`; it does not fill
the certificate. In particular, a finite insertion/centering identity can
hold while the effective cost is zero, and a positive certificate on a
re-normalized surrogate is irrelevant. The exact checker
`scripts/check_ym_csk10_requirement_bidi.py` retains both negative controls.

The admissible forward routes now converge through
`CSK10ForwardRoute.floorData`: TG141 contributes the feature floor
`4δ_GD≤E`, TG142 contributes `a_RκD≤E`, and the selected P33 Hessian can
contribute a direct `δD≤E` floor. P33 is intentionally not relabelled as the
TG141 effective cost: that would add an unproved response inequality. All
three produce the same
`CSK10ForwardFloor` consumer, and `withBackward` attaches the GB1 rate and
remainder without changing `D`. Thus the route disjunction is resolved before
the backward edge, rather than silently selecting a new normalization for one
route.

The theorem `forwardRouteWithBackwardContradiction` is the direct bidi
consumer: for either route, once the same-witness GB1 rate and remainder
budgets are supplied, it constructs `CSK10SameWitnessData` and closes by
contradiction. Its premises are intentionally not populated by finite checks;
the missing physical reserve remains the sole forward input.

`CSK10PaidForwardRoute` is the stricter route boundary. It retains moving-mark
and normalization residuals as separate fields until `sameWitness` combines
them into the admitted envelope. `paidForwardRouteContradictsBackward` then
consumes that exact object. This prevents a route proof from silently dropping
one residual before the backward comparison.

The indexed P33 projection is `CSK10IndexedP33Family` in
`../dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean`. Its `p33At` and
`toPaidRouteFamily` definitions preserve the same selected response and
normalization at each cutoff/volume/witness index. The P33 family itself is
still a physical construction obligation, not a theorem inferred from the
projection.

The family surface now exposes the actual middle-node weld through
`CSK10IndexedPaidRouteFamily.toIntermediateAt` and
`intermediateContradicts`. Its family lift
`intermediateFamilyContradicts` requires such a middle object at every
ordered-limit index before selecting one admitted witness. At one index it
requires explicit equality of
`D`, `E`, and `delta`, plus the exact residual identity, before applying the
backward receiver. Thus the indexed route family is now connected to
`CSK10BidiIntermediate`, rather than only to a parallel contradiction helper;
the equality proofs remain analytical inputs.

The stored family object is `CSK10BidiIntermediateFamily`. Its sole consumer
selects an index only after the family has supplied all middle objects, making
the ordered-limit lift explicit rather than hiding it in a theorem-local
choice.

The backward side now has a matching `CSK10IndexedGB1Receiver`. It retains the
GB1 ratio, the rate `o(1)` residual, and the per-index slow-receiver/rate
budgets, then constructs `CSK10BackwardRequirement` directly from each paid
route. Its `toIntermediateFamily` therefore feeds the named middle object
without allowing a second normalization or an unrelated witness.

Each receiver index also constructs `CSK10ThresholdData` through
`thresholdAt`: the ratio is the GB1 rate plus both paid residuals, and the
strict threshold is derived from the route's positive delta and budgets.
`thresholdFamilyContradicts` performs the ordered-family selection through
that named threshold consumer.

The [bidi diagram](../diagrams/YMClayFiveRoleBidi.svg) now shows this indexed
receiver as a separate family edge into the middle node; the scalar GB1 edge
and the ordered-family edge are intentionally distinct.

The common-quantifier weld is now explicit as
`CSK10UniformP33Producer`. It requires one positive `deltaG` below every
index-local P33 floor and pays moving-mark, normalization, and asymptotic
residuals against that same `deltaG/8` budget. Its `uniformRouteAt` uses the
dedicated `.uniformP33` route, so the backward consumer sees the common
delta rather than an index-local fallback. This closes the P33 family
quantifier and route-dispatch defect only; it does not prove that such a
common physical `deltaG` exists.

The fallback spectral branch has the same indexed shape through
`CSK10UniformFarBandProducer`. It requires one common `deltaG` below every
local product `gain·kappa`, transports `deltaG D ≤ E` through the dedicated
`.uniformFarBand` constructor, and pays the moving-mark and normalization
residuals together with the ordered-limit asymptotic residual against the same
budget. The exact route composition is now shared
with the P33 branch; the physical far-band share and its uniform positive
coefficient remain an open producer premise.

The primary TG141 feature branch now has the matching
`CSK10UniformSameObjectFeatureProducer`. Its common coefficient is below every
local signed-centered `(delta - remainder)` floor, and its route carries the
ordered-limit residual into the same paid normalization. The dedicated
`.uniformFeature` constructor prevents the family from silently reverting to
an index-local feature coefficient; the physical common reserve is still open.

The direct P33 surface also now accepts the source-shaped
`CSK10UniformP33BondProducer`: one common Hessian floor is stated against the
physical bond norm and is transported to literal `D` only through the explicit
bond-to-`D` inequality. This removes the unnecessary assumption that the
source must first expose an index-local CSK10 delta. The bond transport and
the four same-object identifications remain physical premises.

## Source-weld audit

The exact audit [`check_ym_csk10_source_weld.py`](../../scripts/check_ym_csk10_source_weld.py)
records the source-shaped transport in the smallest useful form. It checks
`alpha B ≤ H ≤ E` and derives `alpha D ≤ E` only from the explicit `D ≤ B`
orientation. It also checks the literal identity `D=M+epsilon`, the
cross-charge spillover budget, and the complete moving-mark residual budget.

The companion [source-weld diagram](../diagrams/YMClayCSK10SourceWeld.svg)
shows the four gates before the common bidi node. Its negative control fixes
the source-side `B,H,C` while changing `D`; this is why `chargeAt`,
`physicalSU2BondNormSq`, and the marked normalization cannot be unified by
definitional reduction. The remaining work is therefore a same-witness
physical identification, not another algebraic consumer theorem.

Its concrete Agda source owner is now identified: the uniform selected-
minimizer joint producer supplies a same-background extraction core and a
uniform selected-region enclosure, and the certified owner module converts
that enclosure into the literal plaquette family. Those vertical conversions
are machine-checked; the enclosure hypothesis and its identification with
CSK10 `D`, `E`, and the moving late mark remain conditional.

The new bidi surface makes the remaining input precise. It must inhabit
`CSK10SameWitnessData.forwardFloor` while preserving `sameNormalization`.
Once the rate, remainder, and floor budgets meet their stated inequalities,
`sameWitnessFloorContradictsSlowReceiver` closes the backward contradiction.
No second witness, re-normalization, or replacement mark is allowed.

The support side is also explicit: `CSK10BidiWeld` carries both support sets,
their capacity inequality, and the shared safe-separator witness. The finite
geometry check exercises every admissible disjoint support pair through the
tested range; this is geometric transport, not a claim of physical decay.

The owner audit narrows the unpaid forward field to a GB3-style
same-witness route. The TG141 derivation is recoverable at repository commit
`5a58e8d0ef`, but its own acceptance boundary says that it supplies a finite
signed test acquisition, not a positive physical margin. Thus it is enough to
prove, on that same witness and with the same
`M+ε = D`,

`δ_G D − r D ≤ ‖g_J‖₂²`,

where `r` includes the moving-mark and normalization residuals. The typed
composition is `gb3VisibilitySuppliesForwardFloor` in the sibling Lean surface
`../dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean`. This narrows the P0
target without claiming that the visibility lower bound itself is paid; that
field remains `openState`.

The family lift is also present in the sibling module
`../dashi_lean4/YangMills/CSK10/P408CSK10Indexed.lean` as
`CSK10IndexedPhysicalReserveFamily`. Its `featureAt` and `paidRouteAt`
functions are the forward-to-middle transport for one fixed index, while
`indexedReserveContradictsBackward` consumes the existing GB1 receiver at
that same index. This is the required bidi shape for ordered limits: the
family quantifier is outside the route, and no index-dependent
re-normalization is introduced. The family record is a contract for the
uniform physical producer, not a proof of its `reserve` field.

The exact L5 compiler in
`../dashi_lean4/YangMills/CSK10/P408CSK10L5Budget.lean` now separates the
gross margin from moving-mark, normalization, collective, and ordered-limit
losses. Its `netReserve` theorem is the algebraic weld from the raw signed
budget to the indexed `reserve` field. The raw collective inequality remains
the physical P0 input; the compiler does not assert it.

The shared middle object is now explicit in the sibling Lean surface
`../dashi_lean4/YangMills/CSK10/P408CSK10Bidi.lean`.  A
`CSK10BidiIntermediate` contains both the forward floor and the backward GB1
requirement, with equality fields for `D`, `E`, and `delta`, plus the exact
moving-mark/normalization remainder identity.  The projections
`bidiIntermediateAcceptsForward` and `bidiIntermediateAcceptsBackward` expose
the two edges, and `bidiIntermediateContradicts` consumes them together.
`CSK10PaidForwardRoute.toIntermediate` is the only route-to-middle weld, so a
route cannot change the marked normalization between the forward and backward
edges.

The sharper geometric hyperfabric is TG141's finite feature dictionary. With
`m` the actual complementary-arc response, `C` the actual sum-transport Gram,
and `V = mᵀ C† m`, the existing receiver gives `E ≥ 4V`. Hence a same-witness
certificate `δ_G D ≤ V` gives `E ≥ 4δ_G D`; this composition is
`featureVisibilitySuppliesForwardFloor`. The additive `H` probe has a signed
response, but its transport cost can scale like `D²/E` on a slow witness, so
sign alone is retained as a negative control rather than mistaken for the
required relative floor.

Once that certificate is strict, the final bidi step is elementary but exact:
`CSK10ThresholdData` rejects a common positive `D` whenever the backward ratio
is strictly below the forward floor. For GB1 the ratio is
`(1-v)²/v + o(1)`, so the physical certificate must first pay the `o(1)` term
on the same late witness; only then may the threshold contradiction be used.

There is also a TG142-shaped completion edge that bypasses feature acquisition
if it is easier to prove physically. Its recoverable source is commit
`41eb2c580d`; that source explicitly leaves normalized far-band weight open.
If `D_far ≥ κD` is the
uniform share of the actual far spectral band and
`a_R = R^b + R^(-b) − 2` is the exact crossing gain, TG142 gives
`a_R D_far ≤ E`, hence `κ a_R D ≤ E`. The typed composition is
`farBandSuppliesForwardFloor`. This is the same bidi forward edge, not a new
conditional inverse theorem; the unpaid field becomes the uniform far-band
share itself.

The pinned TG142 mixed two-square diagnostic was replayed from the PR source.
Its complete mixed dictionary recovers the finite sharp quantity exactly
(`cross/E = 1`), but the physical effective-cost lower edge in the tested
anisotropic case is only `4V/D ≥ 0.050963`. The slow-family coefficient test
also passes while giving no cutoff-uniform four-dimensional lower bound. This
is evidence that finite feature enrichment is not the missing payment: the
remaining theorem must control physical acquisition or far-band share on the
actual ordered continuum family.

The isotropic-clock control closes a scope loophole. Replaying the pinned
isotropic strip gives 49 exact assertions and, for the tested mark and pads,
`E/D ~ t^(-4)`. The anisotropic mixed-strip success therefore cannot be
transferred to the admissible fixed physical clock. Isotropy, finite spectral
crossing, and exact finite recovery are not substitutes for a uniform
same-family physical certificate.

The signed-response prerequisites were also replayed from the pinned source:
PM55 cut-Ward transport passes 1,618 checks and PM61 joint-cut transport passes
453 checks. These pay moving-mark algebra, correlated prefix acquisition, and
the signed spectral decomposition. Their stated conclusion still leaves the
strict physical relative reserve open, so they are prerequisite coverage rather
than an inhabited `forwardFloor`.

## Ward-frame route audit

The terminal signed-plaquette source supplies an actual same-measure diagonal
Ward response for elementary plaquette deficits and a bounded local probe
Gram. By Cauchy--Schwarz, a score in that same span has the finite route
`response² / probeVariance ≤ mᵀC†m`. The sibling Lean surface records this as
`CSK10WardFrameVisibilityData`; the exact arithmetic receipt is
[`check_ym_csk10_ward_frame_route.py`](../../scripts/check_ym_csk10_ward_frame_route.py).

This does not yet identify the CSK10 seam insertion score with the elementary
plaquette span. The score may have moving-mark, endpoint, and complementary-
arc components outside that span, and the coefficient mass must still be
normalized by the literal `M+ε`. The zero-response counterexample in the
receipt prevents promoting the Ward frame by name alone. Consequently the
status remains `partialPaid`/`openState`: the new route narrows the physical
producer to a concrete span-identification plus relative-budget lemma, while
the five-role Clay flags remain false.

The indexed version is now explicit too: `CSK10IndexedWardFrameFamily` maps
each same-object Ward certificate through `.wardFrame` into the common paid
route. Thus the Ward candidate reaches the same intermediate object and the
same GB1 receiver as TG141, TG142, and P33, without changing `D` at the route
boundary. The indexed exact check confirms this preservation. The physical
family inhabitation and uniform seam-span estimate remain open.

The P0 quantifier is now represented separately from route dispatch:
`CSK10UniformWardFrameProducer` carries one `deltaG` and proves its effective
cost and forward-floor consequences at every index. This prevents an
index-dependent positive delta from being misreported as a common group-level
reserve. The exact uniformity check passes; the producer's physical fields
remain open.

The route projection also now consumes the common `deltaG` directly through
`.uniformWard`; it does not merely prove a common lower bound while dispatching
the backward receiver with index-local deltas. The moving-mark and
normalization budget is required against that same common delta.

The Ward conversion is recorded in its general form as well: the diagonal
response and local probe Gram have separate constants `alpha` and `beta`, so
the effective-cost floor is `(alpha^2/beta)D`. The exact scaling regression
passes. No normalization by the response is silently assumed; the missing
step remains identification of the complete CSK10 seam score with this Ward
span on the moving witness.

## Conditional span bridge and negative control

The PR source defines the physical multiplier as `O = Σ c_p O_p`, but CSK10
uses the conditional score `g(x,y) = (K'_0)^L(x,y) / K^L(x,y)` with both
half-endpoints and every interior insertion. These are different objects
until a conditional span theorem is supplied. The sibling Lean surface now
records this exact boundary in `CSK10PhysicalInsertionSpanBridge`: it requires
both `scoreInElementaryPlaquetteSpan` and `conditionalInsertionIdentity`, then
transports the same `D`, response, probe variance, Gram cost, and residual
budget into the source-faithful alpha/beta Ward route.

The bridge now retains the actual GB3 chain: `effectiveCost` is bounded by
the same-object conditional dual norm `gNormSq`, and only then by the physical
cost `E`. The direct `effectiveCost ≤ E` edge is derived from those two fields,
so the route cannot bypass the physical receiver.

The parallel signed-centering surface was tightened the same way: its
`CSK10PhysicalBridge` now stores `relativeCostBound`, `costToDual`, and
`dualToPhysical`; `relativeSignedBound` is a derived theorem rather than a
direct physical premise.

The direct P33 alternative is likewise ordered-limit safe now. Both its
scalar `CSK10P33SameObjectBridge` and indexed family carry a nonnegative
asymptotic residual, and the paid route combines it with moving-mark and
normalization residuals before reaching GB1.

The P33 bridge also now exposes the actual normalization transport: its
Hessian floor is relative to `p33BondNormSq`, and the CSK10 floor is derived
only after an explicit `D ≤ p33BondNormSq` field. This prevents the selected
P33 tangent norm from being silently relabeled as the literal marked
`M+ε` normalization.
The P33 receipt includes a matching negative control: a valid bond-relative
Hessian floor does not imply the CSK10 floor when `D` exceeds the bond norm.

The exact receipt
[`check_ym_csk10_seam_span_bridge.py`](../../scripts/check_ym_csk10_seam_span_bridge.py)
replays the `L=2` insertion formula on a positive three-state kernel. Its
conditional score has a nonzero rectangle defect, so it is not endpoint
additive even though `O` is diagonal. This is a diagnostic negative control:
it does not refute the full elementary-plaquette span, but it rules out the
shortcut that identifies the conditional score with endpoint action scores by
notation alone.

The indexed Lean layer now consumes the bridge directly through
`CSK10IndexedPhysicalInsertionSpanFamily` and
`CSK10UniformPhysicalInsertionSpanProducer`. The latter carries one common
`deltaG`, proves the per-index effective-cost and physical floors, and routes
through `.uniformPhysicalSpan` into the same paid family used by the GB1
receiver. This closes the representation gap between the conditional-span
bridge and the ordered P0 quantifier; it does not prove the bridge fields.
The producer also carries a nonnegative indexed asymptotic residual and pays
it in the same `deltaG/8` budget, so the ordered route cannot silently drop
the required `o(1)` term.

## Backward edge

The GB1 receiver supplies the slow-witness asymptotic

`E_j / D_j ≤ (1-v)^2/v + o(1)`.

To close the bidi path, a forward floor `E_j ≥ δ_G D_j - o(D_j)` must be
proved for the same admitted witness and the same marked normalization. The
new algebraic surface reaches that receiver only after a physical relative
bound is supplied; it does not manufacture `δ_G`.

## Exact formal boundary

The Lean surface proves the signed centering identity under a linear finite
expectation. Its `CSK10PhysicalBridge` record keeps the physical insertion
equality and the relative bound as separate fields. This prevents the common
category error of treating a finite insertion identity as a uniform physical
estimate.

The existing Agda owners already prove normalized finite Wilson source algebra
and marked-cluster compilation. Their remaining fields are source/physics
inputs, not missing ring manipulations. No existing owner was found that
inhabits the `M+ε`-relative field for the CSK10 seam.

## Acceptance and status

The finite regressions are
`scripts/check_ym_csk10_signed_center.py`,
`scripts/check_ym_csk10_bidi.py`,
`scripts/check_ym_csk10_feature_bidi.py`,
`scripts/check_ym_csk10_threshold.py`, and
`scripts/check_ym_csk10_far_band.py`; they check
random rational centered arrays plus a retained negative control. The CSK10
matrix insertion regression remains `scripts/check_ym_seam_insertions.py` on
PR commit `1ded9af15e74b85ea3f10f61cb47b8a6925483a9`.

Status: `partialPaid` for the algebraic and GB3-composition weld; `openState`
for the same-witness physical visibility estimate; `blocked` is not asserted
because a new same-object physical inequality could still discharge it. No
Agda/Lean typecheck was run by instruction, and neither Clay flag changes.

## Visual proof map

The accessible visual proof map is generated from the same forward/backward
surface and is linked from the repository-side diagram source:

- [CSK10 proof-flow PlantUML](../diagrams/YMClayP408CSK10ProofFlow.puml)
- [CSK10 bidirectional proof map](../../outputs/ym_p408_csk10_proof_map.html)
