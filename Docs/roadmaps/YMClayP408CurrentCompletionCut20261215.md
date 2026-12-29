# Current controlling completion cut — P.408 / B2 / L5

15 December 2026 · Johl Brown / DASHI, ChatGPT-assisted.
Entry PR #1589, head 7f42633575d31eec4a435d9c951007a2df02d324
(883 commits, mergeable on inspection). This supersedes older
*mandatory-work interpretations*, not any actual proof, historical
row, negative control or source scope. One selected dynamical
theorem remains. This is a dependency/phase audit, not a new
attenuation proof. Both Clay flags false.

## Route-neutral bidi weld — 16 December 2026

The shared intermediate is now explicit in
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda).
`BidiPhysicalTransferGap` retains one literal cutoff-indexed family and
requires both edges on that same object: `forwardFloorAt` is the physical
producer obligation, while `backwardFloorAt`, the transfer chain, and the
strict-loss budget are the pullback/receiver obligations. Its two projections
feed the existing physical-gap master and pullback-family surfaces and share
the same common floor by definitional equality.

This is a representation weld, not a new mass-gap theorem. CSK10, P33,
far-band, and direct signed-crossing routes are interchangeable only at this
boundary; none is promoted until it inhabits the forward field uniformly.
The plain-language visual is
[`YMClayP0BidiClosure.md`](../diagrams/YMClayP0BidiClosure.md).

The first route-specific reduction is also recorded in the new module:
`TerminalMinusLossBidiInput` reuses the existing terminal-minus-loss budget
and asks only for the exact scalar/list identity between its total loss and
the literal pullback list. When that identity and the existing transfer chain
are supplied, `terminalMinusLossBidi` inhabits the shared intermediate and
feeds both downstream projections. The identity is still an explicit physical
input; it is not inferred from positivity.

The direct P33 alternative now has a family-level constructor in the same
module: `P33FourStepBidiFamily` consumes the existing strict four-step margin
budget and literal transfer chain, derives the strict discounted-loss budget
from the positive margin, and constructs `p33FourStepBidi`. This is the first
non-CSK10 forward producer that reaches the shared middle without changing
the witness. Its margin and transfer-chain fields remain physical inputs, so
this closes the route composition but not the uniform physical estimate.

`P33TerminalScaleBidiFamily` now attaches that route to the existing
`TerminalScalePriorityThreeData` Combes--Thomas carrier and takes its literal
transfer chain directly. No duplicate Hessian or gap object is introduced.
The only remaining route-specific premise at this boundary is a common
positive margin satisfying the four-step budget; fixed-volume positivity is
not promoted to that uniform statement.

`P33UniformLossCeilingFamily` is the normalized quantifier form: one common
weighted-loss ceiling and one strict margin budget generate every local
four-step margin budget by monotonicity. This exposes the remaining physical
P33 target as a single cutoff-uniform loss estimate plus the existing literal
Combes–Thomas family, rather than allowing local margins to vary silently.

The same module records an exact route negative control: the paid terminal
Wilson-plus-gauge budget is `1549/196608`, whereas the four-step pullback
reference is `1/512 = 384/196608`. Therefore that terminal defect budget cannot
be reused as the accumulated RG loss ceiling, and no positive four-step margin
can be obtained from it. The P33 route still needs a distinct scale-transfer
loss estimate; terminal coercivity alone is not that estimate.

The route-neutral interface is now also generic over the forward producer:
`FourStepTransferBidiFamily` accepts an arbitrary terminal gap, four explicit
same-object `GapTransferStep`s, and one common positive margin budget. Its
constructor builds the same indexed transfer chain and both bidi edges without
using the P33 terminal constant. This is the intended entry point for the
existing effective Schur/Feshbach and direct-transfer-Schur constructions:
they need only supply their actual four-step estimates on the same witness.
The remaining P0 obligation is therefore precise: produce that common budget
uniformly for the physical family, with moving marks and normalization intact.
The generic constructor closes the representation route, not the physical
estimate or the Clay promotion gate.

The existing direct-transfer Schur owner is now connected to that generic
surface by `DirectFourStepTransferBidiFamily`. Each of its four steps keeps the
literal fine/coarse transfer maps and named gap function; explicit adjacent
gap equalities and a terminal equality are required before the steps can be
cast into one chain. Thus the route is same-object in the strong sense: the
Schur estimate cannot be proved for unrelated scalar gaps and then relabelled.
The new adapter is still conditional exactly where it should be—the common
physical margin/loss budget and the equalities for the actual moving family
remain inputs.

The same module now pays the exact relative-normalization compiler in
`SameWitnessSignedMarginFamily`. It preserves the literal `D=M+epsilon`
normalization, names moving-mark, normalization, collective, and ordered-limit
residuals, and requires their explicit recomposition and budget. From
`grossMargin * D - residual <= signedResponse`, a common witness normalization
floor, and a residual rate strictly below the gross margin, the machine-level
algebra derives one common positive floor. This is the precise M+epsilon weld;
its physical input is now exposed in the sharper form
`grossMargin * D - residual <= mᵀ C† m <= signedResponse`. The first inequality
is the actual same-witness Gram certificate; the second is the receiver. Neither
is fabricated by the compiler, and both remain the L5.b/L5.c physical theorem
on the original witness.

The literal-normalization claim is now structural rather than documentary:
the Agda record carries `MAt`, `epsilonAt`, `epsilonNonnegativeAt`, and the
pointwise equality `markedNormalizationAt = MAt + epsilonAt`. The GB3 adapter
copies these fields without changing the witness. This closes a representation
defect discovered during the bidi audit; it does not pay the physical Gram
visibility inequality.

The GB3 route is now attached to this compiler by
`GB3SameWitnessVisibilityFamily`. It preserves the literal Gram endpoint and
exposes the existing same-object chain
`mᵀ C† m <= ||g_J||² <= E` as two separately named inequalities before the
generic signed-margin adapter is constructed. This repairs the route boundary:
the GB3 dual/receiver is no longer conflated with the missing visibility
producer. The only unpaid GB3 input at this boundary is the actual uniform
left-hand estimate
`grossMargin * D - residual <= mᵀ C† m` on the moving marked witness. The
adapter is a formal composition weld, not a physical promotion.

## Historical four-coordinate hyperfabric — superseded 17 December 2026

The earlier Route-S BIDI audit temporarily counted four coordinates,
not three: the rational/real same-carrier expectation triple is a prerequisite
for the physical covariance weld, while the remaining three coordinates are
the two endpoint obligations and their shared OS consumer.

The executable acceptance surface is
[`check_ym_route_s_bidi_terminal_middle.py`](../../scripts/check_ym_route_s_bidi_terminal_middle.py).
Its terminal requirement map is:

* forward: the same-carrier expectation triple, uniform original-Wilson
  CMP116 localization, and same-family thermodynamic/continuum tails;
* backward: the same-family tails and the OS transfer/spectrum identification;
* shared middle: one indexed Wilson family carrying all of those fields.

The audit was compared against the current master history and the late
same-family branches. The existing finite family
`YMClaySUNVariablePhysicalCutoffFamilyExact` supplies the actual changing
finite Wilson measures and uniform bounded moments, but its own module states
that it does not prove cross-cutoff coarsening, continuum tightness, or the OS
mass gap. `BalabanLiteralWilsonNativeThermodynamicProducerExact` still takes
the four pair-tail fields as inputs, and
`YMClayD1OriginalRealCMP116VariableCutoffExact` still takes physical source
applicability, the uniform source envelope, and the physical decay calibration
as inputs. `YangMillsClayCMP119CoreSemigroupH3Exact` still takes the transfer,
matrix-element, cyclic-overlap, and physical-spectrum fields as one H3 record.

Therefore that historical hyperfabric has no sound constructor for any of the
three user-level analytic coordinates. The finite-family and bounded-moment
receipts are upstream support, not a same-family tail theorem; the configured
dyadic tail arithmetic is a reduction after the physical boundary/continuum
estimates are supplied; and the H3 record is a terminal consumer, not an OS
identification theorem. The later three-gate normalization below supersedes
the count: the expectation-triple weld is structural attachment to the
literal Wilson presentation, while the analytic gates are localization,
same-family tail convergence, and OS transfer-spectrum identification. This
is a controlled open state, not a promotion.

## Newer P.408 owner audit — 16 December 2026

The newer owner tip [`2e8b2551e2`](https://github.com/chboishabba/dashi_agda/commit/2e8b2551e2970f0af40f8673318408b1613765de)
adds CSK1–CSK7 signed collective/window controls, displaced-cut score
identities, and the exact checker `scripts/check_ym_signed_window.py`.
These are useful forward inputs: they retain the complete seam density,
endpoint velocity, moving cuts, and signed collective terms on their stated
finite source. The owner text nevertheless leaves the physical relative
reserve open. In particular, it does not establish either
`R_win <= 1 - epsilon` uniformly on the ordered witness or
`grossMargin * D - residual <= mᵀ C† m`.

Accordingly this owner tip is classified as conditional source-backed
coverage, not as a populated `forwardFloorAt`. The route-neutral middle is
already able to consume it once that inequality is supplied. The active
P0 search therefore remains the same-witness physical reserve itself, with
TG141/OD's complementary-arc transport and the GB3 dual/response chain as
the preferred existing interfaces. No new CSK wrapper or alternative inverse
theorem is warranted by this audit.

## TB3 forward route selection — 16 December 2026

The current ref audit found no newer physical payment beyond the owner tip
above (`origin/master` is `ce329c2903`). The strongest route-neutral
non-CSK10 reduction is TG143/TB1–TB3 in
[`YMClayP408TerminalBandCut20261214.md`](../physics/YMClayP408TerminalBandCut20261214.md):
on the original folded measure, a common compact-band share, far-band share,
bounded physical contrast, or direct positive-part estimate is sufficient for
the same forward floor. The reduction retains both orientations, the common
partition, the moving marked denominator, and the slow-witness reference cap.

The exact finite checks for this reduction pass, including the unbounded-moment
negative control. The remaining physical input is now selected explicitly:
prove one common `G`-dependent positive band/contrast floor on the actual
fixed-smear Wilson witness, or prove the direct signed positive-part estimate.
The existing complementary-arc Gram and GB3 chain remain the compatible
same-witness middle/backward interfaces, but neither may be used to infer this
floor. This is the next P0 producer target; CSK10 is supporting seam algebra
only.

## GB9/10 resolvent audit — 16 December 2026

The existing overlap-resolvent construction
[`YMClayP408OverlapResolvent20261215.md`](../physics/YMClayP408OverlapResolvent20261215.md)
was checked as a possible shortcut to the TB3 producer. Its exact finite
identity is valid:

`N_eta = <X,A(S^2+eta I)^(-1)AX>`, `0 <= P_eta <= N_eta <= ||CX||^2`,
and `Q_phys >= N_eta^2/(D P_eta) >= N_eta/D`.

It does not provide the missing uniform lower bound. Under transfer rescaling
the regulator must scale with the transfer, and in the exact slow two-state
control the normalized resolvent value collapses as the paired eigenvalue
ratio tends to one for every fixed scale-covariant regulator. The finite
checker therefore supports the identity and its negative control, but not a
physical `N_eta >= c_G D` estimate. Likewise, finite-mesh density of complete
invariant endpoint features gives no uniform Gram or acquisition floor.

Disposition: GB9/10 remains a conditional diagnostic and cannot populate
`forwardFloorAt`. The active producer is still TB3's common band/contrast
floor or the direct signed positive-part estimate on the original Wilson
family.

## Joint-response boundary after the owner sweep — 16 December 2026

The remaining physical work is not an unclassified collection of local score
lemmas. GB17's joint original-law integration-by-parts identity and its
singleton conditional decomposition are exact finite-cutoff ingredients, but
the retained two-state control in
[`YMClayP408GB17JointQuotientResponse20261215.md`](../physics/YMClayP408GB17JointQuotientResponse20261215.md)
shows that angular positivity, concentration, and finite-degree filters do not
imply a relative floor. The sharp-polar and collective-contact owners likewise
pay absolute signed moment/contact budgets, while the retained-bridge owner
pays the weak restoration interval only. The unresolved physical interval is
the complete signed coherent response on `[s_*, beta]`, including endpoint and
moving-mark terms, relative to the literal `D`.

This is the next producer boundary for TB3/GB3: either prove that joint
response gives a common band/contrast floor on the original witness, or close
the direct P.408 positive-part estimate there. No local IBP, finite-cutoff
strict positivity, auxiliary redraw, or resolvent identity may be promoted as
that floor without this physical-scale relative comparison.

The formal route now includes the corresponding same-object weld in
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda):
`SameWitnessSignedResponseBidiInput` carries the already-compiled literal
`M+epsilon` margin, identifies its signed response with the literal physical
gap, and retains the terminal/list backward receiver on that same family.
This closes the interface defect between the signed-response compiler and
`forwardFloorAt`; it does not inhabit `signedResponseToPhysicalGapAt`, which
remains the TB3/GB3/direct-physics obligation.

## Post-weld closure ledger — exact route from the shared middle to Clay

The same-object weld is not the final identification. It is the final
representation boundary for the selected B2/L5 route: the forward producer,
the common bidi middle, and the backward receiver now quantify over the same
literal marked Wilson family. The remaining steps are the following, in this
order.

### P0: populate the forward edge on the original witness

1. **Freeze the actor.** Instantiate one ordered late Wilson family for each
   admitted cutoff, group, volume, mark pair, and fixed physical clock. Keep the
   original transfer `K_t`, the moving marks, the literal `D = M + epsilon`,
   and the same tangent throughout. No auxiliary mode list, redraw, or
   independently chosen Gram carrier may enter this step.
2. **Finish the carrier identification.** Supply the actual transfer-feature
   map into the Wilson curl/tangent carrier and prove, at every cutoff, the
   response, metric, adjoint-range, and Moore–Penrose identities that turn the
   literal P.408 quantity into the physical Wilson quadratic energy. The finite
   `YMOverlapCrossTransport` identity is only the algebraic target; it is not
   this physical map.
3. **Prove the relative reserve.** With that same map and normalization prove
   one of the equivalent producer statements, uniformly on the ordered
   witness:

   `grossMargin * D - residual <= mᵀ C† m`,

   or a directly equivalent TB3/P.408 positive-part, band/contrast, or signed
   endpoint exclusion whose constants give `E_j >= delta_G D_j - o(D_j)`.
   The residual must include moving marks, collective terms, endpoint terms,
   ordered-limit errors, and the literal `M + epsilon` denominator.
4. **Instantiate `forwardFloorAt`.** Convert the uniform reserve into the
   route-neutral `BidiPhysicalTransferGap` forward field. This is the first
   point at which the shared middle is inhabited; all previous welds are
   conditional compilers.

### Bidi middle and backward edge

5. **Compose without changing the witness.** Feed the populated forward field
   and the existing literal transfer chain into the same indexed bidi object.
   Check that the common floor, cutoff index, marks, normalization, and gap
   function are definitionally the same on both projections.
6. **Apply the existing receiver.** Use the GB1/GB2/GB3 slow-witness receiver
   and the strict-loss budget to obtain the common exclusion of sufficiently
   slow admitted witnesses. For `f(v) = (1-v)^2/v`, choose `v` from the
   proved `delta_G`, then retain the resulting positive transfer-Hamiltonian
   gap. This step is already a receiving theorem once step 4 exists.

### From the selected gap to the Clay object

7. **Complete the same-family continuum input.** Instantiate the actual
   compact-simple-group Wilson measures and ordered continuum/infinite-volume
   limits; prove agreement with the reconstructed physical Gram/OS closure,
   not merely an abstract `Set`-typed equality.
8. **Supply all-field local QFT coverage.** On that same family, provide the
   renormalized gauge-invariant local fields, short-distance Yang–Mills
   correspondence, stress/Ward/anomaly data, nontriviality, and the required
   distributional/OS limits. The selected gap does not imply these fields.
9. **Promote group scope.** Repeat or parameterize steps 1–8 for every
   required compact simple `G` and global form, with constants uniform within
   each admitted dense-word family. SU(2) calculations alone do not close this
   gate.
10. **Run the release verification.** Replay the pinned Agda/Lean kernels and
    trust/axiom audit through the sanctioned entrypoints, rerun exact checks
    and negative controls, preserve source attribution, and obtain independent
    mathematical review. Only after these gates may the repository completion
    flag be true; publication/acceptance remains a separate external gate.

### Double-check of the outstanding set

The 16 December audit adds one exact transport result:
`physicalFeatureGramCostHasP33Floor` in
`BalabanP408WilsonFeatureGramIdentificationExact.agda` carries the existing
physical `1/32` Hessian floor through the already-proved feature/Hessian
equality.  Its conclusion is intentionally against the physical bond-field
norm.  It does **not** identify that norm with the literal marked
`M+epsilon`, nor does it identify the physical seam insertion with the KKT
response.  Therefore it does not populate `physicalFloorAt` or
`forwardFloorAt`; those remain the same-witness producer obligations.

The audit finds no completed hidden producer in the Wilson transfer modules:
`BalabanWilsonTransferBlockingExact` proves composition of reflection-positive
blocks, while `BalabanTransferKernelTraceNaturalityExact` and
`BalabanLiteralTransferNaturalityMasterExact` prove the transfer square from
kernel/trace naturality assumptions. Their literal physical inputs remain
conditional. Therefore the exact unpaid set is:

* the original-witness relative reserve and its physical transfer-feature ↔
  Wilson-curl identification (P0/B2/L5; the active blocker);
* same-family continuum/local-field existence and correspondence (A0.2/C1);
* all compact-simple-group/global-form coverage (G1);
* kernel replay, transitive trust/provenance audit, and independent review
  (V01–V04).

The following are **not** additional independent blockers after the weld:
CSK10 seam algebra, the finite spectral cost identity, the GB3 dual receiver,
the transfer-chain compiler, the optional resolvent, and the alternative
pressure/radial/RG routes. They are supporting routes or conditional
receivers; none can be promoted into step 4 without the same physical reserve.



### Route-S owner min-cut — 18 December 2026

The terminal three-input boundary was audited against its downstream owners.
This removes stale overcounting without promoting any conditional input:

* **P1 finite clustering** is a compiler theorem once the exact selected-J
  CMP116/R320 source payment and same-carrier Wilson presentation are supplied.
  The remaining source leaf is `selectedPhysicalJEqualsCMP116SourceCoordinate`
  together with the published localization application on that carrier.
* **P2 expectation limits** are not three independent limits. The native
  Wilson measure owner constructs all three from bounded-observable convergence
  on one physical carrier; the remaining input is the existing R445 marked
  preferred-expectation/thermodynamic source. The native path does not need a
  new support-distance theorem.
* **P3 covariance = spectrum correlation** is already definitional in R281.
  The remaining input is only the actual equality between that R281 spectrum
  and the Hamiltonian produced by the OS reconstruction.

The exact regression is
`scripts/check_ym_clay_route_s_boundary_audit.py`. Its min-cut output is now
explicit: CMP116 applicability, R445/native marked inputs, and OS-spectrum
identification. This is a reduction of the proof obligations, not a Clay
promotion; all three remain physical inputs and the broader same-family,
all-group, local-field, and verification gates remain downstream.

The OS-owner sweep confirms the P3 endpoint is already correctly shaped:
`YangMillsDirectSourceOSReconstructedSpectrumH3Exact.agda` and
`YangMillsClayCMP119RealSameOSH3Exact.agda` compile the exact R281 source into
the exact CMP119 OS reconstruction. Their remaining fields are the physical
spectral/cyclicity statement, not a missing representation adapter. Likewise,
`YangMillsDirectSourceOSCompactSimpleH5Exact.agda` already maps the package
over every classified compact simple group; its remaining field is the actual
direct-source continuation for each group. These compiler surfaces therefore
cannot be promoted by re-wrapping them.

The regression additionally checks these H3/H5 owners and reports the terminal
owner state alongside the P1/P2/P3 min-cut.

The P2 carrier audit also checked the tempting shortcut through
`YangMillsClayPinnedCMP119CovarianceCarrierExact.agda`. That owner does give a
same-family real CMP119 expectation carrier with definitional finite/continuum
expectation convergence, but its observable carrier is
`Configuration → ℝ`, not the native rational Wilson cylinder carrier consumed
by the Route-S P2 endpoint. The native Wilson endpoint remains the correct
consumer; its `R445.MarkedPreferredExpectationInputs` still requires the
same-family moment realization, bounded-observable tail, and
uniform-integrability witnesses. Identifying the two carriers by type would be
an invalid cross-family substitution.

For P1, the preferred same-family owner is instead the real pinned CMP119
route. `YangMillsClayPinnedCMP119RealCMP116ClusteringExact.agda` proves the
finite response-to-covariance and covariance-to-continuum transport on the
actual CMP119 family. `YangMillsClayPinnedCMP119RealCMP116PhysicalUpperExact.agda`
then compiles that route into the existing upper consumer. The remaining
physical fields at this owner boundary are selected CMP116 source applicability
and source-envelope-to-physical-upper calibration. This is the direct P1
route; it does not solve native rational-Wilson P2 or H3.

## GB6–8 follow-up — same-F OPE adapter and exact parity obstruction

[Analytical owner](../physics/YMClayP408GB3SameWitness20261215.md).
Entry f4dc1d7f mergeable. Correct the earlier A/C witness-mismatch
wording: the pinned Accepted.source already supplies hpublic :
(YangMills.hierarchy F Q).Properties o.per, whose .ope field is
exactly the existing OPECheck.from_source input. The same-F OPE
join requires no additional diagonal subsequence. Source-written
adapter in Artifacts/ym-terminal-frontier/DonorSameWitnessOPE.lean
awaits actual pinned donor Lean replay; full physical semantic,
all-field OS and same-family short-distance scope remain open.
No use of independent existential OPE.constructed.
Actual L,R commute; parity changes sector rather than annihilating
L²-R². Proposed z=(L-R)B X can even give negative numerator with
positive channel >D/2 (exact finite control). TG140 OD2–4 already
provides the nonnegative actual two-pin conditional residual test;
missing lower visibility ||E[(A_ext^*-B_ext^*)f|J]||²>=delta_G D
or other original L5 OR route. No new compulsory criterion.
340 exact local assertions PASS, executed blob
f8abcbe826e74da69161aa43640819f7cf2346ba.
No kernel, CI, physical gap or acceptance; both Clay flags false.


## AUTHORITATIVE 15 December re-audit after PM61–63 (entry a6df2be3)

This section supersedes older mandatory-work interpretations and stale
priorities in this file, not source proofs, attribution, or historical
row IDs. PR #1589 entry a6df2be3f46ee67b8d5e3407a75fb1e4c705cc44,
947 commits, mergeable on inspection. Johl Brown / DASHI, ChatGPT-assisted.
**One selected dynamical theorem B2/L5 remains open. Full Clay closure
also needs same-family existence/field/coverage and verification.**
Higgs, E6/KK, SI numeric calibration beyond the actual YM physical
clock, GRQFT unification, fermion matching and antigravity are not
dependencies of this pure four-dimensional YM theorem. Keep their
research and attribution separate; do not advance them as YM P0.

### Fresh source audit and actual Clay contract

Read Jaffe–Witten, official Clay problem description pp.5–6
(https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf):
nontrivial quantum Yang–Mills on R^4 for each compact simple G,
axiomatic local QFT at the stated strength, positive finite physical
mass threshold, short-distance YM correspondence including stress/OPE.
An isolated particle, confinement, all-orders perturbative matching,
uniqueness of every thermodynamic limit or formalization in a particular
proof assistant is not an additional Clay mathematical requirement.
The repository's kernel/semantic acceptance is its own stricter release
discipline. Do not confuse a nontrivial scalar model with the full local
field theory or pure YM with a Higgs-generated gauge boson mass.

Fresh literal source reopens:
- PM1–5, PM17–18, PM53–63, TG139 GB1–5, TG143 TB1–5,
  TG141 OG5, TG162 and original P.408 ledger.
- #1536 884f78d4 and #1557 95620f78 merged (original finite
  source/reconstruction welds, not physical gap); #1444 b0e53e2e
  open (explicit original analytic/source obligations); #1567
  33433a5d open (manuscript reconciliation, not terminal proof).
- Literal compiler YangMillsDirectSourceOSLiteralClayMaxCutExact.agda
  blob 97f1ecfa6dcb2b0b7c6d1c83fc303809f33d0b5a still requires
  compactSimpleDirectSource, localSameFamily, nontrivialSameSystem.
  literalClaySolution takes those as INPUTS. Compiler level metadata
  is not evidence of an inhabited physical input or a fresh kernel run.
- BalabanUniformTerminalMinusLossGapExact.agda blob
  31d8d126616ff3ab1979b708bdff1b9108b37c33 requires terminalFloorUniform,
  lossCeilingUniform and pulledBackGapBelowPhysical; the strict budget
  is an INPUT. BalabanCutoffUniformPhysicalTransferGapMasterExact.agda
  blob 28d2db21edaf40a2fd2b85776cd1fa4809c37f23 still requires
  commonFloorBelowPulledBackGap; physical producer level conditional.
  Targeted default-branch symbol search did not locate a completed
  unconditional source producer. No claim of exhaustive repo-wide
  nonexistence.
- Reopened pinned donor yang-mills-group/YM@55ba9fc36293b3f4d52c6b1f813169a0be76ee98,
  submissions/openai-20261028/checks/CombinedAcceptance.lean
  (2b22d1c94ca5b21fdfaae89e97e6c05ad7096af9),
  AcceptanceSpec.lean (c8ba61da441bd8052877d789d2f67de78a4cccd6),
  docs/checks.md (87474d281f9bfa3070969815ca5b68579ba093ed),
  submission/YM/EveryPhase/Light.lean (a2a725f5a4680a26e6a452c905e7881e0771beed),
  Decay.lean (777e82419b45d309700109dce01bc3cb790d29c8),
  Vacuum.lean (389ffb8306de90675b05ce0632d27e8917722779).
  Combined acceptance chooses family C before order and one table/F.
  Independent OS bridge is selected centered stress-trace SCALAR,
  not all-field OS; selected translation Ward and leading trace are
  genuine stated clauses. The review explicitly excludes mass gap
  and all-orders perturbative matching. The separate reviewed OPE
  endpoint does NOT itself identify its existential witness with
  combined acceptance's witness; use from_source on the SAME F if
  its needed OPE hypothesis is verified, otherwise prove that
  correspondence. EveryPhase light_bound, inverse_square and
  boundary_zero_energy give soft/decay/vacuum inputs, not a positive
  interval of absent nonzero energy. Preserve donor attribution.
  No assumption of full all-field, transitive trust, or new kernel
  acceptance from these body reads.

### A. Mathematical max-cut, without duplicating existing receivers

| ID | Exact exit lemma / acceptance condition | Disposition |
| --- | --- | --- |
| A0.1 (S01–06, with S04 route scope) | Pin the actual same group/global form, Haar/Wilson and reflection-positive source, beta(a), physical normalization, order of limits and literal mark transfer. Verify reviewed source applicability rather than reconstruct every finite identity. | Open full applicability, scoped finite/adopted adapters supplied |
| A0.2/E (S07, E01–11) | Renormalized local gauge-invariant smeared joint Schwinger distributions with contact/mixing, uniform distributional growth, common refinement and infinite-volume/trace limit, continuous Euclidean covariance, positivity/symmetry and pre-gap OS H on the same family. Existing diagonal/OS receivers; actual full local-field inputs still needed or adopted with proof. | Open full all-field correspondence |
| C1 (C01–08, overlaps A0.2) | Same-family actual curvature and covariant-derivative fields, normalized short-distance YM correspondence, OPE coefficients and controlled remainder at required scope, stress and Ward/anomaly identities, noncollapsed separated centered field state. Pin same F for adopted OPE; scalar leading trace is scoped input. | Open same-family coverage; do not demand all-orders matching |
| B1/B3 (B04–05,H01–02,E12,C09) | Literal H/H*, both arcs, reference cap, physical clock and dense/phase/vacuum/same-H spectral synthesis. Apply already supplied adapters at admitted scope once actual A/C and B2 hold; obtain nontrivial finite threshold and full vacuum complement. | Scoped receivers supplied; actual instantiation/synthesis pending |
| B2/L5 (B01–03) | ONE dynamical theorem on original ordered late witness: common positive relative acceleration floor or one sufficient OR exclusion. | ACTIVE P0 OPEN |
| G1/H03 | Prove/instantiate A/C and B2 for every required compact simple G/global form, with constants common within G and across its admitted dense words. | Open; SU2-only results not coverage |
| H04–06 | Fill actual three literal compiler inputs on one real/complex OS actor, not arbitrary semantic labels. | Conditional receiver, blocked by physical inputs and trust |
| V01–03 | Audit transitive source and analytic axioms/semantics, pinned local Lean/Agda kernel and regression. | Open, project acceptance not extra Clay dynamics |
| V04 | Independent mathematical review/publication and Clay governance. | Open, distinct from proof construction |

The full existence and local-field correspondence are substantive
mathematical obligations, not mere clerical steps after a gap proof.
A0.2/E and C1 share field/renormalization evidence; do not count them
twice as separate proofs of identical facts. Group coverage is a
quantifier on all mathematical inputs, not another SU2 gap criterion.

### B. Exact B2/L5 — freeze the existing backward receiver

At actual fixed physical h, T_G=exp(-2h H_G), common q_G in (0,1)
and word-dependent finite A_w are sufficient for
d_w(n)=<w,T_G^n(I-T_G)w> <= A_w q_G^n.
Use literal SY2/BC5 folded D_j and E_j as in section 2 below.
For putative slow visible compact band [r,s] and v<r, the already
supplied backward edge is D_j>=c_w r^j and
E_j/D_j<=f(v)+2 v^(j-1)F_*/D_j=f(v)+o(1), f(v)=(1-v)^2/v.
The missing forward theorem is E_j>=delta_G D_j-o(D_j) for common
delta_G>0 and common sufficiently slow threshold, along an admitted
unbounded late subsequence of EVERY such witness, or direct exclusion.
The threshold v_delta=(2+delta_G-sqrt(delta_G²+4 delta_G))/2
excludes the corresponding slow band, giving -log(v_delta)/(2h)
on the admitted same-H receiver. Actual full vacuum and dense field
premises retained. No assumption of a positive backward reserve.

The five existing sufficient OR routes remain:
direct L5/TB3 relative floor; bounded contrast/compact far share with
paid tail; P.408 Q-positive-part or direct physical D decay/soft-band
exclusion; GB3 bounded-cost geometric physical dual; actual physical
slab/thermal/transfer common rate. These overlap, not five gates.
For GB3 on actual X and LZ=K^b Z,RZ=Z K^b, acquire z with
Re<X,(L-R)z>>=c_G D and ||(L+R)z||<=M_G sqrt(D).
Existing GB2 gives the sufficient floor 4(c_G/M_G)^2. Producing that
physical test is open, not the receiving Cauchy inequality.

### C. If using PM17–63 restoration: precisely what remains

Use the actual moving mark and R=(E+eps)/(D+E/4+eps),
eps=D_beta/16. On the admitted SU2 weak-spatial anchor/crossing path,
the last passage from R=1/2 to R=1/4 forces the original single-copy
integral
 integral_{s_left}^{s_right}
   Cov(W_E-R W_M,K_1) / [4s(E+eps)] ds = log 2
(up to already documented mesh errors on applicable versions).
For full two-copy difference use denominator 8s(E+eps), not 4s.
The exact missing payment is a uniform strict upper exclusion
<log 2 on that actual witness crossing (or a different OR proof).
A common relative O(beta^-p), p>0, across the complete response
would suffice on the stated PM19 anchor, since beta^-p log beta ->0.
This rate is sufficient, not necessary; neither it nor a favorable
integrated sign has been proved.

L5.a supplied at stated scopes: BA91–94 private/anchor/caps,
TG95 common-grid distant contacts, TG177 signed shell assembly,
PM17–18 nonlinear Ward and moving mark, PM48–51 local signed
curvature cancellation, PM55 cross-cut quadratic Ward cancellation
for cut-independent marks, PM59 same-cut prefix covariance exact,
PM4/58/61 spatial–electric pressure envelopes and padded cut forms,
PM62 common radial/score decomposition, TG143 backward receiver.
Guard actual source, group, cut/stencil/mark and ordered limits.
No extra replacement proof when retaining the whole original law.
PM16/19 weak anchor scope not silently extended from SU2 to all G.

L5.b unpaid complete signed response, not independent positivity
of every component:
- Literal half-local return <f,g_V+k f> and acceleration counterpart,
  including both halves; g_V conditional covariance may be replaced
  once by same-cut martingale sum with factor 1/2. Retain centered
  exterior score and complete suffix interactions. Norm relative
  to physical sqrt(D),sqrt(E) or signed pairing bound not obtained.
- Both original cut linear responses after PM55; PM58/61 combined
  spatial-electric signed form on actual padded kernels. PM62
  P=a YY* - R XX*, a=1-R/4, Tr P=-(1-R)eps, split signed
  score into relative spectral-width, double commutator and
  regularizer only on justified domains. No small full-space
  score norm, no absolute-energy shortened-pad/pressure uniformity
  and no common crossing sign derived. Cut-contact terms if needed
  retained, not presumed zero. This and the half response are one
  signed sum; separate pressure/commutator bounds optional.
L5.c uniform per-G physical threshold on actual ordered clock;
not separately another theorem, and no numerical beta_* without
the missing physical bound. Do not turn a small absolute error,
a positive finite lattice gap, raw derivative cap, common-pad
contraction, local susceptibility, or exact algebra into this floor.

### D. Execution / stop conditions

P0 proof: work directly on the combined physical signed endpoint
margin using existing forward identities and backward slow witness.
Prefer a direct GB3/P.408 exclusion if it avoids proving separate
pressure, radial, toron, shell, nonconstant, local domination or RG
bounds. No new mandatory observer programme or more source-local
identities unless they actually pay the signed relative inequality.
In parallel audit actual A/C source applicability and same-F local
fields, with explicit missing hypotheses; use reviewed donor where
valid, native/published fallback only for unmet required premises.
After a complete B2 producer verify all-group instances and same-H
synthesis, then run exact pinned local formal kernels/trust and
regressions and assemble the reviewable mathematical manuscript.
No CI, no master merge, no percentage or time estimate, no promotion
from a test count. Full historical 60 rows remain unchanged, including
alternative R/P/N/Q owners. Both Clay flags false.

Validation in this audit: actual source readback, row-ID/count
preservation and machine/human roadmap consistency. Not a new
analytical proof, full transitive source audit, continuous Wilson
integration or kernel replay. No claim that optional routes are false
or that every historical branch has been exhaustively searched.


## Current authoritative reconciliation — after PM16 (15 December)

Entry #1589 c3721446 (930 commits, mergeable). Actual re-audit of
P.66 P.291–294, P.67 P.295–299, P.77 P.342–345, P.96–97, TG140,
TG143, PM10–16, #1567 e3ea16c4 and pinned October CombinedAcceptance.
The [same-period norm audit](../physics/YMClayTerminalRetainedStrataSignedResponse20261207.md)
adds the exact three-pin identity M=C+I and a physical-clock translated
multiplication countercontrol with positive absolute gap and polynomial
calibration. It also proves the sharp-time raw norm obstruction where
the selected leading trace and separated smear correspondence hold.
This is a correction of the optional cube mark interface, not new
dynamical attenuation. P.66 bounded reflection norm and P.67 exterior
prediction are already supplied; do not require their reproof or infer
a uniform short-INTERIOR norm by forgetting the joint endpoint
innovation. P.77 already transfers the full low-invariant-mass
obstruction to a fixed nonzero-momentum annulus on the same physical
Poincare actor. Zero spatial momentum is not an independent mandatory
problem. Its strict light-cone excess remains an OR route, not an
additional theorem.

| Current controlling component | Disposition |
| --- | --- |
| B1 physical calibrated source and spectral receiver | Supplied at reviewed scope; exact source and dense-family applicability guarded |
| L5.a center/private/remote, moving mark, exact nonlinear Ward and regularized receiver | Supplied at stated scopes; no extra replacement theorem if using full original law |
| PM16 full interacting weak-spatial interval | Derived for defining SU2 and admitted translated marks; s<=1/(256 ceil(2beta+3)) |
| L5.b original continuous collective signed physical margin (or direct isotropic alternative) | OPEN, no verified strict sign on remaining interval |
| L5.c one common per-G constant on actual ordered witness | OPEN quantifier of L5 |
| B2 (rows B01–03) | ONE selected dynamical theorem, OPEN |
| Optional cube BP, short-interior norm, stationary-order, RG reserve, radial/nonconstant charts, purity and annular alternatives | NOT independent mandatory gates |
| A0.1, A0.2/C1, G1, H04–06, V01–04 | Retain separate same-family correspondence, coverage, synthesis, review and trust scopes |

**Exact active direct target:** on the literal original late slow
witness and ordered limits prove E_j-delta_G D_j >= -o(D_j)
for common delta_G>0 along an admitted unbounded late subsequence,
or contradict the witness using any already supplied TB3/P.408
OR receiver. If using PM14–16, the last passage lies in
(s_*,beta] and the actual retained signed stress integral equals
log 2+o_mesh(1); strict upper exclusion on those actual slow
endpoints remains unproved. The physical-cube alternative
would require actual tuned BP and a valid mark/order comparison,
not an unproved classical L2 bound inferred from OS. P96.1 is an
exact optional comparison, not another necessary max-cut row.

Testing: 290 exact rational assertions and 8 floating physical-clock
diagnostics executed and readback-verified, checker blob
48acc5e22c758fabe6baabf82fba0f7cff042c88.
Replayed PM14–15 4683 and PM16 49926 exact assertions, matching
their committed hashes. Targeted audit, not exhaustive transitive
verification; no new kernel proof, CI/master mutation or independent
acceptance. Both Clay flags false.

## Historical controlling cut after RP7–11 / PM7–9 (15 December)

Re-audited actual entry head 8ca55fdb856887dd05b5e98edafd310f4370bc57
(921 commits, mergeable). Earlier P.30 [P.114–118](../physics/YMClayTerminalCentralFluxResidual20261207.md)
already supplies exact finite-center topology, partial-shared replicas,
local quotient marks and center conditional Hessian at isotropy. RP7–9
extend the strong restoration scope and differentiate the private
sector. [RP10–11](../physics/YMClayP408RootedChartPayment20261215.md)
extend locality to the moving conditional marks and entire spatial
score on the original quotient marginal. Do not count P.30 as a
missing theorem or claim its original mechanism anew. PM7–9 pay
the even relative-moment cancellation, not the favorable sign.

| Current component | Disposition |
| --- | --- |
| P.30 / RP7–11, contractible finite-center class | Derived at admitted source/strong-path scope; moving-mark and full-score localization now included |
| PM1–9 and TG143 | Actual physical score geometry, even displacement and folded moments supplied; pressure-only sign inference refuted |
| L5.a | Combined center/private/remote payment supplied at stated scopes; actual witness instantiation and any additional chosen replacement error still guarded |
| L5.b | OPEN: combined continuous retained physical margin, including near/contact, nonlinear and untouched exterior |
| L5.c | OPEN quantifier of L5: common per-G rate on original ordered physical calendar |
| Separate radial, global transverse chart, renormalized determinant, absolute-energy pressure bounds | OPTIONAL route-specific estimates, not mandatory |
| B2/L5 | ONE selected dynamical theorem, OPEN |

**Exact residual on the direct quotient endpoint (admitted contractible
class).** Write the literal BC5/SY2 signed linear combinations of
original separated covariances as D_j and E_j. In each placement replace
F,G by f=E_beta[F|R_F], g=E_beta[G|R_G] on the SAME original quotient
marginal, with mesoscopic collars. Call the resulting combinations
D_j^loc,E_j^loc. RP7–11 give D_j-D_j^loc=o(D_j),
E_j-E_j^loc=o(D_j) in the mesh-first order at each fixed j.
No assumption of an independent adjoint Wilson law or positivity of
individual signed terms. The exact remaining sufficient inequality is

    E_j^loc - delta_G D_j^loc >= -o(D_j),

for a common delta_G>0 on each actual sufficiently slow visible witness,
along an admitted unbounded late subsequence. Equivalently use the
original E_j>=delta_G D_j-o(D_j), or any existing TB3/P.408 OR route.
If using restoration, RP11 gives the complete strong-path derivative
as Cov((f-Ef)(g-Eg), A_loc) + Cov(f',g)+Cov(f,g') in each placement,
plus the paid joint error. A_loc is the sum of original local
conditional plaquette scores. The local moving derivatives retain
contact covariances. The continuous signed response itself is not
bounded, and the weak interval is not asserted paid by this new
quotient construction. Using the isotropic endpoint avoids needing
a separately proved weak-path quotient continuation.

**Next implementation target:** obtain the strict collective
neutral margin on that original marginal/actual mark and feed it
directly into TB3. No further local center, staple, pressure or
spectral-moment refinements unless they materially pay that
inequality. Keep winding/noncontractible or other unadmitted words
on their original owners; dense-word/group/source applicability
is not inferred from this subset. A0.1, A0.2/C1, G1, H04–06,
V01–04 remain as in section 5. No independent acceptance or kernel
verification. Both Clay flags false.

Audit cross-check: master targeted P.30/P.52 and R559 searches;
#1536 884f78d4 and #1557 95620f78 merged; #1444 b0e53e2e
open with explicit scientific obligations; #1290 abdc0452
and #1366 4a59483b explicitly normalize/non-promote, not
a new physical floor. No already-supplied L5 floor found in
these inspected owners; not an exhaustive transitive audit.
RP10–11 checker 23,144 exact rational assertions, local and
committed blob b3410b0a40213bee7c18df1aba17f701c7c5f585.
Analytical owner update d32aee4e; scalar Lean extension
10903de9 unchecked. No CI/master mutation.

## 1. Authority and audit

Reopened the actual branch bodies of
- [original P.408](../physics/YMClayTerminalFixedSmearUrsellCylinder20261208.md),
  especially late.loss.1–3, LRB1–5 and the 12 December witness-relative design;
- [BA91–94](../physics/YMClayP408ContinuousBlockWeld20261211.md),
  [TG94–95](../physics/YMClayP408RetainedBridgeAmplification20261210.md);
- [TG141 OG5](../physics/YMClayP408OverlapLoopGram20261214.md),
  [TG143 TB1–5](../physics/YMClayP408TerminalBandCut20261214.md),
  [TG177 OS1–5](../physics/YMClayP408OuterShellResummation20261214.md);
- [whole-system reverse-solve](YMClayTerminalWholeSystemReverseSolve20261208.md),
  [selected actor](YMClaySelectedActorCompletionPlan20261207.md),
  [60-row ledger](YMClayTerminalRemainingLemmaLedger20261204.md)
  and its machine JSON;
- recent [FT1–7](../physics/YMClayP408PeriodicFastToron20261214.md),
  [FP1–5](../physics/YMClayP408FastParityGram20261215.md),
  [RP1–6](../physics/YMClayP408RootedChartPayment20261215.md),
  [SPG1–5](../physics/YMClayP408CollectiveSignProbability20261215.md),
  [SH1–6](../physics/YMClayP408SmoothHorizontalScoreWeld20261215.md).

The direct donor audit remains pinned to
yang-mills-group/YM@55ba9fc36293b3f4d52c6b1f813169a0be76ee98
as in the 12 December audit and OG5. No fresh transitive donor
verification or adoption promotion is claimed. Wilson/Bałaban,
JMD, reviewer, meta-introspector and all donor attributions remain
with their original owners, per Docs/SourceAttributionPolicy.md.
The 60 historical IDs/kinds/owners are not 60 required new theorems.

## 2. Freeze the selected endpoint and exact remaining lemma

For every actual admitted compact connected simple G (including
the required global-form coverage), fixed physical h>0 and
SAME reconstructed H_G, let T_G=exp(-2h H_G). The terminal
selected B output is a common q_G in (0,1) per G such that every
admitted dense centered fixed-smear word w has finite A_w with

    d_w(n)=<w,T_G^n(I-T_G)w> <= A_w q_G^n.

Existing same-H spectral calculus consumes this bound, excluding
the nonstatic band (q_G,1) and, with the actual full vacuum and
density premises, yields kappa_G=-log(q_G)/(2h)>0. This is not
a theorem about the bare Wilson Hamiltonian at one fixed mesh,
or a number uniform in all groups.

**L5 — OPEN, sole selected dynamical payment.** On the actual
SY2/BC5 folded measure, with literal H/H*, both orientations,
both original arcs and one common partition, let

    D_j=int (1+y^J)y^j dA_*,
    E_j=int f(y)(1+y^J)y^j dA_*,
    f(y)=(1-y)^2/y, F_*=int dA_*.

The mesh-first fixed physical period p, then late-period/width
calendar, and same fixed-smear witnesses of P.18.3/SY2/TB2 are
unchanged. For a hypothetical compact positive slow spectral
witness [r,s] inside (v,1), D_j>=c_w r^j and F_*<=exp(o_w(j))
at the admitted scope. The already-derived backward inequality is

    E_j/D_j <= f(v)+2 v^(j-1) F_*/D_j = f(v)+o(1), v<r.

**Primary deliverable L5-relative:** establish a common
delta_G>0 (and common sufficiently-slow band threshold) for
every such putative slow visible witness, with

    E_j >= delta_G D_j - o(D_j)

on an admitted unbounded late subsequence in the ordered limits,
or directly contradict the witness. No uniform relative bound
over all finite-cutoff tests, all periods or arbitrary tiny
denominators is demanded. The witness selects a positive D_j.
For r>v_delta=(2+delta_G-sqrt(delta_G^2+4 delta_G))/2, choose
v between v_delta and r; f(v)<delta_G contradicts the
backward inequality. The corresponding excluded band gives
energy threshold -log(v_delta)/(2h) subject to the existing
same-H premises. Constants common per G, amplitudes and
subsequences may depend on the witness.

**Equivalent/sufficient alternatives (OR, not AND):**
1. TB2 bounded contrast or compact-band/far-share floor on the
   same late witness with the paid fast tail; or direct P.18.3
   soft-band contradiction.
2. Original P.408 signed Q_j(q)=(1-q)^2 D_j-q E_j, with
   common q in (0,1) and positive part mesh-first at most
   exp(-eta_G p+o_w(p)), eta_G>0 per G. Choose q near 1 for
   the relative floor; a direct Q bound is also sufficient via
   the existing slow-witness/quarter-calendar argument.
3. Original direct D_j decay / late.loss.1–3 comparison on
   its literal calendar, or a correctly normalized physical
   slab/transfer/thermal criterion with an actual common rate.

No fresh spectral receiver, local curvature positivity,
universal physical Poincare estimate, full toron integration
or all-depth native RG is mandatory alongside a direct L5 proof.

## 3. Actual forward cut: paid vs remaining

| Component | Audit disposition |
| --- | --- |
| BA91 actual calibrated fixed-smear polynomial mark/support caps | Supplied at pinned source scope; retain actual mark/clock applicability |
| BA92–94 all-group private covariance and third score cumulant, whole restoration interval | Supplied on admitted collars/calendar; fixed-p mesh-first zero, not a simultaneous p(a) estimate |
| BA94 temporal-only unnormalized signed anchor | Supplied, mesh-first zero; no positive normalized angle at this vanishing anchor |
| TG95 common grid and distant-time moving contacts | Supplied on compatible deterministic grid; near/contact and collective neutral terms retained |
| TG177 signed endpoint Gram / triangular tangent | Exact source-written identity; do not estimate each opposite-sign derivative in isolation |
| TG142/TG143 E/D measurement, folded band, fast-tail and spectral receiver | Supplied at stated scope, conditional on actual source/witness; no forward lower floor yet |
| RP1–2 long connected rough events and full exceptional covariance | Supplied under inherited all-set and polynomial caps; short/mixed and chart-specific excluded terms not generally paid |
| P.84, SPG1–5, SH1–6 score/overlap tools | Supporting fixed-depth and local algebra; not a uniform physical estimate |
| Complete interacting outer retained signed response on original isotropic source | OPEN — the only selected dynamical producer |

At finite cutoff use BA93's actual mu_s proportional to
exp(s A) mu_0, 0<=s<=beta, with fixed literal marks, full original
spatial score A and original normalization. In TG177 notation
W_k=E_s[W|Q_k], A_k=E_s[A|Q_k], u_k=W_k-W_(k-1),
v_k=A_k-A_(k-1), w_k=W_k-W_0, a_k=A_k-A_0,
c_k=Cov_s(W,A|Q_k). For symmetric signed filter T,

    R(s)=sum_k E_s[u_k^T T u_k],
    R'(s)=sum_k E_s[a_k u_k^T T u_k
                   +2 v_k w_(k-1)^T T u_k]
          +2 E_s[w_L^T T c_L].

Keep both moving marks and every coherent exterior interaction.
BA94 pays the private terms and anchor on the ordered calendar;
the complete remaining signed outer endpoint/integral is the
forward quantity, not an independent pressure or all-cuts gap.
For a deterministic shell subset I, TG177 OS5 already gives the
exact signed endpoint difference Tr T(Gamma_I(beta)-Gamma_I(0)).
This removes a needless absolute derivative sum, but does not
bound the surviving marked core relative to D_j.

### Exact work packages inside L5 (not extra theorems)

L5.a: literal same-source complete marked reduction and combined
error o(D_j) on the hypothetical witness. Private/anchor and
long rough sectors supplied at their scopes as above. If no
replacement is made, keep full original response instead of
introducing a replacement-error theorem. No compulsory toron
chart or RG representation.

L5.b: actual non-Abelian collective neutral retained response
with a strict favourable physical margin, including short/mixed,
untouched, near/contact, cross-cubic and odd-mark terms.
The remaining B2.1a core / B2.1b newly resolved shell /
B2.1c nonlinear response are one signed budget, not three
independently positive quantities. Direct alternative may
bypass this decomposition entirely. This is the unresolved
mathematical difficulty, not a bookkeeping omission.

L5.c: prove uniformity of that combined bound on the admitted
physical clock and ordered limits, with common delta_G per
group and correct word-relative denominator. This is a
quantifier of L5, not an independent second uniformity theorem.
The already-existing backward receiver consumes the result.
No positive strict reserve inferred from finite positivity,
log-small local errors, auxiliary mixing, or summability alone.

## 4. Prune the exploratory max-cut

| Recent reported open item | Correct disposition |
| --- | --- |
| TG185/P.84 quantitative score correspondence | Optional specific smooth-chart route; SH1–6 partial, not mandatory |
| Retained predictor discrepancy | Sub-budget of the same optional route; cannot assume Q subset orbit |
| Geometric divergence discrepancy | Same optional route; action gauge cancellation does not pay its Jacobian |
| Original smooth-shell affinity inventory | Alternative statistical payment for sign reaction; not required in addition to a score bound |
| Global transverse chart and excluded-region payment | Required only when replacing the full original integral by that chart |
| Uniform connected good-shell sum / collective nonconstant modes / renormalized radial and kinetic control | Mechanism-specific pieces of the one retained physical response; no separate compulsory global determinant/rotor/RG theorem |
| Independent strict margin | The missing positivity in L5 itself, not an additional gate after L5 |
| B2/L5 physical attenuation | ONE active selected dynamical theorem |

Keep all actual partial proofs. Do not promote them beyond their
admitted scopes. Use TG170 massless singlet, TG177 slow positive
transfer, Maxwell signed filter and SH4 nonnested/normalization
controls to reject proposed shortcuts, not as counterexamples to
actual Wilson mass gap. The B2 ledger grew because an exploratory
route was recursively expanded; the actual selected cut did not
grow. No percentage or time-to-proof estimate follows from the
number of rows.

## 5. Phase plan and exact deliverables

| Phase | Exit deliverable | Current disposition |
| --- | --- | --- |
| A0.1 source freeze/applicability | Pinned reviewed same-family group/global form, Haar/Wilson/RP, beta trajectory, fixed physical clock, ordered limits, source/semantic admission | OPEN full applicability; reviewed scalar source scope retained |
| B1 source/mark geometry | Literal H/H*, calibrated dense fixed smears, both arcs and reference caps on admitted calendar | SUPPLIED at 12 Dec/TG94/BA91–94 direct-source scope, conditional on A0.1; verify actual instantiation, do not rederive wholesale |
| B2 research | One actual L5-relative or sufficient alternative proof body, constants/quantifiers, complete source and signed error inventory | ACTIVE OPEN, highest priority |
| B3 same-H spectral synthesis | Apply SY2–3/P.85/TG143 and dense-word/phase/full-vacuum receiver to obtain common physical threshold | Conditional adapters SUPPLIED at audited direct scope; blocked by L5 and actual actor |
| A0.2/C1 same-witness existence/fields | Actual joint renormalized local-field distributions, continuum/OS and AF/OPE/metric/Ward/anomaly/nontriviality at requested scope | OPEN full correspondence; native/published alternatives only for unmet required premises |
| G1 coverage | Actual required compact simple G/global forms and per-G constants for A/B/C | OPEN; group-generic private proof supplied, defining SU2 fast-chart result not all groups |
| H04–06 semantic synthesis | Instantiate actual mathematical and formal predicates on one actor | Conditional existing consumers; not independent new dynamics |
| V01–03 verification | Full analytical proof and provenance, pinned transitive trust/axiom audit, local Agda/Lean kernel replay, regression including negative controls | OPEN; finite JS/Python receipts not formal acceptance |
| V04 independent release | Independent mathematical review/publication and Clay governance | OPEN separately; no promotion from repo status |

B2 execution focus now: (1) freeze literal witness and signed
TG177 outer endpoint/BC5 denominator; (2) attack the combined
retained response directly, reusing existing exact identities
and only those local estimates that pay that response;
(3) produce explicit positive per-G reserve and ordered-limit
proof OR one sufficient alternative; (4) test countercontrols
and exact finite identities, and replay available formal kernels
locally; (5) update the analytical owner and canonical ledger
with proof-body/constant/clock evidence. No CI, no new auxiliary
criterion without a demonstrated contribution to the selected
cut. Source and field audit may proceed separately; A/C are not
automatically paid by L5.

## 6. Acceptance gates and historical inventory

Retain OG5's all-60 row crosswalk exactly: S01–07; R01–09;
B01–05; E01–12; C01–09; H01–06; V01–04; P01–03;
N01–03; Q01–02. B01–03 jointly one L5; B04–05 scoped
adapters. R/P/N and Q alternatives conditional on route choice;
if actual A/C premise needs one, pay that premise, not every
historical route in parallel. No change to row identities,
original provenance or false flags. This audit makes no new
proof claim. Testing here is ledger consistency and exact
source readback, not continuous integration or kernel replay.

## 7. 15 December — AS1–7 direct signed restoration tranche

[Analytical owner](../physics/YMClayP408TemporalAnchorShell20261215.md), entry e04d540e; proof through f85f022b. In the literal temporal-only law, condition all raw temporal links, keep their true marginal and closing twists. For deterministic complete spatial-history filtrations, two separated windows are uniformly comparable to independent Haar-start convolution windows; signed projected cross-covariances and every fixed labeled score derivative at s=0 are superpolynomial. Quantitatively the entire finite Taylor polynomial through floor(a^-gamma), any fixed 0<gamma<1/2, is mesh-first zero even when evaluated at beta. TG177's signed anchor of any deterministic shell subset on this compatible filtration is paid without separately charging its positive and negative Grams. Exact high-order integral remainder retains the entire interacting endpoint. Do not infer analyticity through isotropy, or that arbitrary augmented grids satisfy BA93; this is a scoped L5.a payment and limitation of perturbative approaches, not a new compulsory criterion. No strict physical margin obtained. L5.b/c and sole selected dynamical theorem B2/L5 remain OPEN. Existing BA91–94/TG95/TG177/TG143 and OG5 scopes retained. 4083 exact finite assertions executed; checker blobs 8040b08669f632ff6779c0160e1b87e46eeb03a2 and 908244639c06add5f2ed2e4012cb0ff08c452f7d read back byte-identical; AS7 is analytical, not separately numerically tested. Lean scalar source only; no kernel, CI, master mutation or independent acceptance. Both Clay flags false.

## 8. 15 December — STS1–6 strong-path conditional spatial-score transport

[Analytical owner](../physics/YMClayP408StrongSpatialScoreTransport20261215.md), entry 24198a93, proof 47903156. Direct original SU(2) restoration on s in [beta/2,beta] and a deterministic nonincident spatial-link inventory: exact axial centered-tail Stein kernel and angular sphere-rotation transport including small-staple fibres, no assumed local favourable sign. Actual all-set staple moments give annealed local mobility ||V_e||_p=O(beta^-3/2) and conditional score variance O(beta^-2), with deterministic coefficient-l2 product-color envelope. Exact retained score A_Q=A_notC+sum w_e dot n_e-6|C|/(4s+2beta)+sum R_e, ||R_e||_p=O(beta^-2); deterministic vacuum term cancels, actual collective covariance and both moving marks retained. STS6 supplies full signed restoration derivative on literal disjoint selected mark dependencies. These are scoped local/source payments within L5.a, not a uniform extensive physical comparison, no arbitrary BA93 grid identification, and no new compulsory gate. The actual joint retained signed margin relative to D_j remains OPEN; L5.b/c and sole selected B2/L5 unchanged. SU(2) scope, not group coverage. 2560 exact integer tangent checks and 7980 floating radial quadrature checks in available JS runtime; maximum integrated identity residual 2.88e-10, non-certified numerics, no continuous full-Wilson integration. Executed checker afa6a13d495773617533e40ac4035bf5fd04f599 byte-identical readback. Lean scalar source 828305bd, kernel unchecked. No CI/master mutation/independent acceptance; both Clay flags false.

## 9. 15 December — CS1–6 coherent quantum shape cancellation

[Analytical owner](../physics/YMClayP408CoherentStapleShape20261215.md), entry 4fc70233, proof 06b0c5ee, exact-byte verification 42babb0d. BA93 strong-path moments and TG39 complete signed moving-mark response already supplied; no replacement of them. In exact SU(2) nonincident link conditional law split bare spatial derivative into common-scale L=s∂s+beta∂beta and fixed total-strength shape X=∂s-(4/B)L, B=4s+2beta. Common-scale local transport is axial; shape axial Lp mobility O(beta^-5/2), transverse O(beta^-3/2). Actual 15 staple-pair dispersion D_e=B²-t² gives regularized degree-zero Psi=ell(t²/B²). After exact aligned vacuum subtraction the quantum score Q_s=-(3/2)∂sPsi+epsilon_s, ||epsilon_s||_p=O(beta^-3); temporal counterpart same. L Psi=0 pointwise; complete leading quantum covariance cancels in common-scale response. At isotropy fixed link direction the three transverse time-axis choices have signed pair coefficients (-4,2,2) or (-1,-1,2), with exact zero sum; both signs occur on coherent actual frozen arrays. Fixed physical time direction does not inherit scalar cancellation. Combined signed W covariance and both moving marks retained; no independent remainder summation or identification with BA93's retained grid. This is a scoped source-side advance; actual fixed-direction extensive signed physical margin L5.b/c remains OPEN. No new mandatory gate or separate proof route. 6043 exact local Python/SymPy assertions PASS twice; final executed and fetched Git blob ebd6f6f5c203742e337a95ae806602bf85652915 match. Visual SVG rendered/inspected, blob d7c2826d147955659cbedea79fe853e1cb50534c matches. Lean exact scalar algebra source 400ec94a, kernel unchecked; no CI, master change or independent acceptance. Both Clay flags false; SU(2) scope only. Standards guidance used for traceability and readable visual surface, no conformance audit or certification.

## 10. 15 December — CA1–6 complete retained score absorption and actual-source signed obstruction

[Analytical owner](../physics/YMClayP408CollectiveShapeAbsorption20261215.md), entry 3d21e1be, proof dbfa0b8c. Actual strong-path SU(2) singleton/independent-colour classical strength deficit d=B-t=s d_s+beta d_t, both partial deficits nonnegative. Exact generated action F=log Z(B)-log Z(t)=m(B)d-J, J>=0. On t>=beta, J<=C beta^-2 d²; exact complete retained score deficit U+m(B) sum d_s+4m'(B) sum d+sum e, |e_e|<=C beta^-3 d_e² with annealed local bad-event payment. Fixed-B shape response absorbs into the SAME multiplier m(B) times classical shape plus energy-relative residual; no separate leading quantum bill. CA6 retains the complete signed covariance and both moving marks. CA7 proves on the actual positive singleton Wilson retained marginal that a bounded smooth gauge-invariant test can annihilate all classical score covariances while having strictly nonzero generated covariance, including coherent arrays near alignment. This blocks a universal local-to-signed comparison; not a physical BC5 slow-witness counterexample. No claim of actual witness-relative error or margin: L5.b/c OPEN, one selected B2/L5 dynamical theorem, no new gate. Master/#1536/#1557/#1444 targeted audit and current public criterion/compactification abstract checks do not supply the missing premise. Exact local Python/SymPy 4112 assertions PASS, final committed/executed blob c37a4339e3395b38594eee0bca56a0ba2e6cd7d2; initial Jacobian typo caught/corrected. Finite projection controls not Wilson equilibrium. Lean scalar source 78916f54 unchecked. Both Clay flags false, no CI/master mutation or independent acceptance.

## 11. 15 December — PM1–6 actual physical marked score and displaced-cut pressure envelope

[Analytical owner](../physics/YMClayP408PhysicalMarkedScore20261215.md), entry fefdb154, proof fb56383d. Stop local staple refinements and arbitrary W comparison. On the literal BC5 half-bridge marked vector X_l at displaced cuts, X_-b/2-X_b/2=Y and <X_l,X_-l>=D exactly. Relative displacement ||X_l-X||/sqrt(D)<=2|l|/b sqrt(E/D) for |l|<=b/2. On the actual full periodic raw score product, shifting both cuts while leaving literal marks fixed inserts the complete original spatial-slice score B=A-psi_N' as d_(s_l)D=Re<X_l,B X_-l>, with the analogous E on its actual pad guard; no moving mark discarded. Relative cut-score variation uses actual ||B X_l||/sqrt(D), not raw mark sup. Exact thermal pressure sandwich for z=T^(1/2)z^sharp: ||Bz||²<=((exp(c_+)+exp(c_-))||z^sharp||²-2||z||²)/h² with c_±=psi_N(s±h)-psi_N(s)∓h psi_N', T=K exp(-psi_N), same N and Z. No unbounded inverse on arbitrary states. TB2 folded tail pays every fixed physical displacement on slow witnesses at its admitted scope; no growing-period shift or all-s restoration inference. Separate finite-volume Perron compressed-score bound removes m4 from a finite-difference eigenbranch drift estimate, not a thermal band substitution. These are bounds on the actual physical marked response and complete original slice score. Physical-scale uniformity of the pressure/shortened-pad budget and favorable sign of complete interacting response NOT established; L5.b/c OPEN, no added compulsory gate. 1515 exact local Python/SymPy assertions PASS; executed/committed blob 8181d002b7e86a8095ad287438b9d56b2f0d271f; initial nonpositive finite fixture repaired. Lean scalar source a6883f60 unchecked. No CI, master mutation or independent acceptance; both Clay flags false.


## 12. 15 December — PM7–9 even marked response and restoration barrier

Extend the existing [PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md)
at entry 3724c7fa, no new compulsory theorem. Exact even/odd
pairing for the complete original marked slice score: q_l-q_0 =
2 Re<U,Bx>+<U,BU>-<V,BV>, with V=-Y/(2 sqrt(D)) at half
cell. TB2 already pays the full second folded f-moment using
2 v^(j-2) F_*/D, hence the even amplitude is quadratic at
bounded score on the admitted late witness. The physical full
score-weighted bound remains unpaid; no sign inferred. A positive
two-state PM3 restoration with fixed literal mark, score O(a),
uniform shortened moments and gapped anchor ends with arbitrarily
small positive visible physical gap as an independent parameter
varies; uniform pressure alone cannot force the favourable sign.
This is not a compact-simple Wilson counterexample. 2040 exact
rational assertions executed, checker blob
930a0d1ee8970fd73244ee1f920ced60889c236d. Lean scalar source
written, kernel unchecked. No CI/master mutation, continuous
Wilson integration or independent acceptance. B2/L5 sole
selected dynamical producer remains OPEN, both Clay flags false.


## 13. 15 December — RP7–9 collective centre-surface exchange

[Extend the rooted source owner](../physics/YMClayP408RootedChartPayment20261215.md)
at 8d4797b5. On the actual original conditional G/Z(G) link
field, use two centre lifts and exchange entire exact connected
plaquette disagreement components. The support is a closed
cubical two-cochain; components smaller than shortest torus
side are exact, and no small component can meet both separated
mark filling inventories. Both replica Wilson weights and full
score sum are invariant. BA65/93 gives a superpolynomial
exceptional probability on sqrt(beta)<=s<=beta by original
marginal Cauchy and cube adjacency counting. For separated
contractible-loop marks this pays the complete centre-private
covariance and its strong-path derivative o(D_j) on the admitted
ordered slow calendar, including both conditional score
normalizations. No sign-independence, winding-mark coverage,
weak-s extension or identification of this quotient with the
existing retained grid. General finite-centre argument analytical;
SU2 finite cochain tests 13,803 exact assertions, executed
checker blob 3e6497bb13cdff3adde2f18b51a8055c2eda20b9.
Retain the full original interacting quotient and both moving
marks; continuous neutral signed response and B2/L5 remain
OPEN. Both Clay flags false; scalar Lean source unchecked,
no continuous integration, CI/master mutation or independent
acceptance.


## 14. 15 December — PM10–12 complete directional nonlinear stress

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md)
extended at a6461483, reuse P.46 rather than new staple theory.
Literal direction-compensated Ward weights u(t)/(2B_e+3) on spatial
links and -(u(t)+u(t+1))/(2(2B_e+3)) on temporal links cancel all
temporal linear deficits in the FULL nonlinear star expression
X_e²+2P_e on arbitrary s>0. Actual pointwise 0<=
(X_e²+2P_e)/(2B_e+3)<=X_e, with uniform fixed moments on admitted
strong path. Complete original spatial score pairing =
-[Cov(W,K_u)+E Delta_w W]/(4s). In same-representation same-length
separated spatial loop scope, homogeneous Casimir contact cancels
from d_s(E/D), giving exact -Cov(W_E-(E/D)W_D,K_1)/(4sD).
Blank-slice contact also vanishes on actual guard. No differentiation
of a merely measurable localized quotient mark. Full nonlinear
continuous interaction retained; no sign or uniform physical
margin inferred from the per-row bound. L5.b/c OPEN, one selected
dynamical theorem B2/L5, no new mandatory gate or route. Final
exact checker 40,000 rational assertions and 145 floating field
checks PASS, blob 3d7bea80731b881ead800d18a43684d76d85aa3f.
Actual continuous SU2 16x4^3 signed correlator and 12x4^3
conditional reflected bridge diagnostics at beta=s=2.4 did NOT
resolve D; preserve failure and do not report ratios or infer
equilibrium/mixing. Existing scalar Lean source kernel unchecked.
No CI/master mutation or independent acceptance; both Clay
flags false.


## 15. 15 December — PM13 exact conditional original-midpoint evaluation

Continue [PM10–13](../physics/YMClayP408PhysicalMarkedScore20261215.md)
at d9c7c71e. Reuse one literal independent spatial link colour:
separated slice products factor conditionally, retain both
moving marks and complete conditioned score. Exact fundamental
and adjoint Bessel moments include the transverse derivative
and zero-staple limit. The six-colour average has a rigorous
equilibrium variance upper bound for the raw signed product,
not for mixing/ratio. Correct PM12 direct lag-five proxy to
actual periodic midpoint (original bridge was midpoint).
206 floating continuous quadrature/field checks PASS; exact
executed source blob 7cfa3ca36f95c1e9f83b61faaec9689d9a43176e.
Actual 12x4^3 finite diagnostic at beta=s=2.4 remains noise
dominated; no signed physical margin inferred. No additional
mandatory gate; B2/L5 OPEN, both Clay flags false. Scalar
Lean source unchecked; no CI/master mutation/independent
acceptance.


## 16. 15 December — PM14–15 nonlinear stress on the original regularized crossing

[Extend PM10–13](../physics/YMClayP408PhysicalMarkedScore20261215.md)
at 970bf725 (928 commits, mergeable on entry). PM11's exact homogeneous
Casimir cancellation for E/D does not cancel the fixed epsilon contact
in the actual SC1 receiver (E+epsilon)/(M+epsilon), M=D+E/4.
Use epsilon'=h(s)epsilon, h=C_R ell/[2s(8s+4beta+3)], with the SAME
endpoint epsilon_beta=D_beta/16. The exact signed derivative is
(log R)'=-Cov(W_E-R W_M,K_1)/[4s(E+epsilon_s)].
For admitted fixed-length homogeneous microscopic SU2 loop marks
and beta comparable to log(1/a), cut off at s_min=a^k0; epsilon_s
stays comparable to epsilon_beta, BA94 plus raw polynomial score
bound restores R_smin->1, no division by intermediate D_s.
Apply existing SC1–9 four-slot compression to the full centered
nonlinear stress with literal finite-stencil guards. Error remains
superpolynomial on the original SC7 calendar, including 1/s and
inverse regularizer. A slow endpoint below 13/60 forces the
combined retained signed stress integral log 2+o_mesh(1) on the
existing last passage; its strict upper exclusion remains OPEN.
This is a scoped compatibility repair, not a new mandatory
criterion or claim that this mark class is dense. Growing-length
or nonhomogeneous words retain their original routes; no inference
from intermediate crossings alone. Direct isotropic TB3/P.408
remains sufficient. 4683 exact local Python/SymPy assertions PASS,
executed blob 3fb3baed71e6099b05892edaed93d09c8c96794f; no new
continuous sampling. Scalar Lean source unchecked. B2/L5 sole
selected dynamical theorem OPEN, both Clay flags false.


## 17. 15 December — PM16 full interacting block-column interval

[Extend the same physical marked-score owner](../physics/YMClayP408PhysicalMarkedScore20261215.md)
at 2b7f181d (929 commits, mergeable on entry).
Reuse the 9 December original column.full.1–4 comparison and
holonomy.1, not an auxiliary Hamiltonian. Exact defining SU2
temporal character eigenvalues lambda_n=I_(n+1)/I_1, Haar Ward
bound lambda_1<=2beta/(2beta+3), classical Bessel Turan inequality,
m=ceil(2beta+3) give ||k_beta^{*m}-1||inf<1/4. Arbitrary actual
exterior spatial weights on an m-block have kernel ratio at most
(5/3)exp(8sm)<3 for s<=s_*=1/(256m). Uniform future-message
contraction 1/2, forward/reverse simultaneous bridge couplings
and literal spatial incidence yield full weighted row budget
q<=108/256<1/2 for gamma=log(4/3)/m. With pins, full conditional
covariance <=18 B_F B_G |S_F|exp(-gamma d). Holonomy.1 cancels
the common frozen temporal mean under the original translated
gauge-invariant signed placement filters. Both complete BC5
moments superpolynomial on the fixed-period mesh-first calendar
throughout [0,s_*]. Hence PM14–15 guarded regularized R_s stays
1+o_mesh(1) on [s_min,s_*], and its signed stress integral there
is o_mesh(1). Any last crossing lies wholly in (s_*,beta].
Improves the prior exponentially small spatial window to O(1/beta)
without replacing original temporal or spatial interactions.
No inference at isotropy: strict collective stress on the
remaining interval and per-G physical margin remain OPEN.
No additional compulsory gate. 49,926 local exact arithmetic
and finite-kernel checks PASS, executed blob
bccad372b1cf3059ff1a97b4fdbdab1e83c8ea66. Scalar Lean unchecked;
no CI/master mutation, new continuous simulation, or independent
acceptance. Both Clay flags false.


### PM17–18 supplement (15 December, entry 2ac05635)

The existing [PM17–18 owner](../physics/YMClayP408PhysicalMarkedScore20261215.md)
extends the original signed Ward route to faithful reducible unitary
representations using exact full normal/Casimir stress, and cancels
moving mark contacts on finite Peter–Weyl spans via terminal-value
transport. No independent star carrier or new compulsory gate.
The original literal endpoint is unchanged. Backwards transport
requires the stated separated support, positivity and polynomial
cap guards; general growing calibrated words are not promoted.
915 local exact algebra assertions passed; scalar Lean source
written, kernel unchecked. The surviving signed collective
physical margin and its uniformity remain L5.b/c OPEN. Both
Clay flags false; no change to separate A/C or acceptance scopes.


### PM19–21 (entry 02b3a862)

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md):
all-group original interacting weak-spatial interval via heat
minorization of the actual Wilson convolution; reverse PM18
transport begins at its proved endpoint s_*, allowing spatial
Casimir budget O(beta^2/log beta) with polynomial component caps
and original support guards. Explicit original SU2 frozen
exterior proves worst-case column influence near one per
opposite neighbour at isotropy. Do not require worst-boundary
contraction there: annealed witness-relative collective
exclusion is the actual B2/L5.b/c target. No dense-word
promotion, no new compulsory gate. 1624 exact local checks
PASS, scalar Lean source unchecked. Both Clay flags false.


### PM22–24: regular angular response (entry 8eee03b0)

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md)
now gives the exact aligned SU2 conditional-column rotation Ward
identity, reversible stochastic angular susceptibility with all
temporal interactions retained, and nonflat regular helical
fixed directions of the nonlinear conditional mean-direction
map. PM21's rare-exterior obstruction is not the only barrier:
regular mean-direction transport alone also cannot establish
a common physical margin. No physical slow vector identified,
no new compulsory row, and no bound on the remaining signed
stress integral. L5.b/c remain OPEN. 2175 exact local tests
PASS, blob 5fc12e6a778c238df5bffd87193a54f592a4f119,
scalar Lean source unchecked. Both Clay flags false.


### PM25–27: actual coherent angular escape payment (entry c0e7cc27)

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md):
conditional original parallel-link layer is a coupled S3 spin
graph with frozen SO(4) connections and all original faces.
Coherent plane rotations give an exact quadratic-trigonometric
action gain. Haar change of variables and a 17-coordinate
covering bound give a uniform original-law superpolynomial
screen for gain >a^(-1/2), on the fixed-physical mesh-first
calendar; the PM23 macroscopic helix lies in this screen
throughout the PM19 strong remainder. PM27 pays the screened
part of the literal signed PM18 integral relative to its
original positive D_beta denominator, after Ward cancellation.
The complement's complete centered stress integral still
equals log2+o_mesh(1); no strict upper reserve on it proved.
This is partial actual signed L5.b payment, not a new gate,
uniform mass gap, or all-group/dense-word promotion.
59,821 exact local assertions PASS, blob
5dec4b48d21b7939ef0c664260515c420b66fdef.
Lean scalar source unchecked. L5.b/c OPEN, both Clay flags false.


### PM28–30: exact paired-layer signed orbit integration (entry 18a041c1)

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md):
rotate paired Stiefel frames of TWO independent complete original
histories (including different frozen exteriors), with reference
Haar preserved. The full pair Wilson action has exactly second
angular harmonic. Conditional angular integration of
(W_1-W_2)(K_1-K_2)/2 gives the complete original covariance,
cancelling sine and odd cosine terms before estimating anything.
The surviving even cosine coefficients have exact Bessel
multipliers and an explicit peak-correction bound.
PM27 screen remains paid by L1 contraction; no normalization
or differentiation of its complement. This is exact signed
partial integration, not strict exclusion: the orbit-invariant
peak response and signed even coefficient sum remain uncontrolled
relative to the physical denominator. L5.b/c OPEN, both Clay
flags false; defining SU2 and existing finite-span guards only.
59,023 exact local checks and 280 floating diagnostics PASS,
checker blob 2a6b0552ca55b662500bd980068c2bc91783d727.
Scalar Lean source unchecked. No new compulsory row.


### PM31–33: Drell–Yan TRBD exact stress consumer (entry cb94e7f2)

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md):
the full SU2 compensated pair stress has exactly the five-mode
angular support (at most four nonconstant modes), including
all exterior stars. The existing DrellYanRatioCancellationBoundaryExact,
DrellYanStrictLogLinearSubspaceReceipt and
CoarseObservableFactorisationBidiExact motivate retaining only
the original Gibbs-weighted consumer moments, not importing
collider phenomenology. Exact two-block covariance Gram,
conditional projection and signed peak jet budget derived.
The physical integral now retains the invariant product plus
four weighted moments. Their strict integrated upper reserve
is not proved; the invariant part cannot be deleted.
146216 exact assertions and 153 floating diagnostics PASS,
executed checker blob b700a38769ba543454d4497da3bf5fc7386673fa.
Scalar Lean source unchecked; L5.b/c OPEN, both Clay flags false.


### PM34–36: LHC/CMS source-coherent replica affine charge (entry 8e113711)

[Existing PM owner](../physics/YMClayP408PhysicalMarkedScore20261215.md):
CMSCoarseObservableContactBidiExact, photonuclear defect-channel
and LHCb source-coherence donors motivate the signed consumer,
not import experimental proof. On the literal original complete
two-copy Wilson law, unordered raw link pairs have a sign action
with even two-/four-link Walsh interactions. Exact positive
satisfied-constraint expansion and affine F2 row-space selection
sharpen ordinary geometric connectivity. The complete defining
SU2 stress difference has odd supports of size at most seven.
On each actual consistent affine fibre, all non-stress-visible
cosets cancel exactly; the signed coset product evaluates the
whole PM18 covariance including the PM32 invariant part after
recombination. No independent angular/affine projection
commutation asserted. Physical row-space suppression or
weighted signed coset control not proved. 526147 exact local
assertions PASS, executed checker blob
cb687cfb322ce7e137a96984efb7277fc2e982b7.
Lean scalar source unchecked; L5.b/c OPEN; both Clay flags false.


### PM37–39: collider estimate / actual signed affine return

[Analytical owner](../physics/YMClayP408ColliderSignedReturn20261215.md).
Original CMS t43/t44 full covariance replay: frozen reduced chi2
2.1565191176; one-/two-parameter normalization/log-slope diagnostics
2.2302433614/2.3286400146 after parameter deductions; correlated
alternating holdouts, slope fails one direction. Frozen receipt unchanged.
Original Higgs Gram/Hessian conditional comparison: fixed H0 gives
upward D^(-1/3) mass mean, not the earlier post-hoc downward D^(1/3);
the latter requires a D^4 Hessian determinant change in this comparison.
Physical pole residual bracket and measurement-scale target explicit,
no physical Higgs or color gap promotion. PM39 actual partial-affine
quotient groups signed same-class interactions, exact independent
reference and multisite signed return; disjoint net charges cancel in
correction numerator; rank-independent pivotal row probability tanh|J|.
Full PM18 integral retains reference and signed return with exact
normalization; strict physical reserve still open. 2207 local checks
PASS (mixed exact/floating), checker blob
3a8188a8c599ef812a77036e767dddd3d976c104. No kernel/CI.
L5.b/c OPEN; both Clay flags false.


### PM40–42: actual common-action Higgs/radion and Wilson response

[Analytical owner](../physics/YMClayP408CommonSourceHiggsReturn20261215.md).
Original E6 #1106 / #1241 Robin scalar source at its conditional
short physical interval: fixed-mean generated potential
F-e^2|grad W|^2/6, compulsory mean shift, exact leading
Schur tail and actual numerical Ritz pole. Original 10 TeV
scale comparison yields 601.799834 GeV homogeneous and
601.812858 GeV 16-mode Ritz, wrong-direction tiny correction.
Minimal KK Weyl scalar/radion portal derived from SAME bulk
and boundary source, conditional norm ~4.94e-8 GeV^2,
insufficient at fixed diagonal blocks. No parameter retuning,
actual common action, vacuum, metric and physical Higgs pole
remain open. W56/GRQFT exact conditional susceptibility
transfer to actual nonincident Wilson sign colour: complete
stress degree <=2, biased single/pair Gram and exact signed
conditional response; outer product remains. 360 mixed
local checks PASS, executed blob
ec25ea206667a8f5e899779b9bc1d0b231c10548.
No kernel, full physical interval enclosure or continuum
bound. L5.b/c OPEN; both Clay flags false.


### PM43–45: actual scalar threshold / independent boundary curvature / signed dominant pivot

[Analytical owner](../physics/YMClayP408BoundaryMatchingReturn20261215.md).
Actual restricted original heavy zero-mode MS-bar threshold calculated,
including quadratic and quartic coefficients, no scale chosen by data.
The boundary insertion in the original Robin form has a divergent
partial quartic at formal large momentum; full matching and loop
cancellations unproved. An allowed boundary invariant squared about
the original endpoint leaves the entire classical background and
first variation unchanged but changes the Hessian. Thus neither
original orbit nor common GR stress at that background fixes the
physical quartic. UV matching and actual common quantum action open.
PM45 conditional original Wilson dominant-character elimination
retains all signed XOR-shifted interactions and a quantitatively
bounded remainder. Exact conditional covariance and full conditional
comparison on a nonincident dominated colour; physical coverage,
surviving invariant interaction and physical denominator budget open.
10813 local checks PASS, executed blob
f7ef6b8a99c46643fdaf4338faa7f247b092c8e6.
No kernel/CI or complete physical prediction.
L5.b/c OPEN; both Clay flags false.


### PM46–48: SI/source metric and actual gauge-orbit susceptibility

[Analytical owner](../physics/YMClayP408SIGaugeOrbit20261215.md).
Source complex kinetic normalization gives h=sqrt(2Z)vH t,
mW^2=gL^2 h^2/4, lambda_SM=C/Z^2; PM40 comparison Z=1/2.
SI conversion exact, physical kinetic and UV coefficients not supplied.
Partial heavy scale derivatives and Robin quartic divergence through
log order derived (quadratic, linear, log; not full beta function).
Actual flat pure-gauge two-copy star has dominant-character margin
-2beta-8s, robust on a positive gauge-orbit cap; raw dominant-pivot
coverage cannot be inferred from small curvature.
Actual field comparison |h-B R^2/2|<=R sqrt(B C) and independent
gauge orbit Haar chord integration give two-sided B^-3/2 annealed
susceptibility under stated weighted-deficit moment scope, exact
flat-star case. Not uniform exponential suppression, not a physical
relative bound on the signed product; gauge-quotient curvature
response and exterior collective term remain. 434 local checks PASS,
executed blob 8db5c073e8c17a9146f7d7b5d0934de3b1893601.
No physical UV match, kernel/CI or Clay promotion.
L5.b/c OPEN; both Clay flags false.


### PM49–51: original SI geometry / weak Schur / running / signed curvature chord

[Analytical owner](../physics/YMClayP408GeometryChordReturn20261215.md).
Verified original conditional b0 is radius, interval pi*b0, geometric
KK scale 197326980 GeV. Literal source-trace neutral Gram and
finite light Schur pole give conditional rho=1.000193854 at t=.0246.
Illustrative one-loop SM-only running from matched lambda=3 gives
IR .8632075; backward tree proxy .129 gives UV .0581941, no
independent physical match. PM51 exact common flat stress template
cancels on the two-copy single-link exchange including all 19
affected original stars. Remaining K1 bounded by R times
sum sqrt(2 B_f X_f), exact zero on fully flat touched stars.
Joint gauge-averaged F1 K1 susceptibility bounded by
2 sqrt(228) L_e sqrt(H_e) M_2(C) B^-2; actual coefficient
cost sqrt(B), not coupling-independent B^-5/2.
No witness-relative L_e or exterior term estimate, no anisotropic
moment extension. 1745 local checks PASS, executed checker blob
8ddbc5896e0c0c34deea4d33a441a9b5ab57ac8b.
No complete physical matching, kernel or CI. L5.b/c OPEN.
Both Clay flags false.

## Single-producer BIDI surface — 17 December 2026

The Route-S visual has been normalized to the actual P.408/P.33 boundary in
[`scripts/ym_route_s_bidi.svg`](../../scripts/ym_route_s_bidi.svg), generated by
[`scripts/render_ym_route_s_bidi.svg.py`](../../scripts/render_ym_route_s_bidi.svg.py).
The shared middle is paid; the remaining work is one cutoff-indexed
original-Wilson source producer carrying, on the same state, marks,
normalization, and group family:

1. complete endpoint/interior Wilson insertion to selected physical tangent;
2. P.33/Hodge physical field and Hessian floor;
3. Fisher/Hessian response equal to the literal Wilson Gram response; and
4. the signed relative reserve
   `gross · (M + epsilon) - residual <= m^T C^dagger m`.

This is a scope normalization, not a new conditional wrapper. The finite
source/operator and BIDI compositions are regression-tested, while the
cutoff-uniform source producer remains uninhabited and both Clay flags remain
false.

### Route-S analytic min-cut — 17 December 2026

The terminal three-gate audit is recorded in
[`scripts/check_ym_three_analytic_gates.py`](../../scripts/check_ym_three_analytic_gates.py).
It checks the exact forward/middle/backward reduction without promoting any
physical input:

1. **Forward:** `OriginalRealCMP116PhysicalSelection` and its full-Wilson
   small/large-field refinement must provide cutoff-uniform localization in
   physical units for the actual original Wilson covariance.
2. **Middle:** `NativeWilsonThermodynamicInputs` must provide finite-volume,
   thermodynamic, continuum, and diagonal tails on that same literal Wilson
   family and normalization.
3. **Backward:** `OSIndexedContinuumCovarianceSpectrum` must identify the R281
   covariance carrier with the spectrum of the actual reconstructed
   Hamiltonian.

The existing BIDI middle already accepts these three faces and enforces the
tail-witness equality. The remaining work is therefore to inhabit the
existing analytic fields on one indexed family; another adapter or a weaker
proposition-shaped substitute is not progress. The regression is structural
only and must not be reported as an analytic proof.

The core-H5 route now has a direct backward consumer in
`YangMillsClayCMP119CorePhysicalH5Exact.agda`:
`coreGroupPhysicalMassGapCertificate` feeds each group’s existing
`coreSameOSH3` record into `H3Core.physicalCoreMassGapCertificate`, and the
companion equality keeps the resulting gap equal to the same H2 transfer
energy. This removes a genuine consumer mismatch; it does not construct the
core H5 package or discharge its forward localization/tail inputs.

The same core module now also exposes
`coreH5PhysicalPackageBidiMiddle`. It is a definitional projection through
`coreH5AsLegacy` into the existing same-H BIDI middle, preserving the exact
per-group Wilson carrier and all conditional physical witnesses. This closes
the core-H5-to-terminal consumer junction; it is not a new analytic producer
and does not promote any of the three gates.

## Operator-owner search — 17 December 2026

The CMP116 and selected-tangent owners were searched as candidate sources for
the missing physical map. The finite operator chain is already owned:

`source tangent -> substituted physical tangent -> original plaquette insertion
-> covariant curl -> physical P.33 Hessian -> finite P.408 Gram`.

`BalabanCMP116SharedFirstVariationCoordinateRound256Exact.agda` explicitly
stops before identifying a physical tangent with a CMP116 source coordinate;
`BalabanCMP116SelectedJCommonDomainRound327Exact.agda` records that same-object
identification as debt. The selected-background curl instantiation and
`BalabanP408SU2ConditionalFisherHessianExact.agda` pay only the finite
physical insertion/Fisher-to-Hessian identities. The original varying-cutoff
Wilson owner pays the finite transfer derivative, including both endpoints,
all interior insertions, moving marks, and the actual normalization, but does
not identify that response with the P.408 feature operator.

The P.49 opposite-edge Ward frame is a genuine additional result: its signed
conditional contact covariance is uniformly comparable to the incident
plaquette coefficient norm on the admitted finite periodic law. Its own
terminal statement leaves the coherent latent response, selected-family
visibility, and continuum/noncollapse margin open. Therefore it cannot be
used as the missing transfer-to-curl square without a new same-object
factorisation theorem. No sound constructor was found in this audit; the
remaining P0 weld is still the original-Wilson response-to-P.408 Gram
identification together with the relative `M+epsilon` reserve.

Exact verification: `scripts/check_ym_signed_plaquette_ward.py` (31,276
assertions), `scripts/check_ym_cmp116_operator_owner_audit.py`,
`scripts/check_ym_p408_original_source_owner_audit.py`,
`scripts/check_ym_p408_terminal_bidi_target.py`, and
`scripts/check_ym_p408_original_wilson_p0_source.py` all pass. These checks
are finite/source-level evidence only; both Clay flags remain false.


### PM52–54: original cubic matching and reflected signed physical return

[Analytical owner](../physics/YMClayP408ReflectedChordBidi20261215.md).
Original cubic coefficients 2,8 and heavy squares 8 give tree
subtraction -17/4 already paid in relaxed C=.75; no double
count. Euclidean composite-channel derivative kernel and
induced kinetic return; partial unretuned natural-scale
one-loop potential strictly increasing in t^2 on the branch,
so quantum vacuum and boundary matching must be solved together.
Correct leading neutral rho coefficient 8/25.
PM53 actual reflected half-local sign response equals
<f,J_I> in original physical endpoint norm, after integrating
opposite halves and assembling signed returns. Whole half-local
covariance pairs f against conditional mark-score covariance
plus centered exterior score times f. Cut collar, overlap and
full signed collective response retained. Relative norm bounds
remain unproved; no positive backward slow-band reserve
assumed. PM54 fixed positive transfer with growing pads refutes
raw Lipschitz-to-D bound as a consequence of bridge norm alone.
668 local exact/numerical checks PASS, executed blob
32e17659b898504800e72f50211c488ea4eb9a68.
No continuous Wilson integration, kernel, CI or full physical
matching. L5.b/c OPEN; both Clay flags false.


### PM55–57: complete cut Ward return / prefix acquisition / coupled scalar inverse

[Analytical owner](../physics/YMClayP408CutWardReturn20261215.md).
Actual cut spatial stars have one temporal staple on each half;
split half spatial score and common B, mixed tangent term -2 S+ dot S-.
Exact original Haar Ward integration cancels the mixed quadratic
return together with half score Laplacians for cut-independent marks:
Cov(W,Q/(2B+3))=Cov(W,X). Sum cut incidence gives linear spatial
and adjacent temporal plaquette score, not zero; all half-local
collective terms and actual normalization retained. Correlated
full-prefix sign martingale acquisition exactly avoids overlaps
using suffix-integrated odds and signed increments, not raw hybrid
paths. Clearance gives exact transport but no automatic relative
contraction; any beta^-p, p>0 would pay a common relative
last-passage coefficient, still open. Partial scalar inverse
Taylor target deltaA=-.50571548498, deltaC=-.73545147125
and distinct local-curvature target; neither is independent
physical matching. 1618 local checks PASS, executed blob
469a8af74cd6b7e46af044a2f64f21e566c02f33.
No full Wilson equilibrium, physical UV match or kernel/CI.
L5.b/c OPEN; both Clay flags false.


### PM58–60: temporal relative pressure / same-cut prefix weld / heavy vector source

[Analytical owner](../physics/YMClayP408TemporalPressureGaugeReturn20261215.md).
Actual SU2 log-beta electric Bessel score and polar relative transfer
give temporal PM4 pressure envelope on literal padded marked kernels.
Exact central-cut spatial plus adjacent temporal insertion; sign and
normalized 2B+3 accounting corrected. Full spatial multiplication norm
volume extensive and relative electric score unbounded; no generic
small full-space operator norm. Same-cut paired conditional martingale
replaces conditional covariance inside full half response, not added
again; factor 1/2 and exterior retained once. Original parity-even
heavy vector mass jets and partial Landau MS-bar threshold computed:
illustrative A=+.00463125, C=-.00347921, insufficient; actual fermion
mass/Yukawa and independent UV matching unpaid. 932 local checks PASS,
executed blob 6102e8687ee80cb921992b66580fc544d2791d9b.
Physical relative pressure and complete signed collective response
remain open; no new mandatory gate. L5.b/c OPEN, both Clay flags false.
No kernel, CI, physical UV or continuous Wilson qualification.


### PM61–63: joint cut pressure / signed spectral response / literal cubic matching

[Analytical owner](../physics/YMClayP408JointCutCubicReturn20261215.md).
Original central pad lengths and combined pressure envelope explicit;
coherent one-cut variation of spatial weight and both temporal
slabs gives exact derivative and joint finite-step pressure bound.
Signed velocity/acceleration reduced densities and exact squared
spectral-width/double-commutator/regularizer decomposition on
actual padded domains. No uniform relative pressure or sign claim;
full half-local/exterior return retained once. Updated partial
scalar+vector inverse A=-.51034673624,C=-.73197225697.
Literal first-Tits cubic Hessian rank-two characteristic factors
and conditional single-cubic heavy spectrum. At same MS-bar
matching scale, affine heavy Hermitian mass squares below scale
give nonnegative fermion quartic even for noncommuting matrices;
nonaffine Yukawa countercontrol retained. Actual physical 5D
fermion masses, source-normalized overlaps and independent
boundary match remain open. 453 local checks PASS, executed
blob 67cbfb5dd86ab2f2276eaaa7b91987dc19d901da.
No full equilibrium, physical UV matching or kernel/CI.
L5.b/c OPEN; both Clay flags false.

## GB9–10: resolvent positivity and actual overlap representation boundary

[Analytical owner](../physics/YMClayP408OverlapResolvent20261215.md).
The positive regularized dual has N_eta=<AX,(S²+eta)^-1 AX>,
P_eta=||Sz_eta||²<=N_eta, and both tend to ||CX||². It is
not an independent lower estimate. Literal TG140 adjoints give
TG141 transported Y and weighted representation Gram; full J
recovery cannot make r large. TG142 already gives exact reflected
attainment at sufficient pads. No new complete-observer programme.
Physical common margin or original OR route remains sole selected
B2/L5 dynamical payment. 1146 exact rational assertions PASS,
executed blob 3b801fe1f9551e08636b5d99730ccefb3648f44f.
Same-F OPE kernel and full physical source scope unchanged.
No continuous Wilson qualification, kernel or CI; both flags false.


## GB11 — isotropic clock audit

[Analytical owner](../physics/YMClayP408IsotropicStripClock20261215.md).
TG142 uses beta_space~exp(-beta_time)/2 and fixed b=2, not
isotropic physical clock. Exact same finite Z2 strip at equal
couplings gives P-Q E/D~t^-4 at tested pads 0,1,2, but an
excited near-degenerate pair survives. No inference from isotropy
alone to a uniform physical margin. Actual late marked far share
or original sufficient P.408 exclusion remains open. D uses pi_ell,
TG142 reflected attainment is not full overlap residual equality.
49 exact assertions PASS, blob 0ae47248cb9cc817f226d33b29953b9ab9844bfe.
No continuum, all-group or kernel/CI qualification. Both flags false.

## GB12 — exact vacuum-pinning scope and simultaneous-pad countercontrol

[Analytical owner](../physics/YMClayP408VacuumPadSelection20261215.md).
One-sided fixed-other-pad Perron selection supplied at fixed cutoff
with explicit relative reference ratio, not uniform ordered-limit
control. Equal growing pads select maximum visible eigenvalue product
(minimum sum of endpoint energies), not necessarily the vacuum.
Four-state strictly positive transfer has a uniform vacuum gap but
collapsing joint-pad relative contrast along a varying near-degenerate
excited pair. Not an original Wilson counterexample. Keep the actual
mesh-first folded P.408 law and same-H vacuum correspondence; no new
mandatory purification, all-pairs floor or observer programme.
1104 exact rational assertions PASS, executed blob
2856b549b47547a9aba1cd8657e42a55a5324d99.
B2/L5 open; both Clay flags false. No kernel, CI or physical gap.


## GB13 — original SU2 signed Q center-column sector

[Analytical owner](../physics/YMClayP408SignedQColumnCentre20261215.md).
On actual 4D periodic Wilson law, time-constant spatial link centre
flips preserve every temporal plaquette. Spatial flux distribution
is on im(delta) with original complete temporal column scores.
Inherited BA93 all-distinct weighted moment pays bad orbits;
on good orbits unique maximizing flux, nonmaximal flux correction
bounded by (1+exp(-sM))^Np-1. Exact normalized original orbit/max
lift comparison pays complete signed Q and its coupling derivative
errors superpolynomially for sqrt(beta)<=s<=beta on fixed-p
mesh-first calendar, with BA91 polynomial marks. Continuous
maximized-column score and complete normalized collective response
retained; no sign/physical rate proved, weak interval not paid.
SU2 only; no compulsory centre programme or new receiver.
9371 exact local assertions PASS, executed blob
5b748053b0f922a7d37ccf0be7790a9bcb0e4665.
No full equilibrium, kernels, CI or physical gap. Both flags false.

## GB14 — optimized centre-sector threshold (optional GB13 refinement)

[GB14 owner](../physics/YMClayP408SignedQColumnCentre20261215.md#gb14--optimized-fixed-threshold-and-single-full-law-acceptance).
Any fixed s0>J_*/theta suffices under inherited BA93 and BA91; exact
full-law acceptance with tied flux correction gives TV<=B0+B1.
Centre error paid on [s0,beta], not the entire weak interval or
continuous collective signed response. Direct endpoint alternative
unchanged. 1091 exact rational assertions PASS, executed blob
695c635db28c43b16fd6c8de1f99cf30d55dcda3. No new gate, kernel,
CI or physical gap. Both flags false.

## GB15 — actual continuous centralizer-column conditional return

[Owner](../physics/YMClayP408ContinuousColumnReturn20261215.md).
SY1 signed mark transforms by centre characters, flat kernel retained.
Original temporal-gauge seam centralizer circles preserve temporal
plaquettes, one nonincident spatial column class has exact Bessel
conditional product and signed derivative. BA93 pays bad amplitudes;
good conditional derivative <=16/(s² M) weighted Fourier degree.
Exterior covariance and calibrated witness-relative signed estimate
remain open. GB14 sufficient alpha corrected as not equal-exponent
optimizer. 296 exact assertions, 252 numerical diagnostics PASS,
blob 18dfda95bfe113f2bfcbaa25e670afcce78cd8bc. No new gate, kernel,
CI or physical gap. Both flags false.

## GB16 — exact angular multiplier and signed-product boundary

[Owner](../physics/YMClayP408AngularMultiplier20261215.md).
Pinned SectionData gives fixed total angular degree, not a numerical
traversal multiplicity or a uniform calibrated coefficient norm.
Exact Bessel ODE proves positive multiplier; corrected second
asymptotic coefficient n²(n²-2)/8. Relative auxiliary Haar phase
L² bound 32 d_Q²/(s² M), exact restored temporal shift and total
charge product rule. Positive multiplier does not imply signed
physical expectation bound; explicit zero-mean control. Complete
conditional plus exterior physical signed payment open, no new gate.
598 exact assertions, 174 numerical diagnostics PASS; executed blob
acae5fa0610e2268315800d0e01ae262300114ef. No kernel, CI or physical
gap. Both flags false.


## GB17 — joint physical score IBP and retained exterior obstruction

[Owner](../physics/YMClayP408GB17JointQuotientResponse20261215.md).
Original conditional physical score decomposes orthogonally;
exact periodic fibre transport and fixed-cutoff full Wilson
weighted Poisson weak identity preserve the complete signed
response. Conditional singleton ANOVA retains the actual product.
A positive-transfer two-state retained spin with arbitrarily
concentrated independent angles and literal SY1 filters has
Q>0, collapsing spectral E/D=1/[m(m-1)], and either response
sign on specified late calendars. Abstract countercontrol, not
Wilson counterexample. No new gate or independent angular work;
actual joint physical signed payment or existing B2/L5 OR
receiver remains open. 480 exact local rational assertions PASS,
checker blob 147b4aae4371117db8be09ccac3495b074c809e4.
No continuum, kernel, CI or physical gap. Both Clay flags false.


### Odd slab response · 16 December 2026

[OSR1–9](../physics/YMClayP408OddSlabResponse20261216.md) · The odd slab estimate retains the interacting exterior and permits arbitrary common imaginary score tilt. The actual isotropic score law admits a central-band reduction, with an exponentially rare anchor region typical at full coupling. This blocks inference from low anchor orders. Next estimate the signed exterior pairing of the OSR9 staple polynomials across both returns. B2/L5 remains the sole selected dynamical theorem. No BC5 margin, kernel check, independent acceptance or change to OG5.


### Marked radial stress · 16 December 2026

[RMS1–11](../physics/YMClayP408RadialMarkedStress20261216.md) · Defining SU(2) at PM16–20 scope admits endpoint high-spin truncation without a separate Casimir ceiling under polynomial component-sum caps. This does not follow from a polynomial cap on the combined observable alone. The local mixed Ward contact including the adjoint cancels in the complete blank curvature. Estimate the separated connected response with the two normalized squares retained. B2/L5 remains the single open dynamical theorem. OG5 unchanged.


### Separated spatial score insertions · 16 December 2026

[SBd1–11](../physics/YMClayP408SeparatedScoreBands20261216.md) · The separated two-score time sum is evaluated for homogeneous restoration. High jumps have an explicit single return and mark contacts, with no assumption on minimum level spacing. SBd11 controls one side of the variance term on stable supports. The signed combination with population acceleration and outside levels remains open. No BC5 lower bound, kernel check or acceptance. OG5 unchanged.


### Sharp polar increment · 16 December 2026

[SP1–8](../physics/YMClayP408SharpPolarIncrement20261216.md) · The defining-SU(2) collective increment now matches P.205 for every spatial coefficient vector at isotropy. The polar skew has the same upper order, with improved weighted contacts. The time sum leaves the homogeneous mode and the normalized low-frequency marked response unpaid. This is partial progress within B2/L5. No change to OG5, group coverage or acceptance.

### Resonant marked population · 16 December 2026

[SP9–10](../physics/YMClayP408SharpPolarIncrement20261216.md#sp9--retain-the-complete-signed-low-frequency-population-jet) · Evaluate the exact commuting endpoint of the remaining SP7 low triangle jointly with the moving marked population and partition regularizer. A coincident Wilson block has signed second jet −2R b² λ^(2p)||[H_P,O_P]||²; its scalar-score irreducible symmetry blocks vanish. The near-pair squared gap-velocity coefficient is ≤−R for 32(cosh d−1)≤R, not a lower bound for full marked curvature. Positive four-point transfer with fixed multiplication mark refutes monotonicity inference, not the Wilson gap. Original GB3 bounded-cost physical test / full near-window signed estimate remains open; B2/L5 sole dynamical payment. 1132 exact local assertions PASS; scalar Lean bodies source-written, no kernel, CI, continuum or all-group qualification. Both Clay flags false.


### Collective polar moments · 16 December 2026

[CSK1–8](../physics/YMClayP408CollectiveSkew20261216.md) · At ν=1/b the ordered commutator bound gains a vanishing spatial factor for comparable caps. Signed seam response (16) retains the uncontrolled collective mean. No uniform physical estimate or change to the one open dynamical theorem.

### CSK9 · Seam score identity

[CSK9](../physics/YMClayP408CollectiveSkew20261216.md) identifies the between-seam mean with the logarithmic derivative of the original half-period kernel. The thermal curvature splits into conditional innovation variance and four times seam-mean variance. Signed centering retains the moving marks. The physical relative bound remains open. Three exact finite path checks pass. Both Clay flags remain false.

### CSK10 · Physical seam insertions

[CSK10](../physics/YMClayP408CollectiveSkew20261216.md) computes the seam score from the original transfer insertion sum and centers the signed Gram. 28 finite exact insertion checks pass. Uniform signed physical control and B2/L5 remain open. Both Clay flags false.

## Geometric-dual producer normal form — 16 December 2026

The forward search now has a second route-neutral producer shape in
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda):
`GeometricDualVisibilityInput`. It keeps the existing GB3 marked witness as
its `base`, then names one same-witness dual pairing, projected squared cost,
and cost budget. The contract records separately:

* the physical pairing must see the literal `M+epsilon` reserve;
* the pairing obeys the finite-dimensional Cauchy/Gram inequality;
* the dual cost is identified with, and bounded by, the literal Gram object;
* the scalar reserve-to-cost inequality needed by the downstream visibility
  compiler.

The exact geometric implication is elementary: if a pairing is at least
`a D`, its squared cost is at most `K D`, and the pairing is controlled by the
projected Gram cost, then the Gram cost is at least `(a^2/K) D`. The Python
checker records 20 exact rational controls for this reduction and retains the
existing 3057 geometric/noncommuting controls. This is a better-shaped
physical producer obligation, not a proof that the original Wilson family
supplies the dual vector or uniform `a,K`.

The visual route is updated in
[`YMClayP0BidiClosure.md`](../diagrams/YMClayP0BidiClosure.md). The active
physical gap is unchanged: construct the same-witness dual vector and prove
its pairing and cost bounds on the ordered original family, then discharge
the scalar reserve-to-cost field. RP9 remains a localization identity only;
it does not supply the required sign. Both Clay flags remain false.

## Short-bridge dual disposition — 16 December 2026

The existing finite dual construction in
[`YMOverlapCrossTransport.agda`](../../DASHI/Physics/YangMills/YMOverlapCrossTransport.agda)
was checked against the geometric producer contract. Its exact response and
exact cost identities provide a same-witness finite dual without an inverse
transfer.

The construction cannot, by itself, pay the uniform P0 reserve. The exact
checker [`check_ym_short_bridge_dual.py`](../../scripts/check_ym_short_bridge_dual.py)
passes 1170 rational assertions, including the slow positive-transfer family
`lambda = 1 - 1/n^2`, `b = 2n`, for which `E/D <= 16/n^2` and the effective
dual certificate is at most `4/n^2`. Thus finite exact attainment, strict
positivity, and the short-bridge Cauchy identity do not imply a common positive
`a_G`. This is a route-level negative control, not a Yang–Mills counterexample.

Disposition: retain the short-bridge dual as a finite same-object witness,
but require an independent uniform lower bound on normalized physical energy,
or equivalently a uniform compact/far-band share, before it can inhabit
`dualPairingSeesReserveAt` and `dualReserveToCostAt`. No inverse-transfer or
exact-recovery shortcut is promoted. Both Clay flags remain false.

## OD3/OD4 overlap-residual bidi lane — 16 December 2026

The overlap route is now represented as its own same-witness producer in
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda)
as `OverlapResidualBidiInput`. This is distinct from the generic geometric
dual contract: it carries the projected two-pin residual square, the literal
`M+epsilon` reserve comparison, the residual-to-signed-response inequality,
the signed-response-to-physical-gap inequality, and the same terminal/list
backward receiver in one indexed object.

The exact finite-cutoff OD3/OD4 identities are checked by
[`check_ym_overlap_dual.py`](../../scripts/check_ym_overlap_dual.py): the
projected residual pairing is its squared norm, its sum-transport cost is at
most four times that norm, and the physical gap dominates it. The route-neutral
checker adds 18 exact rational order controls for
`reserve <= residual <= response <= physical gap`.

This is a genuine route reduction, not a payment of the missing theorem. The
remaining forward premise is now sharply isolated as the physical visibility
bound `reserve <= overlapResidualSqAt` on the ordered original Wilson family.
The overlap residual itself and the backward receiver are no longer hidden in
the generic GB3/CSK branch. Both Clay flags remain false.

## TG141/OG5 transported Gram-cost bidi lane — 16 December 2026

The exact target quantity is now represented directly by
`OverlapGramCostBidiInput` in
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda).
Its `overlapGramCostAt` is the transported finite-dictionary quantity
`mᵀ C† m`, where `C` is the true sum-transport metric from TG141/OG4. The
constructor preserves the same terminal/list receiver and composes the
literal chain

`common floor <= M+epsilon reserve <= mᵀ C†m <= signed response <= physical gap`.

The finite feature/metric identities are independently checked by
[`check_ym_overlap_loop_gram.py`](../../scripts/check_ym_overlap_loop_gram.py),
which passes 4,686 exact assertions. The route-neutral bidi checker adds 18
exact order controls for the explicit Gram-cost lane. This pays the exact
finite transport and receiver weld only. The first inequality remains the
single physical P0 premise on the original Wilson family; no internal Clay
completion flag is promoted.

## Ward-frame two-constant reduction — 16 December 2026

The sibling Lean CSK10 surface now exposes a more economical normalization
for a possible physical producer: retain one literal same-witness response
and one probe-variance bound, rather than hiding their constants in a
rescaled score. If

`alpha D <= response`, `response^2 <= cost * probeVariance`, and
`probeVariance <= beta D`,

then the exact finite reduction is
`(alpha^2 / beta) D <= cost`. The cost can then enter the existing
`mᵀ C†m -> conditional dual -> signed response -> physical gap` middle,
provided all quantities use the original Wilson law, moving marks, and
literal `D = M + epsilon`.

This is a genuine narrowing of the physical producer: it leaves two
measurable same-object inequalities, not an unspecified “visibility” word.
The new checker lane exercises the reduction with 20 exact rational controls.
It does not prove either inequality for the Wilson family, so the P0 field
and both Clay flags remain open/false.

## PM27-to-Ward weld audit — 17 December 2026

The existing PM27 source owner was checked as a possible inhabitant of the
Ward-frame middle. Its exact last-passage calculation gives a signed
`log(2)` contribution after the complete original Ward assembly, with the
literal denominator and moving marks retained on its stated fixed endpoint
scope. That is a real signed physical payment.

It is not yet the required same-witness Gram certificate. The missing
identification is an inequality on the same late Wilson object of the form

`alpha D <= response`,

together with the matching `probeVariance <= beta D` bound, where the response
must be the same conditional seam/Gram response used by TG141 and the
normalization must remain `D = M + epsilon`. PM27 explicitly leaves the
remaining non-large-escape sector and the common L5 constant open, so its
`log(2)` integral cannot be relabelled as `mᵀ C†m >= delta D`.

This audit closes a route-selection ambiguity and prevents a false bidi weld;
it does not add a new prerequisite theorem. The next physical task is the
single source-level identification from PM27’s assembled signed response to
the TG141 Ward/Gram cost, including the residual budget. Both Clay flags
remain false.

## PM2 candidate map and the remaining variance weld — 17 December 2026

PM2 supplies one exact candidate for that identification. For the ordinary
single-slice score `A`, with `B = A - E[A]`, it gives the original-law pairing

`d_s D = Re <X_l, B X_{-l}>`.

This has the same complementary-arc structure as TG141 OG3 when the additive
feature is the literal slice observable `A`; no new transfer or re-normalized
period is needed. The map is therefore available for the ordinary score
component.

PM27, however, consumes the compensated stress `K_s` against
`W_s = W_E - R_s W_M`. Its exact identity includes both moving marked factors,
the common normalizer, and the integrating-factor term. Consequently the
actual remaining bridge is not the notation-level substitution `K_s = B`.
It must establish, on the same late witness:

1. a coefficient/feature-span identity transporting the complete `K_s`,
   including its marked derivatives, into the TG141 feature response; and
2. a D-relative probe bound for that same feature, not merely the existing
   absolute pressure envelope `||K_s||∞ ≤ C beta · (#links)`.

The latter absolute bound is not sufficient when the physical denominator
`D = M + epsilon` is small along a hypothetical slow witness. This is the
precise PM2/PM27-to-TG141 weld still required; all finite Gram and backward
composition machinery is already in place. Both Clay flags remain false.

## PM29 orbit shortcut disposition — 17 December 2026

The complete paired-layer orbit calculation was checked as a possible way to
pay the missing variance bound. It exactly removes all odd Fourier modes and
gives the Bessel-weighted fluctuation estimate for the surviving even modes.
The invariant peak term

`F_peak = (F(theta0) + F(theta0 + pi)) / 2`

survives the conditional projection. Therefore angular concentration and
vanishing conditional variance do not imply a small signed response, nor do
they imply `mᵀ C†m >= delta D`. The invariant term is part of the same physical
response and must remain in the intermediate object.

The exact Ward-crossing checker passes 4,683 symbolic/rational assertions.
This pays the orbit algebra and its normalization, but it is a verified
negative control against the orbit-only shortcut, not a physical reserve.
The remaining source-level task is still the PM2/PM27 coefficient map plus a
D-relative bound on the complete invariant response. Both Clay flags remain
false.

## CP4 isotropic endpoint audit — 16 December 2026

The apparent `13/60` shortcut was checked directly against
[`YMClayP408CutPair20261214.md`](../physics/YMClayP408CutPair20261214.md) and
[`check_ym_cut_pair.py`](../../scripts/check_ym_cut_pair.py). With
`M=D+E/4` and `epsilon=D/16`, the checker proves only the scalar equivalence

`(E+epsilon)/(M+epsilon) >= 1/4  <=>  E/D >= 13/60`.

It does not prove the left-hand endpoint inequality. The analytical CP4 text
uses that inequality as the conclusion of the isotropic restoration route,
while CP5–CP7 explicitly leave the signed shared-cycle response relative to
`D` open. Therefore `13/60` is an algebraic consequence of an unpaid
endpoint premise, not a populated `forwardFloorAt`. No isotropic shortcut is
admitted into the bidi middle; the strict collective upper exclusion remains
the same P0 physical obligation. Both Clay flags remain false.


### Signed displacement window · 16 December 2026

[CSK11–15](../physics/YMClayP408CollectiveSkew20261216.md) · The GB1 period admits earlier placements suppressing all bounded common seam tests simultaneously. Opposite jumps can defeat this at a prescribed center. Extensive score and population costs still prevent a physical margin. No new gate or promotion.

## WT9/OD3 relative dual middle — 17 December 2026

The weighted BC5 owner supplies the correct route-neutral physical middle. On
the original periodic Wilson transfer, let `p` be the pairing of the literal
overlap test with the centered seam response, `c` the resulting effective
Gram cost, `n` the squared norm of that same test, and `D = M + epsilon` the
literal marked normalization. The exact finite-dimensional implication is

`p^2 <= c n`, `alpha D <= p`, and `n <= beta D`
imply
`(alpha^2 / beta) D <= c`.

WT9 supplies the first inequality; OD3 supplies the same-witness pairing and
the original two-arc normalization. The bidi module now exposes the required
relative norm field explicitly. Its former absolute budget by the common
normalization floor remains useful but cannot discharge this obligation when
`D` is small.

This is a genuine narrowing of the P0 weld, not a completion: the Wilson
family still lacks a uniform `alpha > 0` visibility bound and a uniform
`beta` test-norm bound for the complete moving-mark response. The finite
overlap and slow-mode checks establish the algebra and show why finite-cutoff
nonzero response cannot be promoted to a uniform relative reserve. The
forward and backward edges therefore remain joined only conditionally, and
both Clay flags remain false.

## Real original-Wilson carrier at the terminal boundary — 17 December 2026

`DASHI/Physics/YangMills/BalabanP408OriginalWilsonRealMarkedCarrierExact.agda`
now binds a one-mark typed span to the actual original finite Wilson state
space, plaquette marks, and normalized Wilson measure from
`YMClayOriginalWilsonTwoPlaquetteMarkedSourceExact`.  The carrier proves the
one-term elementary-plaquette decomposition and exposes gauge invariance,
pointwise invariance, and the actual real-valued marked response.  It is a
source-facing producer object, not a rational re-encoding of the terminal
consumer.

The module also names the remaining scalar BIDI boundary explicitly through
`RealToTerminalScalarTransport`: a real physical floor must dominate an
embedded rational terminal floor on the same witness.  No constructor is
provided for that boundary.  The remaining P0 weld is therefore now the
combined real transfer-feature/curl identification, same-witness
`M + epsilon` reserve, and scalar transport into `forwardFloorAt`; the
terminal consumer itself is not reopened.  The indexed
`OriginalWilsonRealTerminalBidiInput` and
`originalWilsonRealTerminalBidi` constructor now make that direction
explicit: one object carries the source family, scalar transport, forward
floor, and backward pullback floor, and projects both terminal edges.  Its
`seam` field is a typed response identification whose functional is explicitly
the actual original Wilson normalized expectation, preventing a
response-family swap.  Its
`OriginalWilsonRealSameWitnessReserve` now carries the actual seam response,
literal `D = M + epsilon`, real transported Gram cost, and the exact target
`delta * D <= m^T C^dagger m`; its remaining quantitative fields are the
physical producer obligation rather than an assumed inhabitant.

### Real scalar-lift audit — 17 December 2026

The current `RealAnalysisAxioms` surface supplies ordered multiplication,
positivity, and division bounds, but not the reciprocal/cancellation identity
needed to replay the rational `alpha^2 / beta` derivation as a real theorem.
Therefore the rational CSK10 bridge cannot be promoted by notation or an
implicit coercion.  The admissible next routes are: prove the real
response/variance/Gram inequality directly on the original Wilson carrier,
or add a separately attributed real-field transport theorem with its required
cancellation laws.  The roadmap does not treat either as present, and no
Clay flag is promoted by the scalar audit.

### GB3/OG5 owner re-audit — 17 December 2026

The existing analytical owners were checked against the current source tree,
not just their record names.  `YMClayP408GB3SameWitness20261215.md` supplies
the same-overlap dual identities
`E >= ||g_J||^2`, while `YMClayP408OverlapLoopGram20261214.md` supplies the
finite signed Gram/pseudoinverse optimization and the true sum-transport
metric.  Their exact checkers pass (`check_ym_gb3_same_witness.py`: 340;
`check_ym_overlap_loop_gram.py`: 4686), but both documents explicitly leave
the physical inequality

`||g_J||^2 >= delta_G * D - residual * D`

open on the original moving witness.  No Agda constructor or alternate branch
in the current repository inhabits that inequality.  This confirms that the
new real seam reserve is the correct terminal producer target; the GB3/OG5
geometry is already paid and must not be rewrapped as a completed physical
estimate.

## Scalar-domain audit of the typed handoff — 17 December 2026

The terminal adapter is structurally ready, but its current Agda quantitative
carrier is rational (`ℚ`), whereas the original finite Wilson source in
`YMClayOriginalWilsonFiniteTwoSourceJetExact.agda` is real-valued (`ℝ`) and
measure-based.  The typed CSK10 record therefore remains a finite rational
compiler contract; it is not yet an inhabitant of the original Wilson
transfer family.  The missing source object must supply the real transfer
kernel/conditional insertion, its response functional, the transfer-feature
metric, and a certified transport into the rational terminal estimates (or
replace the rational boundary with a real-valued consumer).  This audit
prevents a scalar-domain coercion from being mistaken for the same-witness
physical producer.  No terminal BIDI surface is reopened by this finding; the
open P0 field is the real-to-terminal physical transport and uniform reserve.

## Latest local-response audit — 17 December 2026

The newer sharp-polar, odd-slab, separated-band, and radial-stress owners were
audited against the same middle object. Their exact checkers pass at their
stated scopes: 720 Bessel enclosures plus symbolic kernels, 400 weighted
sharp-polar controls, 12 signed odd-slab triangles, 1,536 quaternion
rectangles, 1536 independent-Haar controls, and 1,132 resonant-population
assertions. The rendered [resonant population visual](../diagrams/YMResonantPopulation20261216.svg)
was inspected.

These owners make real progress on local magnetic increments, odd Fourier
slabs, and finite energy-block jets. They do not inhabit the P0 middle: the
sharp-polar lower estimate is a microscopic row estimate, the odd-slab
estimate leaves the zero-frequency conditional mean, and the resonant block
has signed curvature in the wrong direction at coincidence. None supplies
the complete Wilson-family estimate

`delta_G D <= m^T C^dagger m`

with literal `D = M + epsilon`, moving marks, and a common cutoff-uniform
constant. They are therefore retained as supporting estimates and negative
controls, not promoted as a new joiner. Both Clay flags remain false.

## Same-witness Gram certificate — 17 December 2026

The P0 middle is now isolated in
[`YMClayP408SameWitnessGramCertificateExact.agda`](../../DASHI/Physics/YangMills/YMClayP408SameWitnessGramCertificateExact.agda)
and exercised by [`check_ym_same_witness_gram_certificate.py`](../../scripts/check_ym_same_witness_gram_certificate.py).
The object retains the literal `D = M + epsilon`, the moving-mark,
normalization, collective, and ordered-limit residuals, and the same
`mᵀ C† m`. The exact checker includes a rank-one Moore–Penrose example and a
changed-normalization negative control.

This is a real reduction of the weld, not a payment of the physical estimate:
the remaining producer must still populate the certificate uniformly for the
literal Wilson family. An absolute floor or a re-normalized surrogate is
explicitly rejected.

## Local Lean proof-search repair — 17 December 2026

The sibling Lean CSK10 source was repaired and replayed with the local Lean
4.28 runner [`run_lean428_local.sh`](../../../dashi_lean4/scripts/run_lean428_local.sh)
without downloading a Nix closure. The repaired source now compiles at its
source-check scope. The built-in search returned:

- `sameObjectGramVisibilitySuppliesEffectiveCostFloor w` for the effective
  cost-to-dual target;
- `sameObjectFeatureVisibilitySuppliesForwardFloor w` for the forward floor.

The search therefore confirms the existing bidi consumers are reusable. It
does not populate the physical `featureReserve`/`physicalVisibility` fields;
those remain the actual Wilson-family P0 obligation, and both Clay flags stay
false.

## Typed span and indexed bidi repair — 17 December 2026

The sibling Lean implementation now has a checked typed-span handoff in
`../dashi_lean4/YangMills/CSK10/P408CSK10TypedSpan.lean`. The repair removes
the untyped response-equality gap, preserves `D = M + epsilon`, transports the
typed conditional insertion and Gram/effective-cost chain into the existing
indexed route, and constructs the receiver-generated intermediate family from
the same paid route. Lean 4.28 source replay passes for the typed span,
indexed producer, P33 bridge, signed-center surface, and the reusable P408
source checker. Built-in search independently finds
`CSK10TypedResponseIdentification.sameResponse w` and
`CSK10TypedPhysicalSpanBridge.forwardFloor w`.

The reusable checker now has a `--dependents` mode that emits the required
local objects and replays the indexed, P33, signed-center, and typed-span
surfaces together. That broader gate passed with only existing linter
warnings; generated objects were kept outside the repository.

This repairs the implementation surface and closes no physical premise. The
typed producer remains conditional until a common cutoff/volume/late-witness
Wilson family inhabits the response, Gram, literal-normalization, and
moving-residual fields. The completion and published-acceptance flags remain
false.

## Physical-owner inhabitant audit — 18 December 2026

A declaration/use audit was run against the current Agda source and the
available P.408 branch history. `CertifiedCorrelatedSingletonFamily`,
`UniformLiteralJointProducer`, and the P33 joint producer have exact
machine-checked transformers, but no current term constructs their input from
the original Wilson family. Their `ProofLevel` labels certify the downstream
transformers, not the missing uniform owner enclosure. The Lean P33 and typed
span bridges therefore remain correctly conditional; no existing branch
supplies the same-witness physical reserve by name or by an equivalent
inhabited object.

The next source leaf is consequently the uniform certified owner enclosure on
the selected physical carrier, including the common normalization, moving
marks, and residual budget. This audit rules out promoting a declaration or
finite checker as the P0 estimate and leaves both Clay flags false.

## Reusable Lean proof-search gate — 18 December 2026

The sibling local checker `../dashi_lean4/scripts/check_p408_lean_local.sh`
now accepts `--search`. It builds only the three required local objects,
quarantines generated objects outside the checkout, and runs Lean's
`exact?` against the three current bidi joins. Lean finds
`CSK10PhysicalInsertionSpanBridge.effectiveCostToPhysical`,
`CSK10TypedResponseIdentification.sameResponse`, and
`CSK10TypedPhysicalSpanBridge.literalDIsMPlusEpsilon`. The command is a
repeatable discovery/regression gate, not a physical certificate: it cannot
inhabit the missing Wilson-family reserve. The full `--dependents` replay also
passes with only existing linter warnings. The helper change is committed in
the sibling repository at `1ec371cc0`.

## Physical Wilson crosswalk audit — 16 December 2026

The repository does contain a genuine finite physical Wilson owner. In
`BalabanP33PhysicalWilsonSignedGlobalExact.agda`,
`PhysicalWilsonSignedLocal` supplies a plaquette-level physical lower bound
and `physicalWilsonSignedGlobalThirteenTwentyFourths` assembles the signed
Wilson Hessian defect. The selected-background producers convert literal
plaquette-family inputs into that owner, and
`BalabanP33PhysicalTerminalHessianCoercivityExact.agda` consumes it in the
literal coupled Hessian floor. This route is therefore not missing
"physical Wilson" in the broad sense.

The remaining P.408 weld is narrower and is now checked by
[`check_ym_physical_wilson_weld.py`](../../scripts/check_ym_physical_wilson_weld.py).
The audit passes both source surfaces but fails closed on the absent typed
identification from the Wilson Hessian to `SameWitnessGramCertificate`:
the latter retains literal `M + epsilon`, moving residuals, and the actual
`m^T C^dagger m` cost. No current term identifies that cost or its positive
margin with the Wilson Hessian response. The audit is deliberately not a
proof and does not alter either Clay flag; it prevents a finite Hessian
certificate from being promoted as the same-witness seam estimate.

## Far-band alternative crosswalk — 16 December 2026

The same bidi middle has a second admissible representation. The sibling
Lean surface now contains `CSK10UniformFarBandProducer`: one indexed original
family, one common `deltaG`, the local gain-times-share floor, and the same
moving-mark, normalization, and ordered-limit residual budget before the
shared backward receiver. This is the far-band alternative described in
[`YMClayP408TerminalBandCut20261214.md`](../physics/YMClayP408TerminalBandCut20261214.md);
it is not a second inverse theorem.

The exact finite compiler is paid: `scripts/check_ym_csk10_far_band.py`
passes 9,930 rational checks. Its negative control also records the decisive
point: a positive crossing gain does not create a floor when the physical
far-band share is zero. Thus the route-neutral open field is now stated as
either the same-witness Gram reserve or the equivalent common physical
far-band share. The current Lean far-band record remains conditional because
no original Wilson constructor supplies `uniformLocalDelta` and its common
residual budget. Both alternatives therefore feed the same P.408 backward
edge, and neither is promoted by finite algebra alone.

## Relevant branch sweep — 16 December 2026

A targeted `git grep` was run over the current local refs
`agent/ym-mass-gap-route-current-eq119`,
`research/ym-route-s-r320-direct-mass-gap-20261030`,
`agent/ym-p408-physical-cell-determinant-20261209`,
`agent/ym-p3-certified-core-extraction`,
`agent/ym-p33-projected-hamiltonian-domain`, and
`agent/ym-terminal-wire-failclosed-repair`. Each branch retains
`physicalSelectedPlaquetteIntervalConstructed = false` and none contains an
inhabited `uniformLocalDelta`, `PhysicalWilsonToSameWitnessGram`, or
`signedResponseToPhysicalGapAt` producer. This confirms that the open field is
not an unmerged branch artifact; it is the actual source theorem still needed
by the shared forward/intermediate/backward construction.
## 2026-12-16 physical-Wilson reserve reduction

The repository does contain a genuine finite physical Wilson construction:
the signed plaquette estimate, its global 13/24 defect bound, the
same-background physical tangent Hessian, and the 1/32 coercive floor are
machine-checked on the physical SU(2) carrier. Those results are not
themselves the P.408 reserve because P.408 consumes the literal centered seam
Gram cost m^T C-dagger m with the moving marked normalization M+epsilon.

The exact algebraic reduction is now recorded in the module
BalabanP408PhysicalWilsonReserveReductionExact.agda. It proves that the
physical Wilson floor discharges the required reserve once one same-object
calibration is supplied:

* the physical quadratic energy is evaluated on the same moving marked
  witness;
* its normalization is the literal P.408 marked normalization;
* gramCostAt is equationally that physical quadratic energy;
* the physical floor dominates the P.408 gross margin.

This is a stronger hypothetical calibration route, not an existing
identification. In the actual GB3 surface, gramCostAt is a feature-Gram
Moore--Penrose quantity and the existing Wilson theorem is a physical
Hessian quadratic. Their equality requires a further typed construction of
the feature metric, insertion map, and same moving tangent. The repository
does not currently provide that construction.

The actual P0 weld therefore remains the GB3 visibility inequality
grossMargin * D - residual <= gramCostAt, together with the typed
identification of the conditional seam insertion with the original Wilson
transfer. The moving marks and literal M+epsilon identity are necessary but
not sufficient. No Clay completion flag is altered.

### Operator crosswalk — 16 December 2026

The source audit distinguishes three positive quadratic objects that must not
be merged by notation:

1. literalWilsonOperator and its physical tangent pairing, which supplies
   the Wilson Hessian/coercivity floor;
2. the selected-background KKT constraint Gram, whose exact quadratic form is
   the norm of the constraint transpose applied to a multiplier;
3. the P.408 overlap feature Gram and its Moore--Penrose cost
   m^T C^dagger m.

The existing files prove (1) and (2) on their respective carriers. No current
theorem proves that (3) is (1), that (3) is (2), or that the P.408 insertion
map is the Wilson Hessian applied to the selected physical tangent. The exact
missing constructor must therefore provide, on one indexed family:

* the state and mark maps;
* the P.408 feature matrix C;
* the Wilson tangent/Hessian operator H;
* the insertion identity m = H h or an equivalent typed factorization;
* the metric identity relating C to the Wilson/KKT carrier;
* the pseudoinverse/range identity yielding the Gram reserve;
* the literal moving-mark D = M + epsilon and all residual identities.

Until these fields are inhabited, the Wilson floor cannot populate
gramVisibilityAt or featureReserveAt. This is a genuine same-object operator
construction, not a scalar inequality or a finite insertion check.

### Final-identification audit and completion order — 16 December 2026

The 16 December same-object weld is an interface completion, not the final
mathematical identification. It proves that a future producer cannot change
the witness, denominator, or residual ledger between the forward and backward
edges. It does not inhabit the producer. In particular, the following field
is still open:

`grossMargin * D - residual <= m^T C^dagger m`.

The exact remaining order is:

1. **Choose one original-Wilson producer.** On one cutoff/volume/witness
   family, define the physical state, both moving marks, the seam insertion
   `m`, the feature map, its Gram `C`, and the literal normalization
   `D = M + epsilon`. The producer must retain the actual signed response,
   not replace it by an absolute or re-normalized surrogate.
2. **Prove the operator identification.** Give typed equalities (or a typed
   factorization with proved range conditions) from the original Wilson
   insertion to the feature response, identify the feature metric with the
   physical Wilson/KKT carrier, and prove the Moore--Penrose/range identity
   that turns the Wilson quadratic floor into the exact cost
   `m^T C^dagger m`. The existing Wilson Hessian and selected KKT Gram proofs
   do not supply these equalities.
3. **Pay the literal relative budget.** Prove the moving-mark, normalization,
   collective, and ordered-limit residual identity on the same `D`, with a
   common positive `grossMargin` and residual rate strictly below it. This
   inhabits `gramVisibilityAt` / `forwardFloorAt`; finite rational checks are
   only verification of the algebra.
4. **Close the bidi middle.** Feed that inhabited forward floor and the
   existing same-witness GB1 slow-receiver/rate remainder into the shared
   middle. Prove the strict threshold inequality and derive the contradiction
   at sufficiently late index. This is the end of the selected P0/B2/L5
   theorem, not yet the whole Clay proof.
5. **Promote the first Clay gates in dependency order.** Supply the selected
   terminal Hessian, the literal constructive finite propagator, the uniform
   coarse/fine Schur or equivalent RG step (including inverse decay and strict
   signed loss), and the large-field polymer/measure construction. Each must
   be on the same physical family and source scope; no gate is inferred from
   the bidi contradiction alone.
6. **Complete the continuum and spectral gates.** Prove the thermodynamic and
   ultraviolet limits with OS axioms and nontriviality, then reconstruct the
   Hamiltonian and transfer the observable density/spectral statement to a
   mass gap.
7. **Discharge scope and governance.** Prove the required all-compact-simple-
   group qualification, replay the Agda/Lean kernels and negative controls,
   perform independent mathematical review, and only then change the
   repository completion/promotion flags. Publication or Clay acceptance is
   a separate external adjudication step.

Thus the final identification for the current P0 route is step 2 plus the
relative estimate in step 3, not the existing weld alone. The repository's
`ClayCompletionTarget` still has eight uninhabited gate witnesses; the P0
producer can discharge only the `physicalUniformRGStep` dependency after the
preceding terminal/propagator obligations are also supplied. Both Clay flags
remain false.

### Finite Wilson/feature bridge added — 16 December 2026

[`BalabanP408WilsonFeatureGramIdentificationExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonFeatureGramIdentificationExact.agda)
now proves the exact finite algebraic bridge on the existing KKT carrier. If
the feature response is the literal constraint image `m = L h`, the feature
metric is `C = L L*`, and the selected tangent is in `im(L*)`, then
`m^T C^dagger m` equals the Wilson tangent norm. The proof reuses the
repository's pseudoinverse constraint-image identity and the adjoint-range
repair theorem.

This is a real reduction of the physical weld, not its physical
instantiation. The remaining constructor fields are now exactly: identify
the actual moving P.408 feature map with this `L`, identify its metric with
the literal Wilson/KKT metric, prove the selected tangent's adjoint-range
condition, and transport the existing Wilson floor and residual budget on the
same literal `D=M+epsilon`. No Agda typecheck was run in this iteration, per
the active instruction; the module is source-written and must be kernel
replayed before promotion.

The existing `BalabanSelectedVariationKKTMultiplierExact.agda` now supplies
the adjoint-range half for a selected stationary covector: its KKT multiplier
is transported through `fullInverseToPseudoinverse` without changing the
constraint matrix. Therefore the remaining physical identification is not
“prove some vector is in an adjoint range.” It is the stronger same-object
claim that this selected covector/feature response is the Wilson tangent used
by the P.408 Hessian, with the same moving marks and normalization. The
stationary-covector range proof cannot be promoted to that claim by itself.

### Carrier-level crosswalk — 16 December 2026

The current source sweep found no existing theorem that identifies the P.408
overlap Gram with the Wilson Hessian. The two constructions are now located
precisely:

* `BalabanPath4SU2LiteralPlaquetteLiftExact.agda` and
  `BalabanPath4SU2LiteralWilsonOperatorRieszExact.agda` place the Wilson
  quadratic on the physical bond tangent carrier and identify it with the
  squared plaquette-curl energy.
* TG141 OG4/OG5 places `C` on the complementary-arc transfer-space feature
  carrier, where `C` is the actual sum-transport Gram and
  `m^T C^dagger m` is the optimized overlap response.

The finite KKT pseudoinverse bridge proves the desired equality only after a
typed map identifies those carriers and proves that the P.408 feature map is
the Wilson curl/adjoint factorization on the same marked witness. No such map
exists in the current source tree. Consequently the next exact producer is
not a generic Moore--Penrose lemma: it must provide the transfer-feature to
physical-curl map, its metric/intertwining equality, and the moving
`D=M+epsilon` transport. Until then, the Wilson `1/32` floor and the OG5
upper/receiver chain remain valid on different carriers and cannot be joined.

The bridge now also contains a conditional physical anchor:
`PhysicalWilsonFeatureGramCalibration` requires the feature-side tangent norm
to equal the existing `PhysicalSU2MatrixHessian.physicalEnergy`. It no longer
incorrectly requires the feature tangent itself to be the raw encoded bond
field, which would force the physical Hessian to be the identity. Thus an
eventual P.408 producer must supply the genuine feature-space square-root /
intertwining equality, plus the literal moving-normalization and residual
budget; an unrelated rational quadratic still cannot discharge the identity.

The bridge is now also composed over the cutoff index by
`IndexedPhysicalWilsonP408Calibration` and
`indexedPhysicalWilsonReserveAt`. This compiler feeds the existing
`PhysicalWilsonReserveCalibration` without changing carriers: each cutoff
retains its physical feature calibration, `gramCostAt`, Wilson quadratic,
normalization, and residual fields. It now carries the literal
`markedNormalizationAt = MAt + epsilonAt` equality, the four residual
components, and their common relative budget; the exact finite feature
identity is used to derive `gramIsPhysicalWilsonAt`. This is a real reduction
of the indexed forward edge. The record remains intentionally uninhabited
until the actual transfer-feature/Hessian intertwining and uniform physical
margin data are supplied; no physical P0 flag is promoted by this composition
alone.

The carrier contract also names the response equality explicitly:
`featureResponseIsLiteralSeam` identifies the KKT response with the literal
marked seam insertion, and `seamResponseIsLiteralAt` retains that equality at
every cutoff. The finite pseudoinverse theorem may be applied to the physical
seam only after this pointwise same-witness equality is supplied. This is an
interface tightening, not a physical producer or a completion flag.
The indexed compiler now derives `gramCostAt ≡ literalSeamGramCost` from
that response equality, so the remaining inequality is explicitly about the
literal seam Gram rather than a renamed feature cost.
An adapter now consumes the existing
`BalabanP33NonorthogonalPhysicalFrameExact` frame and constructs the P408
calibration with `constraintMatrix = transpose frameMatrix` and the existing
exact Gram inverse. The adapter closes only the projector/orientation plumbing;
the frame, seam-response equality, moving normalization, and uniform reserve
remain physical inputs.
The adapter now feeds the canonical
`YMClayP408SameWitnessGramCertificateExact` middle directly, with
`gramVisibilityAt` supplied by the Wilson reserve theorem. Thus the remaining
forward obligation is precisely inhabiting the indexed physical calibration;
there is no second Gram-middle representation to reconcile.

### Factorization audit — 16 December 2026

The existing `BalabanPath4GeneratedLDLCertificate` is only the four-site
mean-zero reference Poincare factorization; it is not a cutoff-indexed
factorization of the interacting Wilson/KKT operator. Likewise,
`BalabanP33PhysicalWilsonBackgroundQuadraticJetExact` proves the finite mixed
64-atom expansion but leaves the CMP99 background-Hessian normalization and
left/right trivialization identification conditional. Neither module can
inhabit the P408 frame or seam-response fields without adding an unrelated
assumption. The next physical producer must therefore supply the actual
transfer-feature factorization and its moving-mark normalization directly.

### Existing spectral seed for the missing weld — 16 December 2026

[`YMOverlapCrossTransport.agda`](../../DASHI/Physics/YangMills/YMOverlapCrossTransport.agda)
already proves the finite spectral pattern needed by the geometric
construction: for every mode, the transported cross cost evaluated at the
matching test equals the squared midpoint energy, and list summation preserves
that equality. This is the correct algebraic shape of a Wilson-cost
identification.

Its scope is deliberately smaller than P.408: `Mode` entries are rational
spectral fixtures, with no literal interacting transfer carrier, moving
`M+epsilon` normalization, or physical uniform lower bound. Therefore the
next physical implementation should reuse its `exact-cost`/`exact-response`
pattern inside the actual transfer-feature carrier, rather than promote the
finite mode identity itself to `gramCostAt`.

[`BalabanP408SpectralWilsonCostWeldExact.agda`](../../DASHI/Physics/YangMills/BalabanP408SpectralWilsonCostWeldExact.agda)
now packages that seed as a real forward-edge object. Its
`spectralCostEqualsWilsonEnergy` theorem transports the exact cross cost to
the Wilson energy while retaining `D = M + epsilon`; its reserve theorem then
feeds the transported Gram cost. The physical-instantiation level is marked
conditional: the remaining source task is compiling the literal interacting
moving witness into this mode carrier and supplying the uniform reserve.

### Explicit physical Wilson feature carrier — current continuation

`BalabanPath4SU2LiteralPlaquetteLiftExact.agda` now exposes the finite
physical feature carrier `PhysicalWilsonCurlFeature` and its literal map
`literalPhysicalWilsonCurlFeature`.  Its squared feature norm is definitionally
the existing `literalDiscreteCurlEnergy`, and therefore equals the literal
Wilson Hessian fold by the existing exact theorem.  This makes the forward
physical operator `L` explicit at the correct carrier level.

This is a genuine forward-edge refinement, not the P.408 identification:
the transfer-feature map, its moving marked Gram, and its equality with this
curl feature map are still unproved.  The next producer must supply that
intertwining on the same cutoff/witness and then retain the literal
`D = M + epsilon` residual budget.  No completion or promotion flag changes.

### Pseudoinverse-constructor boundary — current continuation

The finite `FiniteKKTPseudoinverseData` constructor was audited against the
explicit curl carrier.  It requires a certified pseudoinverse for the actual
multiplier Gram, while the P.408 OG4/OG5 object uses the complementary-arc
sum-transport Gram.  The physical curl Gram is therefore not a definitionally
valid replacement: its gauge/Bianchi null directions and carrier are
different.  A valid producer must first supply the typed transfer-to-curl
intertwining (or an explicitly constructed quotient/image carrier with its
metric equality); the pseudoinverse API then supplies only the final algebraic
identity.  This audit rules out a false `C = L_curl L_curl*` promotion and
leaves the interacting transfer-to-Gram identification at `openState`.

The selected-tangent physical edge is now constructed directly in
`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda`.
`selectedPhysicalConstraintTangentGaugeEnergyZero` transports the selected
gauge-first-zero witness through the existing residual-to-energy identity.
`selectedPhysicalConstraintTangentSignedCurlReserveInput` then combines that
zero gauge energy, the selected mean-zero field, the existing shared-minimizer
W-local family, and the signed flat-curl theorem into one
`PhysicalWilsonSignedCurlReserveInput`.  The resulting
`selectedPhysicalConstraintTangentSignedCurlReserveToP33` supplies the P.33
floor on the same background and physical field.  The exact margin is

`7/128 - 13/(24*8192) = 10739/196608 > 0`.

This closes the forward physical reserve/P.33 edge; it does not identify that
same witness with the P.408 transfer Gram.  The exact audit is
`scripts/check_ym_selected_tangent_signed_reserve.py`.

The original transfer derivative has also been instantiated on an exact
rational matrix carrier in `scripts/check_ym_p408_original_transfer_insertion.py`.
For `L=4` it verifies

`d(K^L) = 1/2(OK^L + K^LO) + sum(r=1..L-1) K^r O K^(L-r)`,

including both endpoint terms and all three interior insertions.  This
confirms that the forward Wilson calculus is complete at the finite operator
level.  It does not identify the resulting insertion carrier with the
physical P.408 curl/Gram uniformly; that remains the middle weld.

The named `PhysicalWilsonTransferCurlSquare` surface is now present in
`BalabanP408WilsonFeatureGramIdentificationExact.agda`.  Its composition
theorems identify the P.408 feature cost with both the literal curl-feature
norm and the calibrated Wilson energy, while keeping the literal seam
response equality as a separate field.  This closes the square's algebraic
composition and prevents energy equality from being mistaken for response
equality.  The square remains conditional until a physical producer inhabits
its transfer-feature and response fields on the moving witness.

The curl corner is now concrete: the square carries a literal
`PhysicalSU2Tangent4`, requires its feature to be the existing
`literalPhysicalWilsonCurlFeature`, and derives the Wilson-Hessian equality
from `literalPhysicalWilsonCurlFeatureIsWilsonHessian`.  The remaining
producer therefore must identify the actual P.408 transfer feature cost with
this literal curl feature and preserve the seam response on the same witness;
an unrelated scalar Hessian can no longer satisfy the surface.

The signed seam side now also has a reusable exact rank-two expansion in
`BalabanP408SignedDensityRankTwoExact.agda`, covering the centered residual,
the `M`-normalization, and the cross coefficient `c`.  Its literal
`M+epsilon` denominator is retained in the typed normalization record.  This
is an algebraic component of the forward edge only; it does not supply the
remaining physical lower bound or moving-mark residual estimate.
The exact regression is `scripts/check_ym_signed_density_rank_two.py`.

The transfer-to-curl junction is now represented by the explicit
`BidiPhysicalWilsonCurlMiddle` in
[`BalabanP408WilsonFeatureGramIdentificationExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonFeatureGramIdentificationExact.agda).
Its forward edge is the physical curl floor, its backward edge is acceptance
by the P.408 transfer carrier, and its final theorem reaches the indexed Gram
cost.  The companion proof map is
[`YMClayP408BidiMiddle.svg`](../visualizations/YMClayP408BidiMiddle.svg).
This closes the representation-layer weld; it does not invent the physical
floor or the transfer-feature inhabitant.

The family-level adapters `indexedPhysicalWilsonCurlFloorToGram` and
`indexedPhysicalWilsonCurlResponseToLiteral` now consume a same-cutoff square
and transport its forward floor and literal response into the indexed Gram
compiler. Therefore the remaining P0 producer is not a missing transitivity
lemma: it must provide, on the actual Wilson witness, (i) the square's
calibration equality, (ii) the curl-cost floor relative to `M + epsilon`, and
(iii) the signed moving-mark residual budget. The new adapters are exact
consumers of those fields, not placeholders for them.

### Operator-owner audit — 17 December 2026

The existing physical operator owners were inspected before adding another
map. `BalabanPath4SU2LiteralWilsonOperatorRieszExact.agda` does provide a
genuine physical Riesz operator: `literalWilsonOperator` is paired exactly
with `literalDiscreteCurlEnergy`. Its periodic companion
`BalabanPath4SU2PeriodicHodgeProducerExact.agda` proves the curl-plus-gauge
Hodge identity, and `BalabanPath4SU2LiteralGaugeFixedHessianAdapterExact.agda`
already consumes that operator. These are machine-checked flat/literal
constructors.

They do not provide the missing interacting P.408 map. The CMP116 owners still
export `Source.Tangent -> Chain.BackgroundTangent`; the local substitution
tangent is a sequential composition through the substituted activity, not a
reverse map from the original Wilson transfer feature carrier. The selected-J
owner explicitly retains the physical-J/source-coordinate identification as a
conditional debt, and the original-Wilson terminal consumer still requires
`physicalFieldProjection`, `terminalFieldIsRealPhysical`, and the same-witness
`physicalGapIsTerminalConsumerGap` fields. The exact owner audit is
`scripts/check_ym_cmp116_operator_owner_audit.py`.

This closes the search phase without inventing an adapter: the flat operator
can be reused for the curl corner, but it cannot be promoted to the P.408
transfer operator. The next producer must construct the interacting
transfer-feature/source-coordinate map and prove its metric and seam-response
equalities on the same moving `M + epsilon` witness. The finite congruence
check is `scripts/check_ym_p408_operator_congruence.py`; it validates the
target `T = L^*`, `T^*T = C` construction only, not the interacting source
identification.

The concrete constructor `physicalFeatureCalibrationToTransferCurlSquare`
also reuses the existing `p33AsConfiguredTangent` coordinate map. Thus the
square no longer needs an independently supplied curl tangent, feature, or
cost: for an actual calibrated P33 field those are definitionally the literal
configured Wilson curl. Its remaining source-side premise is the exact energy
equality between that curl norm and the calibrated Wilson quadratic.

The audit also recovered the existing same-background producer in
`BalabanP33LiteralPhysicalPerturbationAdapterExact.agda`: its
`literalHessianCoerciveFromSamePhysicalPerturbation` theorem computes the
literal Wilson/gauge/constraint Hessian from one background and one physical
perturbation and applies the signed P33 floor. This removes the earlier broad
concern that the physical Hessian was merely an unrelated scalar. The precise
remaining representation weld is now the typed realization of that computed
literal Hessian as the `PhysicalSU2MatrixHessian` energy used by the P.408/KKT
calibration, followed by the relative `M + epsilon` reserve. The existing
same-background theorem is therefore a forward-edge source, not yet the
complete transfer-to-curl inhabitant.

The calibration-side theorem `physicalWilsonQuadraticEqualsHessianEnergy` and
the constructor `physicalFeatureCalibrationToTransferCurlSquareFromHessian`
now make the reduction explicit: the remaining square premise is exactly the
same-witness equality between the calibrated background Hessian energy and
the literal curl norm. No independent Wilson/KKT scalar equality remains.

The non-flat route is now represented separately by
[`BalabanP408WilsonBackgroundCurlDecompositionExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonBackgroundCurlDecompositionExact.agda):
`backgroundEnergyEqualsCurlPlusDefect` proves the exact affine identity
`background Hessian = flat curl + signed Wilson defect`. This is the proper
physical forward edge for a moving background; the defect remains signed and
must be bounded by the same `M + epsilon` budget before promotion.

`BidiPhysicalWilsonBackgroundMiddle` now consumes that affine identity,
accepts the signed forward reserve, and transports it through the calibrated
Wilson quadratic to the P.408 feature Gram. The backward transfer edge is
therefore shared with the curl square; the only uninhabited input is the
actual same-witness signed reserve (including its moving marks and literal
normalization).

`indexedPhysicalWilsonToBackgroundMiddleAt` reuses an existing indexed
physical producer at a cutoff. Its calibration and field equalities are
explicit, and its signed forward reserve is derived from the producer's
existing `physicalFloorAt` plus the affine decomposition. This is the
family-level hyperfabric join; it adds no alternate norm or hidden witness.

### First terminal-consumer BIDI junction

The next consumer is now wired at the correct boundary in
`BalabanP408WilsonTerminalHessianBidiExact.agda`.  The record
`P408TerminalHessianBidi` requires one calibrated physical Wilson feature,
one transfer/curl square, and one literal P.33 second-variation jet.  It also
requires explicit equality of the physical field and explicit equality of the
physical Hessian energy with the literal terminal Hessian.

Its three checked surfaces are:

* `terminalHessianForwardEdge`: the P.33 floor reaches the P.408 transfer
  cost;
* `terminalHessianBackwardEdge`: the same P.33 floor reaches the literal
  terminal Hessian;
* `terminalHessianBidiWeld`: both edges meet at the same transfer/Hessian
  scalar middle.

This is the right point to begin terminal BIDI.  It is not a Clay promotion:
the record is conditional until the same-witness physical feature calibration
and literal Hessian-energy equality are inhabited.  The later terminal
contracts remain separate: finite propagator, uniform RG, interacting measure,
continuum OS, Hamiltonian mass gap, and all compact simple groups.

The `SelectedP408TerminalHessianInput` adapter now reuses
`SelectedBackgroundFiniteCoercivity.selectedLiteralSecondVariation` directly.
It fixes the selected perturbation, physical field, transfer square, and
literal jet as one object.  The only remaining input at this junction is the
explicit calibrated-matrix-energy equals selected-literal-Hessian equality;
the adapter does not duplicate or weaken that requirement.

The finite representation side is now implemented in
`BalabanP33PhysicalOperatorMatrixRepresentationExact.agda`.  Its
`operatorMatrixApplyExact` theorem uses the existing literal Kronecker basis
and selector, while `quadraticOperatorToPhysicalMatrixHessian` constructs the
matrix Hessian consumed by the P.408 calibration from a physical quadratic
operator.  The remaining physical producer is therefore sharply typed: it
must supply the actual Hessian operator, its basis expansion, the equality of
its quadratic form with the selected literal jet, and the P.33 floor.  No
arbitrary matrix or free scalar can satisfy the route by naming alone.

The terminal junction has also been tightened to a witness-local floor.  The
new `physicalFeatureGramCostHasP33FloorAtWitness` and
`physicalP33FloorAtWitness` fields accept coercivity on the selected physical
tangent only.  This matches `SelectedPhysicalTangentHessian` and avoids the
invalid promotion of a constrained-tangent estimate to a global full-carrier
matrix bound.

The actual scalar terminal consumer is now joined in
[`BalabanP408WilsonTerminalConsumerBidiExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonTerminalConsumerBidiExact.agda).
`P408TerminalConsumerInput` retains the P.33 theorem's mean-zero,
gauge-residual, constraint-residual, and signed coupled-remainder premises on
the literal field and jet carried by the same BIDI witness.  Its backward edge
calls `literalHessianCoerciveAtOneThirtySecond`; its forward edge and middle
weld reuse the canonical terminal transfer square.  This closes the scalar
terminal-consumer junction without claiming the stronger global
`PhysicalSU2MatrixHessian` producer needed by the finite projected Hamiltonian.
The constructor `selectedP408WilsonTangentToTerminalConsumer` now inhabits
this consumer from the existing selected-background route: it combines the
selected Wilson and gauge lower bounds through the existing boundary-assisted
signed remainder theorem and transports the selected mean-zero and exact
residual witnesses without changing the field or jet.

The next consumer boundary is represented by
[`BalabanP408WilsonProjectedHamiltonianBidiExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonProjectedHamiltonianBidiExact.agda).
Its shared middle is the projected Hamiltonian quadratic evaluated on the
encoded terminal field.  The forward edge transports the scalar terminal
floor into that middle; the backward edge consumes the existing projected
domain floor.  Matrix symmetry, projected-domain membership, and the
same-object projected-energy equalities remain explicit inputs, so this
adapter identifies the exact global physical producer still required rather
than silently manufacturing it.

The matrix/inverse representation boundary is now paid by
[`BalabanP33PhysicalMatrixCarrierExact.agda`](../../DASHI/Physics/YangMills/BalabanP33PhysicalMatrixCarrierExact.agda).
It packages the existing complete physical Kronecker selector as a
`FiniteRationalCoordinates` carrier and proves that generic matrix application
is the same finite sum as the physical matrix application.  This removes a
carrier mismatch from the downstream inverse route; it does not supply the
missing physical Hessian matrix or its inverse certificate.

The finite Green consumer is now attached in
[`BalabanP408WilsonProjectedGreenBidiExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonProjectedGreenBidiExact.agda).
It indexes the existing rational inverse certificate by the projected matrix
of the same P.408 witness and derives both left and right finite Green
identities through the canonical physical carrier.  The inverse certificate
itself remains an explicit physical input; no inverse is inferred from the
coercivity floor alone.

The next finite-decay handoff is represented by
[`BalabanP408WilsonPhysicalCombesThomasBidiExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonPhysicalCombesThomasBidiExact.agda).
It joins the projected matrix to the existing physical Combes--Thomas
endgame, retaining one Hessian, one Green matrix, the inverse-certificate
identification, and the endgame's coercivity/right-inverse package.  The
resulting backward edge is the fixed-side kernel-decay theorem; scale-uniform
RG decay remains a separate downstream obligation.

`SelectedP408WilsonTangentInput` now feeds that floor from the existing
`selectedPhysicalWilsonHessianOneThirtySecond` theorem.  Its constructor
reuses the selected radius, signed Wilson-local estimate, and constraint
tangent; `selectedTangentTotalEqualsWilson` supplies the backward literal
Hessian equality.  The remaining P.408-side premises are consequently just
the calibrated transfer square and its same-witness energy identification.

The background route was corrected in the same pass: non-flat witnesses now
use `PhysicalWilsonBackgroundTransferSquare`, which stores transfer cost,
flat curl cost, background Wilson energy, and signed defect separately.  The
old curl square remains the flat/identity specialization; it is no longer
used as if background energy equalled flat curl energy.

The terminal consumer now uses the neutral `P408TerminalTransferSquare`
interface, with explicit adapters from both flat and background squares.  The
selected tangent route therefore carries the corrected non-flat square all the
way into the terminal Hessian BIDI instead of silently reverting to the flat
specialization.

`physicalFeatureCalibrationToBackgroundTransferSquare` now constructs the
background square canonically from an existing physical feature calibration.
Its background energy is the calibrated Wilson quadratic, while the literal
curl carrier remains a separate field.  No curl/background equality is
requested; the signed background decomposition is the only subsequent join.

`selectedP408WilsonTangentToTerminalBidi` now uses that canonical constructor
internally.  The selected terminal producer no longer accepts a second square
choice, eliminating a remaining witness-drift path.

The indexed background compiler now follows the same rule: it derives the
square from `featureAt cutoff` and accepts only the background-energy and
physical-field equalities for the supplied decomposition.  The indexed
producer therefore has one canonical transfer carrier at each cutoff.

### Bidi middle compiler — current continuation

`BalabanP408PhysicalWilsonReserveReductionExact.agda` now exposes
`BidiPhysicalWilsonP408Middle`. This is the shared indexed object required by
the forward/backward method: the Wilson edge proves
`grossMargin * D <= middleCost`, while the P.408 edge proves
`middleCost <= gramCost`. `bidiPhysicalWilsonToP408At` composes those edges
without identifying the curl carrier with the complementary-arc Gram.

The adapter `physicalWilsonCalibrationToBidiMiddle` closes the junction when
the stronger same-object calibration is supplied. The exact regression is
`scripts/check_ym_bidi_wilson_middle.py`. The compiler is therefore paid; the
remaining physical obligation is specifically an inhabitant of the two edge
fields on the literal moving witness, not another algebraic or pseudoinverse
lemma.

The score branch also carries `M`, `epsilon`, and the exact field
`markedNormalization ≡ M + epsilon`, with the explicit projection
`physicalScoreFeatureWeldUsesLiteralNormalization`.  Its division-free
consequence is therefore literally
`(delta * (M+epsilon)) * C <= response^2`; this closes the denominator
plumbing at the shared middle without asserting the physical score floor.

### One-feature score hyperfabric — current continuation

The OG4 metric comparison supplies a second bidi route. The new
`PhysicalScoreFeatureWeld` surface in
`BalabanP408PhysicalWilsonReserveReductionExact.agda` treats the literal
centered score as the one feature. When its response and Gram diagonal are
both `E`, the actual transport cost satisfies `C <= 4E`. Together with the
scaled physical floor `4 delta D <= E`, the exact division-free inequality
`(delta D) C <= E^2` follows. For positive `C`, this is precisely
`delta D <= m^T C^dagger m` for the scalar feature.

This is a genuine forward-to-middle/backward weld and does not identify the
curl Gram with the P408 Gram. The remaining physical admission is now sharply
named: prove that the literal moving seam score is an allowed feature for OG4,
that its response/Gram slots are the same `E`, and that the actual `C <= 4G`
comparison applies uniformly on the witness. The exact finite regression is
included in `scripts/check_ym_bidi_wilson_middle.py`.

The score branch now also has an explicit terminal-consumer constructor:
`physicalScoreFeatureToBidi` takes one score weld per cutoff, a common reserve
floor, the score-Gram-to-physical-gap edge, and the existing terminal/list
receiver on that same family. Its forward projection composes
`commonFloor <= delta*(M+epsilon)-residual <= response^2/C <= physicalGap`;
its backward projection is the literal pullback floor. This is the completed
score-to-transfer hyperfabric join, not a physical score admission theorem.

The sibling Lean CSK10 owner was re-audited before extending this surface.
Its `CSK10PhysicalInsertionSpanBridge` carries the stronger Ward-frame data
`alpha`, `beta`, variational response certificate, feature-to-dual edge, GB3
receiver, and literal normalization. The Agda counterpart now proves the
rational relative coefficient `alpha^2/beta` by positive-factor cancellation
and exposes `csk10InsertionSpanToBidi`, whose forward edge reaches the physical
gap while its backward edge remains the same terminal/list pullback. The span
and conditional-insertion propositions remain explicit physical inputs; the
bridge is a formal transport theorem, not a claim that CSK10 has supplied the
uniform Wilson estimate.

## Typed span to terminal consumer — 17 December 2026

The Agda surface now mirrors the sibling typed-span boundary.  The
`CSK10TypedConditionalInsertionSpan` record carries state and mark spaces, a
finite marked-plaquette list, the elementary-plaquette basis, coefficients,
and the pointwise physical-insertion equality.  Its span field is an explicit
finite coefficient-times-basis sum.  `CSK10TypedResponseIdentification`
derives the inserted-score response by congruence from that same object.
`CSK10TypedPhysicalInsertionBridge` transports those typed equalities with
the literal `D = M + epsilon` normalization, response/variance/Gram
inequalities, and moving, normalization, and ordered-limit residuals into the
existing scalar bridge.  The explicit projections
`csk10TypedBridgeLiteralNormalization` and
`csk10TypedBridgeResponseIsInserted` keep those identities attached before
the legacy adapter combines only the residual fields needed by its older
consumer.

`CSK10TypedInsertionSpanBidiInput` adapts one indexed typed family to the
existing terminal transfer consumer.  Its
`csk10TypedBridgeTerminalBidi`, `csk10TypedBridgeTerminalForwardEdge`, and
`csk10TypedBridgeTerminalBackwardEdge` are the explicit forward → shared
middle → backward joins.  This closes the representation/interface gap at
the terminal consumer; it does not manufacture the physical family.  A
common positive reserve and the Wilson same-witness fields remain open, so
both Clay flags remain false.

## Real-Wilson terminal-consumer junction — 17 December 2026

The real source-facing carrier now exposes the missing cross-boundary BIDI
surface as `OriginalWilsonRealTerminalConsumerBidiInput` in
`BalabanP408OriginalWilsonRealMarkedCarrierExact.agda`.  It accepts one
indexed `P408TerminalConsumerInput` per cutoff and requires, separately:

* equality of the terminal literal field with the physical field carried by
  the real Wilson producer;
* equality of the real physical gap with the P.33 witness floor; and
* the existing original-Wilson seam response and `M+epsilon` reserve through
  the embedded `OriginalWilsonRealTerminalBidiInput`.

The reserve now retains the actual original state and marked plaquette, with
`sameWitnessSourceResponseIsOriginalMark` identifying the response with that
literal source mark.  The terminal field is consequently required to be an
explicit projection of that retained state, rather than an independently
chosen finite field with an equal norm.

The derived `realTerminalConsumerForwardEdge`,
`realTerminalConsumerMiddleIdentity`, and
`realTerminalConsumerBackwardEdge` now form the literal forward → shared
middle → backward join.  This removes the previous ambiguity between the
generic transfer BIDI and the P.33 terminal consumer without identifying
objects by equal norms alone.  It is an interface weld, not a physical
producer: the field equality, gap equality, and the underlying uniform
same-witness reserve remain the exact P0 obligations.

## Producer audit — 17 December 2026

The source audit checked the existing physical producers before opening a new
route. The remaining P0 is the conjunction of two independent source-owned
inputs:

1. `SUNPeriodicLinks` must be mapped to the literal P.33 physical SU(2)
   tangent field on the retained witness, with response and norm/energy
   commutation. `YMClayE1A3OriginalFiniteCoordinateProjectionExact.agda`
   supplies only a finite list of group-valued original link entries; it does
   not supply Lie coordinates or a P.33 field map.
2. The selected-background W-local construction must supply the certified
   four-owner enclosures consumed by
   `BalabanSelectedBackgroundCertifiedLiteralPlaquetteProducerExact.agda`,
   together with the moving-mark response and literal `M+epsilon` relation.
   `BalabanP33UniformSelectedMinimizerJointProducerExact.agda` and
   `BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda`
   remain reducers over those inputs, not constructors for them.

The existing same-background Hessian theorem closes the algebra after these
inputs are inhabited. It cannot create either input. Therefore no further
adapter or conditional record is an acceptable P0 change: the next producer
must inhabit both obligations on the identical original witness and then
feed `OriginalWilsonRealTerminalConsumerBidiInput`.

## Dual-visibility audit — 17 December 2026

The forward/backward review was run against the actual finite
Moore--Penrose surface rather than against scalar names. The exact audit
[`check_ym_p408_dual_visibility.py`](../../scripts/check_ym_p408_dual_visibility.py)
passes 32 rational assertions. It verifies the finite implication

`m = Lh`, `C = LLᵀ`, `h ∈ im(Lᵀ)`, and `δD ≤ hᵀh`
`⟹ δD ≤ mᵀC⁺m`.

It also contains three exact negative controls: P.33 energy without response
factorisation, response factorisation with a different feature metric, and a
physical tangent with an invisible component outside `im(Lᵀ)`. Each satisfies
the corresponding weaker premises while falsifying the P.408 reserve. Thus
P.33 alone, CSK10 insertion algebra alone, or the existing KKT pseudoinverse
API alone cannot close P0.

The accompanying map is
[`YMClayP408DualVisibilityGap.svg`](../visualizations/YMClayP408DualVisibilityGap.svg).
The next producer is therefore exact and bounded: on the retained original
Wilson state it must prove the CSK10 response factorisation, the feature-metric
identity, adjoint-range membership, and the literal moving-mark residual
budget. Once those four source-facing fields exist, the existing finite KKT
theorem and terminal BIDI consume them without another adapter.

## Same-witness scalar weld — 17 December 2026

The scalar requirement inside that producer is now isolated. Write

`R = grossMargin * (M + epsilon) - residual`,
`P = same-witness physical dual pairing`,
`C = literal projected Gram cost`, and
`N = squared norm of that same dual probe`.

The exact ordered-field implication is

`0 < R, R <= P, P^2 <= C*N, N <= R  ==>  R <= C`.

`scripts/check_ym_p408_normalized_probe.py` checks this over exact rationals,
including the literal moving `M+epsilon` normalization. Its negative control
shows that the weaker existing form `N <= beta*(M+epsilon)` does not close
`R <= C` when `beta` is not itself bounded by the reserve. Consequently the
remaining P0 construction is concrete: on the retained original-Wilson
witness, construct the physical dual probe with `N <= R` (or prove an
equivalent sharper cost-normalized identity), while retaining moving marks,
all residuals, and the literal normalization. No renamed metric or additional
conditional adapter can discharge that source obligation.

## Original-source asset audit — 17 December 2026

The original-Wilson side is not missing its state or marks. The existing
source modules already provide, on the actual finite Wilson--Gibbs law:

* `YMClayOriginalWilsonTwoPlaquetteMarkedSourceExact.agda`: literal positive
  plaquette marks, gauge invariance, and the same two-mark normalized source;
* `YMClayOriginalWilsonNativeMarkedPushforwardExact.agda`: the full marked
  fine-link partition and native pushforward, with literal `M+epsilon`
  normalization retained; and
* `YMClayOriginalWilsonFiniteTwoSourceJetExact.agda`: source directions as
  the actual original observables and their finite normalized covariance jet.

These are source-backed DASHI reconstructions of the finite Wilson law, not
the missing P.408 estimate. The remaining construction is the dynamic square
between those assets and the P.408 middle:

```text
original Wilson transfer K_t
  -> complete conditional seam insertion g = dot(K^L)/K^L
  -> physical P.33 projected score / Ward span
  -> same-witness response, probe variance, and Gram certificate
  -> delta_G (M+epsilon) <= m^T C^dagger m.
```

The next source theorem must identify the complete half-endpoint and
interior-insertion score with the physical Ward span on the same marked state.
Endpoint action derivatives or the already-paid two-source covariance jet do
not establish that identity. This removes the false “missing state” branch
from the work queue and leaves the transfer-to-P.33 visibility construction
as the sole P0 target.

## Score-coordinate same-object route — 18 December 2026

The cleanest remaining specialization is now explicit. Let `h` be the
physical score-coordinate vector on the retained original witness, let `C` be
its literal same-witness feature Gram, and define the signed seam response by
`m = C*h`. Then `m` is automatically in `range(C)` and the exact finite
Moore--Penrose identity is

`m^T C^dagger m = h^T C h`.

This avoids identifying the P.408 Gram with an unrelated curl metric. The
exact singular/full-rank rational controls are in
`scripts/check_ym_p408_score_coordinate_route.py`. The physical producer must
still prove, on the original Wilson state and moving mark, that the complete
half-endpoint/interior seam insertion really gives `m = C*h`, and that the
Haar/Fisher score identity identifies `h^T C h` with the P.33 projected
Wilson Hessian. Once those two same-object identities and the existing P.33
floor are inhabited, the target reserve follows through the already-paid
finite feature bridge.

## Actual Wilson insertion-map instantiation — 18 December 2026

The finite Wilson-geometry side is now instantiated rather than represented
only by an abstract matrix name. `scripts/check_ym_p408_original_wilson_score_weld.py`
builds the exact linear map `L` from a finite positive transfer `K` in the
original Wilson transfer geometry to

`dot(K^L) = (O K^L + K^L O)/2 + sum(r=1..L-1) K^r O K^(L-r)`.

For the same witness it selects `h = Lᵀ z`, forms the literal response
`m = Lh` and feature Gram `C = LLᵀ`, and checks the range and
Moore--Penrose identity against the Wilson tangent norm. The fixture also
retains a moving mark derivative and literal `D = M + epsilon`; 62 exact
rational checks pass. This closes the finite transfer-insertion realization
of the score-coordinate route and is source-attributed to Wilson and Penrose.
This remains a finite transfer regression, not an inhabitant of the full
group-valued Wilson Gibbs source.

It does not promote P0: the remaining source theorem is now the uniform
physical identification of this actual Wilson tangent norm with the projected
P.33 Hessian, including the positive relative floor and all moving-mark
residuals. That theorem must still be constructed on the original family,
not inferred from the finite regression.

The same regression now includes the flat P.33 anchor: for explicit rational
SU(2) Lie tangents, the second Wilson variation of the unit-background
plaquette equals the squared discrete curl. This is the finite physical
projection at the flat endpoint. It does not identify the interacting
group-valued marked transfer with the non-flat projected P.33 Hessian; that
lift, together with its signed defect and uniform relative budget, remains the
source theorem to construct.

The native finite-state half is also now checked by
`scripts/check_ym_p408_native_su2_background_projection.py`: 45,056 exact
checks embed the original side-four Q8 Wilson state into the rational SU(2)
P.33 background carrier, preserve every plaquette word, unit norm, and gauge
covariance on the same state. This is a finite SU(2)-subgroup projection, not
the continuous Haar or all-compact-group result. The remaining lift is
therefore specifically continuous-Haar/group coverage plus identification of
the transferred tangent response with the P.33 Lie tangent, followed by the
uniform signed defect budget.

The local Haar/Fisher square is now checked by
`scripts/check_ym_p408_haar_score_hessian.py`: exact S³ moments, tangent Ward
integration by parts, normalized source Hessian `= C`, same-witness response
`m = C h`, and moving-mark differentiation all pass 32 symbolic checks.
This supplies the one-link Haar identity needed by the score-coordinate route.
It remains to transport it through the full original Wilson transfer and its
cutoff-dependent marked state; the local identity alone does not provide the
uniform physical reserve.

The same checker now adds the literal flat P.33 curl map as the feature map.
For an adjoint-range tangent it verifies the dual cost
`mᵀ C† m` equals the physical curl/Wilson quadratic on that identical
witness, and verifies one positive normalized reserve. The expanded regression
passes 65 exact rational checks. This is the terminal flat square, not the
cutoff-uniform interacting Wilson estimate; the non-flat transfer-to-curl
transport and its signed moving-mark budget remain unproved.

## Signed-center relative weld — 18 December 2026

The next route is now recorded independently of CSK10 in
`scripts/check_ym_csk12_signed_center_relative.py`.  It checks the exact
rank-two Gram-determinant cancellation, the signed centered-pairing Cauchy
bound, literal `epsilon` regularization, and the moving-mark decomposition
before any absolute-value budget is taken.  Thirteen exact rational checks
pass.  This preserves the cancellation needed for a relative estimate; it
does not claim the missing Wilson cutoff-uniform insertion bound.

The sibling Lean bridge audit also confirms that `markedDToBond`, physical
Hessian-to-response, and `sameNormalization` remain uninstantiated producer
fields.  The next physical construction must therefore attach this signed
center directly to the original Wilson transfer and prove the common
`M+epsilon` comparison, rather than populate another conditional bridge.

## Product-Haar noncommutative Wilson weld — 18 December 2026

The one-link identity has now been lifted to an exact two-link,
noncommutative Wilson commutator plaquette in
`scripts/check_ym_p408_product_haar_wilson_weld.py`.  The regression uses the
product SU(2) Haar moment functional, a finite Wilson tilt, literal link and
plaquette marks, a cross-link tangent-score slice, the normalized source
Hessian, the same-witness factorization `m = C*h`, and the derivative of a
moving mark under the same normalized law.  Seven exact symbolic checks pass.

This is the first direct transfer-side product-Haar weld in the current
workset.  It closes the local forward-to-middle square for a genuinely
noncommuting plaquette slice; it does not claim the full lattice theorem.  The
remaining terminal weld is still exact and specific: transport this
same-object score/Hessian identity through the original cutoff-dependent
marked Wilson family, identify its physical tangent image with the projected
P.33 curl carrier, and prove the positive relative reserve against the literal
`M + epsilon` normalization with moving marks and residuals.  No Clay flag is
promoted by this finite regression.

## Same-witness signed response/Gram middle — 18 December 2026

`scripts/check_ym_p408_same_witness_signed_response_gram.py` now constructs
the finite shared BIDI middle directly from the original Wilson insertion
operator.  With marked diagonal measure `W`, it forms `C = L W Lᵀ`, chooses
the signed witness in `range(Lᵀ)`, and checks the literal response `m = C z`.
Thus `C C† m = m` and `mᵀ C† m = hᵀ W h` are exact identities, including
singular Gram cases.  The regression also retains the literal `D = M +
epsilon`, its moving derivative, the moving response, and the zero-mean
centered mark pairing.  Ninety-six exact rational checks pass across two
finite transfer families.

This pays the algebraic same-object middle and removes the need for another
feature-name adapter.  It is still finite: the remaining P0 construction is
the cutoff-uniform physical transport of this Wilson tangent into the
projected P.33 curl/Hessian, with the signed moving-mark residual budget and
positive reserve relative to the same `M + epsilon`.

## Non-flat physical projection audit — 18 December 2026

`scripts/check_ym_p408_nonflat_physical_projection.py` uses the same rational
four-link SU(2) tangent for the non-flat Wilson plaquette jet, the flat P.33
curl carrier, and the background defect.  Twenty-two exact checks pass,
including the signed decomposition
`H_W(A;h) = H_W(1;h) + defect(A;h)` and the singular-Gram range identity.

The regression also records a necessary negative control: the transfer tangent
dual cost and the flat curl quadratic are distinct on the selected range
witness away from the flat anchor.  Therefore the missing producer cannot be
replaced by a scalar rename or by the already-paid flat identity.  The exact
remaining physical construction is the cutoff-uniform Wilson-to-P.33
transport on this same tangent, followed by the signed moving-mark
`M+epsilon` reserve and selected-family lower bound.

## Signed residual reserve weld — 18 December 2026

`scripts/check_ym_p408_signed_residual_reserve.py` adds the exact reserve
calculation needed after the physical transport.  For the same marked Wilson
Gram it expands the pseudoinverse cost of `m = m0 + r` with `m0 = Cz` and
`r = Cy`, retaining the signed cross term.  A base floor relative to literal
`D=M+epsilon`, together with a signed residual allowance, is then shown to
imply `deltaG*D <= mᵀC†m` on that same witness.  Forty exact rational checks
pass across five transfer lengths, including singular-range projection and
moving-mark centering.

This closes the arithmetic reserve join.  The remaining physical inputs are
now sharply stated: prove the cutoff-uniform base Wilson/P.33 floor and prove
the signed residual allowance for the original moving marked state.  Neither
may be supplied by the finite fixture or by an absolute-value budget.

## Native Q8 original-Wilson physical witness — 18 December 2026

`scripts/check_ym_p408_q8_original_signed_physical_witness.py` lifts the
same-witness response beyond an abstract positive matrix to the native Q8
subgroup of SU(2).  It enumerates the four-link original Wilson state with
literal rational Wilson weights, computes the score covariance and signed
response, retains the moving mark and partition drift, and evaluates the
Wilson Hessian, flat curl, and non-flat defect on the same tangent.  Eight
exact rational checks pass, including the singular covariance range and
`mᵀC†m` identity.

This is the finite physical anchor for the remaining producer.  The required
lift is now explicit: continuous Haar/all-group transport, uniform control in
the cutoff family, and the signed residual allowance must preserve this same
state/tangent identification.

## Continuous local Haar fibre audit — 18 December 2026

The existing `scripts/check_ym_continuous_axial_haar.py` was rerun as the
local continuous-Haar leg of the physical route: 7,296 exact source-formula
and interval checks pass, including arbitrary frozen complements, the
noncommutative plaquette expansion, normalized Haar moments, and covariance
interval transport.

Its signed output is informative for the terminal estimate: the raw local
covariance changes sign for admissible complements and can approach zero.
Therefore conditional Haar positivity alone cannot pay `delta_G`; the
selected physical tangent must supply a uniform nonzero signed projection,
with its moving-mark residual retained. This is a sharper physical
requirement, not a replacement of the original Wilson state.

## Normalized Q8 scale repair — 18 December 2026

The Q8 fixture initially used the raw partition `Z` as the marked
normalization while comparing it with a scale-free physical bond norm.  That
was a dimensional defect in the verification surface, not evidence for or
against the physical estimate: rescaling every Haar weight rescales the raw
Gram and partition but must not rescale the physical tangent norm.

The fixture now divides the literal Wilson weights by the same original
partition before forming the score Gram, signed response, action drift, and
Wilson Hessian.  It checks the normalized `D=1+epsilon` reserve against both
the physical bond norm and the Wilson Hessian floor.  Eleven exact rational
checks pass.  This repairs the finite witness's normalization invariant, but
does not promote it: the cutoff-uniform continuous-Haar and moving-mark
transport remain the producer obligations.

## Slow-witness P.33-to-`M+epsilon` transport — 18 December 2026

The backward GB1 slow-witness relation supplies `E <= rho D`, while the
literal BC5 geometry has `M = D + E/4`.  With a regularizer budget
`epsilon <= eta D`, the exact common-witness implication is

`delta * (1 + rho/4 + eta) <= p` and `p D <= V`
`implies delta * (M + epsilon) <= V`.

This is implemented in
[`BalabanP408SlowWitnessP33TransportExact.agda`](../../DASHI/Physics/YangMills/BalabanP408SlowWitnessP33TransportExact.agda)
and checked independently by
[`check_ym_p408_slow_witness_p33_transport.py`](../../scripts/check_ym_p408_slow_witness_p33_transport.py),
with 70 exact rational checks.  It removes the denominator-scale mismatch
from the P0 weld.  It does not supply `pD <= V`: the actual cutoff-uniform
original-Wilson physical projection, signed response, and residual allowance
remain to be inhabited on the same witness.

The slow-witness module now also exposes
`slowWitnessP33ToLiteralWithResidual`. It transports the same floor while
retaining an explicit nonnegative signed residual, so the result has the
shape consumed by `OverlapGramCostBidiInput` rather than silently dropping
the loss term. The exact regression passes 70 checks. This closes the
denominator-plus-residual arithmetic sub-weld; it still requires the actual
cutoff-uniform Wilson/P.33 floor and literal Gram-response producer.

## Signed curl-reserve BIDI middle — 18 December 2026

The forward/backward join is now isolated as one exact intermediate object in
[`BalabanP408WilsonSignedCurlReserveExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonSignedCurlReserveExact.agda).
For one physical Wilson witness it combines

`p * ||h||² <= flatCurl(h)` and `-e * ||h||² <= WilsonDefect(A,h)`

to obtain `(p-e) * ||h||² <= WilsonSecondVariation(A,h)`.  The rational
P.33/Wilson margin is `1/32 - 13/196608 = 6131/196608 > 0`, checked by
[`check_ym_p408_signed_curl_reserve.py`](../../scripts/check_ym_p408_signed_curl_reserve.py)
with 38 exact checks.

This is the BIDI middle, not a completion claim.  The remaining producer
obligations are now exactly: (i) instantiate the flat-curl floor on the
projected physical field with the literal moving normalization, (ii) supply
the same-witness Wilson defect estimate, and (iii) transport this resulting
physical energy reserve through the existing original-Wilson Gram identity
while retaining the signed response residual.

The first of those obligations now has a concrete gauge-kernel route.  The
new theorem `physicalFlatCurlFloorFromGaugeKernel` uses the existing
componentwise mean-zero Poincaré floor, the exact periodic Hodge/open-reference
identity, and the existing signed background-gauge estimate.  When the
covariant gauge first energy vanishes on the physical constraint kernel, the
flat divergence costs at most `64 rho ||h||²`; with `rho=1/8192` this gives
`(1/16-64 rho)=7/128` for the flat curl.  Combining it with the existing
same-background Wilson defect bound gives the explicit Wilson reserve
`10739/196608 ||h||²`.  The Python regression now checks this route as well.

This materially advances the forward edge, but it does not yet identify the
resulting Wilson quadratic with `mᵀC†m`; the local signed Wilson producer and
the marked Gram/response transport remain required.

## P.33 total-Hessian versus original-Wilson Gram control — 18 December 2026

The existing P.33 consumer must not be identified with the original-Wilson
Gram merely because both are called physical Hessians.  The exact negative
control [`check_ym_p408_total_hessian_not_wilson_gram.py`](../../scripts/check_ym_p408_total_hessian_not_wilson_gram.py)
uses a mean-zero longitudinal side-four mode: its bond norm and divergence
energy are positive, its flat Wilson curl is zero, and a Hodge/P.33 floor can
hold only through the gauge/divergence term.  The same floor is false for the
original-Wilson curl Gram.

Accordingly the P0 producer must now expose one of two genuine same-object
facts: the selected physical score is co-closed so the curl controls its norm,
or the P.408 Gram is enlarged to include the gauge score and its moving-mark
response.  The current original-Wilson Gram surface supplies neither fact;
this control prevents a false promotion through the total-Hessian consumer.

## Physical same-witness BIDI middle — 18 December 2026

The exact forward/intermediate/backward junction is now represented by
[`YMClayP408PhysicalSameWitnessBidiExact.agda`](../../DASHI/Physics/YangMills/YMClayP408PhysicalSameWitnessBidiExact.agda).
Its single `PhysicalSameWitnessBidi` object retains the existing literal
`M+epsilon` normalization, moving/normalization/collective/ordered-limit
residual ledger, physical quadratic, and literal `m^T C^dagger m` cost on one
indexed witness.  Its theorem constructs `gramVisibilityAt` from the physical
floor and the exact quadratic-to-Gram equality; no witness or metric is
changed between the two edges.

The exact scalar and singular-response regression is
[`check_ym_p408_physical_same_witness_bidi.py`](../../scripts/check_ym_p408_physical_same_witness_bidi.py).
This closes the BIDI reduction, not the source producer: the remaining P0
inhabitation is exactly the original-Wilson construction of the two fields
`physicalFloorAt` and `gramCostIsPhysicalQuadraticAt` uniformly in cutoff.
No Clay completion flag is changed by this interface weld.

## Original-Wilson conditional-score carrier — 18 December 2026

The finite source-side construction is now exercised directly by
[`check_ym_p408_original_wilson_conditional_score_gram.py`](../../scripts/check_ym_p408_original_wilson_conditional_score_gram.py).
For the literal finite transfer `P = K^L K^L` and its full endpoint/interior
derivative `Q`, the script forms the original endpoint law, the conditional
score `g = Q/P`, and the centered endpoint-indicator Gram. Exact arithmetic
proves `m = C h`, the singular range condition, and
`m^T C^dagger m = h^T C h = Var(g)` for multiple noncommuting fixtures. It
also differentiates the same Gram under a signed moving mark, retaining the
normalization derivative, and the explicit endpoint-plus-all-interior CSK10
insertion formula; 200 exact checks pass.

This identifies the physical route: the P.408 feature map must be the
conditional original-Wilson score carrier (or a proved isometric projection of
it), and the projected physical P.33 tangent must be its coordinate vector.
The existing Agda feature-Gram theorem already proves the finite
Moore--Penrose step once those source equalities are supplied; no completion
flag is changed by the finite source regression alone.

## Finite same-object reserve sweep — 17 December 2026

[`check_ym_p408_q8_original_signed_physical_witness.py`](../../scripts/check_ym_p408_q8_original_signed_physical_witness.py)
now sweeps three positive rational Wilson tilts on the same native Q8 state
space, tangent, moving mark, and Wilson insertion.  For each tilt it recomputes
the normalized score Gram and the centered marked response, verifies
`m = C h`, and computes the literal reserve
`m^T C^dagger m / D`; 19 exact checks pass.  The minimum over this finite tilt
family is positive and is explicitly compared with the same literal `D`.

This is the first executable producer-shaped reserve, but its quantifiers are
finite: Q8 replaces continuous SU(2), one plaquette replaces the cutoff
family, and no uniform residual budget is proved.  It therefore supplies a
reusable calibration/diagnostic for the target inequality, not the missing
Clay theorem.  The next source obligation remains the same one: lift this
score-to-curl identification and positive relative floor to the actual
cutoff-indexed Wilson family while retaining the moving normalization.

## Local SU(2) Fisher/Hessian weld — 17 December 2026

The one-link conditional identity is now named in
[`BalabanP408SU2ConditionalFisherHessianExact.agda`](../../DASHI/Physics/YangMills/BalabanP408SU2ConditionalFisherHessianExact.agda).
Its source-facing premise is the divergence-free Haar integration-by-parts
identity for `X_i(q_i exp(kappa q_0))`, namely
`kappa E[q_i^2] = E[q_0]`.  The module derives, on the same conditional law,
literal score Fisher variance `kappa^2 E[q_i^2] = kappa E[q_0]`, and transports
any local physical floor to the local score Gram.

[`check_ym_p408_su2_fisher_hessian_weld.py`](../../scripts/check_ym_p408_su2_fisher_hessian_weld.py)
checks the pointwise tangent calculation, the Fisher/Hessian substitution,
componentwise physical assembly, and the normalized moving-mark quotient rule
with 4 exact symbolic checks.  This is a genuine local source weld, not a
global completion: the remaining theorem is the simultaneous-link
martingale/P.33 projection with signed cross terms and a cutoff-uniform
`M+epsilon` residual budget.  No Clay flag changes here.

The companion product-Haar regression
[`check_ym_p408_product_haar_wilson_weld.py`](../../scripts/check_ym_p408_product_haar_wilson_weld.py)
now checks the same identity for a noncommuting two-link Wilson plaquette and
a simultaneous tangent: the pointwise divergence term converts the literal
score Fisher density into the Wilson second-variation density, while the
existing moving-mark/source-Hessian checks remain on that same law.  It passes
10 exact symbolic checks.  This closes the continuous one-plaquette source
identity; it does not close the full-lattice transfer projection, whose
conditional seam score can lose information under endpoint marginalization.

## Same-witness variational join — 18 December 2026

The Q8 original-Wilson producer now makes the variational step explicit in
[`check_ym_p408_q8_original_signed_physical_witness.py`](../../scripts/check_ym_p408_q8_original_signed_physical_witness.py).
On the same normalized Wilson state, with the same centered moving-mark
response and physical tangent `z`, it checks `m = C z`,
`mᵀ C† m ≥ (mᵀ z)²/(zᵀ C z)`, and the division-free form
`(mᵀ C† m)(zᵀ C z) ≥ (mᵀ z)²`.  The bound is sharp for this same-object
witness.  It also applies the P.132 true-score projection to the centered
moving-mark observable, checking `Var(f) ≥ b_fᵀ C† b_f` on the same law; the
regression now passes 27 exact rational checks.  This is the finite
instantiation of the response/probe-variance join consumed by the existing
CSK10 terminal theorem; it is not a new metric or an adapter.

The remaining quantifier is therefore isolated: prove the same
response/probe construction for the continuous original-Wilson carrier after
the physical P.33 projection, uniformly over cutoff, while retaining the
literal `M+epsilon` moving normalization and signed residual budget.  The
finite variational identity does not discharge that uniform source estimate or
change a Clay flag.

## Continuous local P.132 score projection — 18 December 2026

[`check_ym_p408_continuous_haar_p132_weld.py`](../../scripts/check_ym_p408_continuous_haar_p132_weld.py)
now lifts the true-score projection to two active continuous SU(2) Haar
fibres with frozen complements.  It constructs the Wilson action polynomial,
two left-invariant action scores, the moving marked observable, its centered
Ward covector `b_f`, and the product-Haar score Gram `C`.  The exact rational
checks verify `b_f ∈ ran(C)` and `Var(f) ≥ b_fᵀ C† b_f` for three source
complements and two couplings, with 30 projection checks passing.  It also
uses the coefficient-ℓ1 compact-domain bound and a rational exponential-tail
majorant to prove a positive enclosure for the exact Wilson partition on each
case, bringing the total to 36 checks.

This pays the local continuous-Haar P.132 projection algebra on the same
source observable.  Moment-level exponential enclosure, the cutoff-indexed
full Wilson transfer, P.33 field projection, and relative `M+epsilon` reserve
remain to be transported without changing the witness.

## Continuous same-law moment enclosure — 18 December 2026

The same script now encloses every raw moment consumed by the P.132 quotient:
the Wilson partition, both score means, the score Gram, both marked response
coordinates, and the moving-mark variance.  It uses a degree-18 rational
Taylor enclosure and a coefficient-ℓ1 remainder bound on `S^3 × S^3`; the
interval determinant is positive and the interval variance lower endpoint
dominates the interval Moore--Penrose dual upper endpoint in every existing
source case.  The regression passes 60 exact rational checks.

This is a stronger same-object local certificate: the direct exponential law,
not merely its degree-8 truncation, now supplies the P.132 inequality.  It is
still not the Clay reserve because the active pair is only two Haar fibres with
a frozen complement.  The remaining welds are consequently the full
cutoff-indexed transfer, the physical P.33 projection, and the signed
`M+epsilon` relative reserve on that same witness.

## Finite simultaneous-link Fisher/Hessian assembly — 18 December 2026

The local SU(2) Fisher/Hessian identity is now assembled over an explicit
finite list of the same conditional Wilson fibres in
[`BalabanP408SU2ConditionalFisherHessianExact.agda`](../../DASHI/Physics/YangMills/BalabanP408SU2ConditionalFisherHessianExact.agda).
`sumConditionalFisherEqualsWilsonHessian` proves by exact list induction that
the summed literal score Fisher cost equals the summed Wilson second
variation; the companion Python regression passes 5 exact symbolic checks.

This removes the finite-family bookkeeping gap without changing the law or
discarding cross terms.  It does not yet prove the interacting martingale
projection or a cutoff-uniform signed floor: those still require the same
physical tangent, its P.33 projection, and the moving `M+epsilon` response
budget on the full transfer.

## Global producer audit — 18 December 2026

The existing terminal route was re-audited against the actual source owners.
`BalabanP408WilsonTerminalConsumerBidiExact.agda` already constructs the
terminal P.33 consumer from `SelectedP408WilsonTangentInput`; the selected
background route already supplies the same-background Wilson defect, gauge
residual, mean-zero field, and literal terminal jet.  The global signed Wilson
defect is also already summed exactly by
`physicalWilsonSignedGlobalThirteenTwentyFourths`.

The remaining physical source leaf is therefore narrower than the former
generic “P.33 projection” label: inhabit
`CertifiedCorrelatedSingletonCoreFamily` (or its certified-owner equivalent)
for the selected background and tangent.  The repository already converts
that family definitionally into `LiteralSelectedPlaquetteFamily`, then into
the signed Wilson local/global floor.  The still-open numerical theorem is
the jointly signed owner enclosure for `R₁-G₁₁` and the higher-degree tail,
with the literal original-Wilson transfer feature response/Gram and moving
`M+epsilon` mark identified on the same witness.  The finite-family
Fisher/Hessian theorem above is the algebraic assembly to use inside that
construction; it is not itself a substitute for the certified core.

## Global BIDI acceptance surface — 18 December 2026

The forward/middle/backward route is now recorded as one fail-closed surface,
not as a collection of scalar adapters.  The structural receipt is
[`check_ym_p408_global_bidi_acceptance.py`](../../scripts/check_ym_p408_global_bidi_acceptance.py).

* Forward edge: the same cutoff-indexed physical P.33/curl witness reaches the
  Wilson transfer Gram through `PhysicalWilsonTransferCurlSquare` and
  `indexedPhysicalWilsonCurlFloorToGram`.
* Middle: `IndexedPhysicalWilsonP408Calibration` retains the literal
  `M+epsilon` normalization, moving/normalization/collective/ordered-limit
  residual identity, signed residual budget, and `gramCostAt` together.
* Backward edge: `P408TerminalConsumerInput` consumes that same indexed jet,
  including mean-zero, exact gauge and constraint residuals, and the signed
  coupled lower bound.

The receipt deliberately keeps the physical feature calibration, the signed
selected-region degree endpoint, and the Clay promotion levels conditional.
It therefore proves that the existing BIDI middle accepts both requirements,
but does not pretend that the global source producer has been constructed.
The remaining constructive input is exactly one same-witness family-level
certificate supplying all three edges at every cutoff; no further BIDI
adapter is required.

## P.33 same-object weld — 17 December 2026

The direct P.33 route is now exposed in
[`YMClayP408P33SameObjectWeldExact.agda`](../../DASHI/Physics/YangMills/YMClayP408P33SameObjectWeldExact.agda).
`P33SameObjectProducer` is the single source-side producer surface: it retains
the indexed Wilson calibration, identifies the gross and physical floors with
the literal P.33 constant, and requires the cutoff-uniform comparison
`p33Floor * (M+epsilon) ≤ physical bond norm` on that same witness.  The
module then transports that field through the existing P.33-to-Gram theorem
and constructs the existing `SameWitnessGramCertificate`; it does not create
an alternate normalization or a second Gram.

[`check_ym_p408_global_same_object_weld.py`](../../scripts/check_ym_p408_global_same_object_weld.py)
passes 512 exact rational cases and a negative control showing that dropping
the physical normalization-to-bond premise invalidates the conclusion.  The
composition is therefore closed; the remaining Clay obligation is now the
inhabitant of this producer, including the original-Wilson response identity
and the uniform moving-mark residual budget.  No Clay flag is promoted by
this algebraic weld.

The same module also exposes a geometry-forward route through
`P33ChargeEighteenthProducer`: the existing physical incidence theorem gives
`sum crossCharge = 18 * physicalBondNormSq`, so a same-witness source bound
`D ≤ crossCharge / 18` derives the required `D ≤ physicalBondNormSq` exactly.
The new Python receipt exercises this factor-18 transport.  This narrows the
source-side work to the literal charge-normalization estimate and the indexed
P.33 Hessian/response identification; it does not silently count the indexed
`physicalFloorAt` field as proved.

## Physical Hessian to indexed Gram — 18 December 2026

`BalabanP408WilsonFeatureGramIdentificationExact.agda` now contains
`indexedPhysicalWilsonHessianFloorToGram` and its family form
`indexedPhysicalWilsonHessianFloorToGramFromNormalization`. These compose,
on the same `PhysicalWilsonFeatureGramCalibration`, the terminal P.33 Hessian
floor, the explicit marked-normalization-to-field comparison, and the exact
feature-to-indexed-Gram equality. The new receipt is
[`check_ym_p408_hessian_to_gram_bidi.py`](../../scripts/check_ym_p408_hessian_to_gram_bidi.py).

This closes a real middle join in the forward edge. It does not discharge
either physical premise: a selected-family producer must still provide the
terminal Hessian floor and the uniform `M+epsilon` to physical-field bound,
as well as the signed response/residual certificate. The remaining global
leaf is consequently the same-witness source construction, not another
representation-layer adapter.

## BIDI visual and terminal-target regression — 18 December 2026

The whole acceptance surface is drawn in
[`YM_P408_P33_BidiMap.svg`](../physics/YM_P408_P33_BidiMap.svg). It shows the
single physical middle required by the forward transfer edge and the backward
P.33 terminal edge, and marks the two source leaves that still have to be
inhabited by one cutoff-uniform family. The terminal consumer target is
checked by [`check_ym_p408_terminal_bidi_target.py`](../../scripts/check_ym_p408_terminal_bidi_target.py),
which rejects an accidental second physical norm-square in the backward floor.

This is a verification and visualization improvement only: it does not promote
the Clay flag. The repository still has no concrete inhabitant of the selected
literal plaquette family, original-Wilson P.408 feature calibration, or the
signed relative `M+epsilon` reserve. Those remain one global source theorem,
not independent adapter work.

The signed-curl source now also exposes
`physicalWilsonGaugeKernelReserveImpliesP33` directly at the P.33 consumer
boundary. It transports the already-proved `10739/196608` same-field reserve
to the conservative `1/32` P.33 floor using the existing exact coefficient
comparison. The regression is included in
[`check_ym_p408_signed_curl_reserve.py`](../../scripts/check_ym_p408_signed_curl_reserve.py).
This closes the physical projection sub-lemma, but does not identify that
physical quadratic with the original marked Gram or prove the uniform signed
`M+epsilon` reserve.

### Indexed weighted Fisher/Hessian middle — 17 December 2026

The conditional SU(2) Fisher/Hessian identity previously assembled only an
unweighted list.  `BalabanP408SU2ConditionalFisherHessianExact.agda` now also
defines the exact weighted finite-family transport and its indexed
cutoff-uniform shape, together with a single-family floor compiler.  This preserves
the literal indexed weights and does not assume independent fibres.

The regression is
[`scripts/check_ym_p408_weighted_fisher_assembly.py`](../../scripts/check_ym_p408_weighted_fisher_assembly.py).
It verifies the weighted equality and a floor transport, plus the negative
control that pointwise positive local floors do not yield a uniform floor.

This is a genuine forward-to-middle algebraic weld, not the missing physical
producer.  The remaining global leaves are unchanged: construct the weighted
family from the original Wilson transfer, identify its moving response and
marked normalization (M+\varepsilon), and prove one cutoff-uniform physical
P.33 floor before the backward terminal consumer can be promoted.

### Original Wilson transfer insertion calculus — 17 December 2026

`DASHI/Physics/YangMills/BalabanP408WilsonTransferInsertionExact.agda`
now proves the finite noncommutative identity

`D(K^L) = sum_{r=0}^{L-1} K^r (D K) K^(L-1-r)`.

With the endpoint derivative of the symmetric transfer supplied, the exact
rational regression expands this into the two endpoint terms plus every
interior insertion. The regression is
[`scripts/check_ym_p408_transfer_insertion.py`](../../scripts/check_ym_p408_transfer_insertion.py)
and passes 16 exact matrix cases.

This pays the algebraic forward-transfer geometry only. It does not identify
the abstract derivation with the original continuous-Haar moving Wilson state,
nor does it prove the cutoff-uniform signed reserve. Those remain the source
producer obligations for the same P408/P.33/BIDI witness.

### Selected physical route: Perron/Fisher Wilson transfer — 17 December 2026

The existing TG153 analysis in
[`Docs/physics/YMClayP408MixedPerronResponse20261214.md`](../physics/YMClayP408MixedPerronResponse20261214.md)
is the strongest source-side route found in the current tree. It keeps the
actual normalized original Wilson transfer, Perron state, moving row score,
Fisher pseudoinverse metric, signed mixed response, and both padded factors.
Its exact finite regression
[`scripts/check_ym_mixed_perron_response.py`](../../scripts/check_ym_mixed_perron_response.py)
passes 11,146 rational/Laurent assertions.

The remaining theorem is now stated against this route rather than an
unidentified feature carrier: prove a cutoff-uniform lower visibility bound
from the physical P.33/Hodge tangent to the Perron/Fisher response, while
retaining the pressure, moving-mark, normalization, and signed residual terms.
That bound must then instantiate `PhysicalSameWitnessBidi`; TG153 itself
explicitly does not claim it, so the Clay flag remains false.

### Finite original-Wilson Perron/Fisher same-witness realization — 18 December 2026

[`check_ym_p408_perron_fisher_same_witness.py`](../../scripts/check_ym_p408_perron_fisher_same_witness.py)
is a finite exact regression for the selected middle object.  It uses one
bridge law from the original transfer, the complete endpoint/interior Wilson
insertion family, signed mark coefficients, the centered covariance `C`, and
the literal response `m = C c`.  For nonsingular fixtures it checks
`m^T C^-1 m = Var(mark)` exactly, and checks that omitting any insertion
changes the seam score.  It also checks the singular Gram case with the
Moore–Penrose inverse: the cost equals the physical tangent norm on
`im(L^T)` and is strictly smaller off that range.  It passes 20 checks.

This is source calibration and a finite same-witness geometry test, not the
cutoff-uniform theorem: the remaining global leaves are still the continuous
Haar/P.33 lower-visibility estimate and the signed relative `M+epsilon`
reserve with moving marks and normalization.  No Clay completion flag is
changed by this regression.

### Direct physical same-witness BIDI compiler — 17 December 2026

`indexedPhysicalWilsonToPhysicalSameWitnessBidi` in
[`BalabanP408WilsonFeatureGramIdentificationExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonFeatureGramIdentificationExact.agda)
now compiles the existing indexed physical calibration directly into the
terminal `PhysicalSameWitnessBidi` object.  The compiler retains the same
cutoff-indexed witness, transports the indexed signed reserve through the
exact Wilson Gram/physical-quadratic equality, and exposes the physical floor
and literal `M+epsilon` ledger to the terminal consumer.  This closes a real
forward-middle-backward wiring gap; it does not create an inhabited indexed
calibration or prove the global physical producer.

The remaining global leaves are therefore unchanged and explicit: construct
one cutoff-uniform original-Wilson/P.33 physical family with the moving-mark
normalization, prove the physical P.33 projection/transfer lower bound on that
same family, and discharge the signed relative `M+epsilon` reserve.  The Clay
completion flag remains false until those source fields are inhabited.

### Signed-curl reserve to literal marked normalization — 17 December 2026

`physicalWilsonSignedCurlReserveAtMarkedNormalization` in
[`BalabanP408WilsonSignedCurlReserveExact.agda`](../../DASHI/Physics/YangMills/BalabanP408WilsonSignedCurlReserveExact.agda)
now makes the physical P.33 projection explicit at the correct interface. It
transports the existing signed curl reserve from the physical bond norm to the
literal marked normalization only under the same-witness premise
`D <= ||h||^2`, retaining the signed Wilson defect and the surviving margin.
The exact regression now passes 68 rational checks, including rejection of an
oversized marked normalization.

This closes the scalar physical-normalization weld, but not its producer: the
cutoff-uniform original-Wilson construction must still prove that premise for
the actual moving `M+epsilon` mark, and must still identify the resulting
physical Wilson energy with the literal `m^T C^dagger m` on that same witness.

### Signed physical reserve to feature Gram — 17 December 2026

`physicalSignedCurlReserveToFeatureGram` now composes the physical signed-curl
reserve, the marked-normalization transport, and the existing exact
Hessian-to-feature-Gram identity.  It retains explicit same-witness norm,
field, and Wilson-Hessian equalities; no scalar renaming can satisfy the weld.
The signed-curl regression now checks the presence of this boundary and the
68 exact rational controls continue to pass.

The remaining inputs are consequently source-side rather than BIDI wiring:
an inhabited cutoff-uniform original-Wilson construction must provide the
marked-to-physical norm bound and the literal Wilson-Hessian/transfer response

### P.33 producer to shared physical BIDI middle — 17 December 2026

`YMClayP408P33SameObjectWeldExact.agda` now exposes
`p33SameObjectToPhysicalSameWitnessBidi`, together with the named forward edge
`p33SameObjectBidiForwardEdge` and the same-witness middle identity
`p33SameObjectBidiMiddleIdentity`.  This is the terminal junction for the
forward/middle/backward architecture: one indexed P.33/Wilson producer feeds
the shared physical quadratic, while the exact Gram equality remains attached
to that same object.  The global producer is still conditional; this change
does not promote the Clay flag.

The structural and exact regression is
[`check_ym_p408_global_same_object_weld.py`](../../scripts/check_ym_p408_global_same_object_weld.py),
which now passes 580 checks.  The remaining constructive fields are unchanged
and global: an original-Wilson cutoff-uniform marked-to-bond/charge estimate,
the physical P.33 projection and transfer-response identification on that
same witness, and the signed relative `M+epsilon` reserve with all moving
residuals retained.
identification.  These are still required before `m^T C^dagger m` can be
promoted to the Clay completion flag.

### Overlap Cauchy-to-reserve reverse solve — 17 December 2026

The route-neutral BIDI now contains the exact scalar compiler
`overlapCauchyEnergyCapToGramReserve`.  Given the same-witness two-pin identity

`4 D^2 <= E * (m^T C^dagger m)`

and the physical relative cap `delta_G * E <= 4 D`, it derives
`delta_G * D - residual <= m^T C^dagger m` by positive cancellation.  The new
`OverlapGramEnergyCapBidiInput` retains the literal marked normalization,
nonnegative residual, moving terminal family, signed response, and backward
pullback; `overlapGramEnergyCapBidi` compiles it directly into the existing
Gram-cost BIDI consumer.

This is a genuine reduction of the P0 estimate, not a promotion: the remaining
physical source theorem is now the cutoff-uniform same-witness energy cap and
the original-Wilson/physical response identification.  The exact regression is
[`check_ym_p408_overlap_energy_cap_reserve.py`](../../scripts/check_ym_p408_overlap_energy_cap_reserve.py),
which passes 451 checks including the failed-cap negative control.  The Clay
flag remains false until those source fields are inhabited.

### Perron/Fisher/P.33 same-witness composition — 18 December 2026

The stronger existing route is now composed in
[`BalabanP408PerronFisherP33SameWitnessExact.agda`](../../DASHI/Physics/YangMills/BalabanP408PerronFisherP33SameWitnessExact.agda).
One indexed object carries the original P.408 feature calibration, the
weighted SU(2) Fisher family, the physical norm projection, the P.33 Hessian
floor, the signed response energy, and the Gram equality.  The machine-level
composition is:

`D <= ||h||^2 -> (1/32)||h||^2 <= H_W = Fisher = m^T C^dagger m`

and therefore retains the literal residual reserve
`(1/32)D - residual <= m^T C^dagger m`.

The exact finite regression is
[`check_ym_p408_perron_fisher_p33_weld.py`](../../scripts/check_ym_p408_perron_fisher_p33_weld.py).
It includes a singular-Gram pseudoinverse case and reversed-projection and
wrong-response negative controls.  This closes the algebraic P.33/Fisher/Gram
join; it does not inhabit the global fields.  The remaining source theorem is
now specifically the cutoff-uniform original-Wilson construction of those
fields: moving-mark `D <= ||h||^2`, signed response identification, and the
weighted P.33 floor on the same continuous-Haar witness.  The Clay flag remains
false.

### Scope correction — one producer, not another adapter layer — 18 December 2026

The preceding sections describe several equivalent consumers of the same
forward edge.  They are not separate obligations.  The minimum completion
surface is one inhabited cutoff-indexed original-Wilson producer carrying,
together and on the same moving marked witness:

1. `D <= ||h||^2` with the literal `D = M + epsilon` normalization;
2. the physical P.33/Hodge lower bound on that same tangent family; and
3. the signed response identity to the conditional Fisher/Hessian and hence to
   the feature Gram `m^T C^dagger m`.

The existing Perron/Fisher/P.33 composition, overlap reverse solve, terminal
consumer, and GB1 receiver are downstream uses of this single object. No new
finite adapter, alternate Gram, or route-specific weld is needed for the Clay
edge. Work should therefore target the source producer directly; finite
regressions remain guards against direction and normalization errors, not
substitutes for its cutoff-uniform proof.

The finite source calculation is now exercised by
[`check_ym_p408_original_wilson_p0_source.py`](../../scripts/check_ym_p408_original_wilson_p0_source.py).
It verifies the actual symmetric Wilson geometry
`K_t = exp(t O / 2) K exp(t O / 2)`, including both endpoint terms and every
interior insertion, then uses one normalized transfer state for the signed
moving mark and its singular-Gram Moore--Penrose cost.  The P.33 floor is
applied to that same finite witness.  This closes the finite source algebra
test; it does not promote the interacting cutoff-uniform Haar estimate.

### Source-owner audit — 18 December 2026

The source-side audit checked the existing selected-background owners before
opening another P.408 adapter.  `BalabanSelectedBackgroundLiteralPlaquetteFamilyProducerExact`
and `BalabanSelectedCorrelatedSingletonCertifiedCoreExact` already convert a
certified same-background, same-field correlated plaquette family into the
literal selected family consumed by the physical P.33 Hessian theorem.  The
corresponding owner-enclosure and interval-to-slack conversions are
machine-checked.  Their family inputs remain the analytic/local source leaf;
they do not construct the original-Wilson transfer family or its moving-mark
score.

Consequently the live P0 producer is one object with two coupled source
components, not three independent adapter obligations:

1. construct the cutoff-uniform original-Wilson marked transfer family and
   its complete endpoint/interior insertion;
2. identify its projected score with the same selected physical/KKT tangent,
   so that the certified correlated plaquette family supplies the P.33 floor,
   `D <= ||h||^2`, and the signed Fisher/Gram response on the identical
   `M + epsilon` normalization.

The terminal Hessian, overlap reverse solve, Perron/Fisher composition, and
backward GB1 receiver are already downstream consumers of this object.  No
additional consumer weld is justified by this audit; the next implementation
target is the original-Wilson-to-certified-physical-family source construction.

The finite source audit separates two already-available pieces that must not
be conflated: `YMClayOriginalWilsonFiniteTwoSourceJetExact` anchors normalized
moments and connected source jets on the actual finite Wilson measure, while
`check_ym_p408_original_wilson_p0_source.py` verifies the symmetric transfer
derivative, moving mark, and singular endpoint Gram.  The remaining typed
equality is therefore the map from that transfer/source score to the selected
physical/KKT tangent and its certified P.33 family, uniformly in cutoff.  A
finite jet identity or a renamed response field cannot discharge this map.

### Operator audit — 18 December 2026

The CMP116 and selected-tangent search was completed before adding another
surface. The repository does contain two concrete finite operators:

* `BalabanP33PhysicalCoordinateProjectorExact` supplies the diagonal physical
  coordinate projector, its self-adjointness, and the projected Hessian
  quadratic identity;
* `BalabanP408WilsonTransferInsertionExact`, together with the original-Wilson
  source checks, supplies the complete endpoint/interior derivative of the
  symmetric transfer power.

They are not already the same operator. `BalabanSelectedWilsonFirstVariation-
PlaquetteSupportExact` proves support of a physical plaquette first-variation
covector, but does not identify that covector with the original transfer score.
The CMP116 source-coordinate/stress surfaces are likewise explicitly
conditional and use a different source metric. The finite regression
[`check_ym_p408_original_wilson_score_weld.py`](../../scripts/check_ym_p408_original_wilson_score_weld.py)
records the correct finite join and its scope boundary: the remaining source
theorem is the cutoff-uniform equality between the original-Wilson score
carrier and the selected physical/KKT tangent, including the signed
`M + epsilon` reserve.

This rules out wiring the existing projector directly into the P.408 Gram
identity by type or scalar equality. The next implementation must construct
the source-side operator map and prove its response, energy, and normalization
identities on one cutoff-indexed witness. No additional projection adapter is
justified.

### Domain correction — the missing map is tangent-valued, not state-valued — 18 December 2026

The terminal carrier was audited against the actual source types.  In
`BalabanP408OriginalWilsonRealMarkedCarrierExact.agda`,
`OriginalState cutoff` is a full periodic link configuration, whereas the
P.33/P.408 physical carrier is a perturbation/tangent bond field.  The current
field

`physicalFieldProjection : OriginalState cutoff -> PhysicalSU2BondField4`

is therefore only an unchecked interface premise; it is not the source
derivative/operator required by the Wilson insertion.  The nearby concrete
owners confirm the distinction: `BalabanP33LiteralPhysicalPerturbationAdapterExact`
constructs a physical field from a perturbation, and
`BalabanP408WilsonTerminalHessianBidiExact` consumes a selected perturbation and
its tangent, but neither module supplies a map from the original Wilson state
to that perturbation.

The correct P0 producer boundary is consequently a single cutoff-indexed
source tangent operator, with four same-witness obligations:

1. source state/mark -> tangent derivative semantics for the complete
   endpoint/interior Wilson insertion;
2. tangent -> physical bond field through the selected P.33 gauge/Hodge
   projector;
3. equality of the resulting Wilson response and physical Hessian/Gram
   response; and
4. the literal moving `M + epsilon` reserve, including signed residuals.

The existing state-to-field field must not be treated as a proof of (1) or
(2).  This is a correction to the producer domain, not a new adapter layer.
The four obligations remain open, so the Clay completion flag remains false.

### Cross-owner audit — finite source jets do not supply the physical tangent — 18 December 2026

The two nearest owners were read together after the domain correction:

* `YMClayOriginalWilsonFiniteTwoSourceJetExact.agda` owns the actual finite
  Wilson measure and the normalized one-/two-source cumulant algebra.  Its
  `OriginalObservable` is a scalar function on the full link carrier.  The
  module explicitly labels the jet as formal and leaves analytic derivative
  semantics open.
* `BalabanSelectedPhysicalTangentHessianExact.agda` owns the exact P.33
  penalty collapse and physical Wilson Hessian floor, but its input is already
  a `SelectedPhysicalConstraintTangent` attached to a supplied perturbation
  `h`.

There is no common source/tangent constructor between these owners.  The
existing CMP116 transport is also sequential (`Source.Tangent ->
BackgroundTangent -> LocalTangent`) and explicitly leaves derivative semantics
conditional.  Therefore the missing P0 theorem cannot be obtained by
identifying the finite source observable with a selected tangent, nor by
reusing the physical projector on the source state.  The implementation target
remains the one genuine source derivative-to-tangent operator described above;
all downstream BIDI surfaces are already correctly shaped to consume it.

### Canonical finite source operator — 18 December 2026

`BalabanP408WilsonFeatureGramIdentificationExact.agda` now exposes the actual
finite KKT operator

`canonicalSourceTangent(m) = L* K† m`.

It proves exact response recovery on `im(L)` and the energy identity
`mᵀK†m = ||L* K†m||²`.  This is the constructive source-side step available
from the existing pseudoinverse API; no additional inverse or projection
adapter is required.

The remaining physical weld is now one sharply typed statement: the literal
original-Wilson insertion response must lie in the same Gram image, and its
canonical tangent must equal the selected P.33 physical tangent, including
moving-mark derivative semantics and the uniform reserve.  The finite KKT
operator alone cannot establish that source/physical equality, so no Clay
promotion is claimed.

The same module now also proves the adjoint-range specialization: for an
existing `SelectedKKTStationaryData` witness, the canonical tangent generated
from its constraint response is definitionally the stationary first-variation
covector.  Thus the selected KKT owner does supply the finite Gram-image and
canonical-tangent algebra.  It still does not identify that response with the
original-Wilson moving-mark insertion or provide the cutoff-uniform physical
reserve; those remain the single source-side analytic weld.

The physical realization is now canonical as well: `canonicalKKTPhysicalField`
decodes the KKT tangent through the existing verified
`encodePhysicalSU2`/`decodePhysicalSU2` inverse laws, and
`canonicalPhysicalWilsonFeatureGramCalibration` constructs the physical
calibration from that decoded field.  This removes the independent physical
field choice from the finite operator route.  Its sole remaining premise is
the same-witness Hessian energy identity; the original-Wilson response and
cutoff-uniform signed reserve are still not supplied by the repository.

### Conditional Fisher audit — 18 December 2026

`BalabanP408SU2ConditionalFisherHessianExact.agda` closes the local identity

`conditional Fisher = Wilson Hessian`

and its weighted finite-list transport.  Its indexed family nevertheless
requires `entriesAt` and a cutoff-uniform `floorAt` as producer fields.  No
constructor in that owner builds those entries from the literal original-
Wilson transfer insertion, nor does it identify the family response with
`canonicalSourceTangent`.  The Fisher route is therefore a downstream
consumer of the canonical operator, not an independent completion path.

### Metric-factor audit — 18 December 2026

The remaining operator construction was checked against the repository's
factor and frame owners. `BalabanP33NonorthogonalPhysicalFrameExact` proves
the generalized quadratic identity

`vᵀ (Bᵀ H B) v = (Bv)ᵀ H (Bv)`

and transports a P.33 floor without requiring a rational square root. It does
not produce a factor `T` with `Tᵀ H T = C`, nor does it identify the Wilson
transfer carrier with such a frame. `BalabanP33ReducedPhysicalHessianExact`
has the same scope: it accepts an explicitly supplied isometric frame and
ambient Hessian, but supplies neither from CMP116 or the original transfer.

The apparently stronger owner
`BalabanClayGate4PhysicalHessianFromFactorizationsExact` only transports
self-adjointness from five channel factorizations. Its literal channel
factorizations remain conditional and it contains no quadratic-form square
root. `BalabanP33PhysicalOperatorMatrixRepresentationExact` constructs a
matrix Hessian from an already supplied physical quadratic operator, but its
physical operator producer is explicitly conditional.

Thus the search found no existing physical projection or source-coordinate
map that can be wired into P.408. The exact forward-middle weld is one
operator theorem, not another projection wrapper: construct one
cutoff-uniform rational (or explicitly algebraic) transport `T` from the
original Wilson insertion carrier to the selected physical tangent, prove
`Tᵀ H_phys T = C` on the same moving witness, and prove the signed
`M + epsilon` reserve there. The nonorthogonal-frame generalized floor can
then serve the backward edge. Until that operator and its physical source
semantics are constructed, the Clay flag remains false.

### Shared-minimizer family compiler — 18 December 2026

The existing joint selected-minimizer producer was audited for a subtle
hyperfabric mismatch: its extraction is parameterized by one plaquette, while
the P.33 consumer requires a family over all plaquettes at one identical
background and tangent. `BalabanP33UniformSelectedMinimizerJointProducerExact`
now exposes `UniformLiteralJointPlaquetteFamilyProducer` and
`uniformLiteralJointFamilyAtSharedMinimizer`. The latter transports every
plaquette witness along an explicit equality of selected minimizers and
constructs the existing `LiteralSelectedPlaquetteFamily` directly.

This closes the family assembly/map gap without changing the metric or adding
another consumer wrapper. The exact surface regression is
[`check_ym_p408_uniform_joint_family.py`](../../scripts/check_ym_p408_uniform_joint_family.py).
It does not prove the uniform enclosure itself, and it does not identify the
original-Wilson transfer score or moving `M + epsilon` reserve; those remain
the genuine P0 source theorem.

`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda` now
also exposes `uniformJointFamilyGivesPhysicalWilsonSignedLocal`, composing
that shared family directly into the existing physical signed-local consumer.
This removes the last family-to-P.33 wiring ambiguity; it leaves the analytic
uniform enclosure and original-Wilson Gram/mark identification untouched.

### CMP116/operator-owner audit — 18 December 2026

The operator search was run against the actual owner modules, not inferred
from filenames. `BalabanBC1PhysicalCompositeChainRuleRound118Exact.agda`
provides the forward map

`Source.Tangent -> Chain.BackgroundTangent`.

`BalabanCMP116SelectedJCommonDomainRound327Exact.agda` consumes CMP116 source
directions, but explicitly records that identifying the selected physical J
with that source-coordinate carrier is still a same-object debt. The original
finite Wilson jet does provide the literal source carrier with
`sourceDirectionOf = identity`; that closes the finite source representation
side, not the analytic CMP116 derivative side.

No owner provides a reverse physical-tangent-to-CMP116-source map, nor the
same-carrier derivative equality needed to feed the P.408 Gram. The terminal
consumer independently still requires `reserveToGram`,
`normalizationIsMPlusEpsilon`, and the physical-field projection on the same
state/mark. These are the exact remaining operator obligations, not an adapter
gap. The executable audit is
[`check_ym_cmp116_operator_owner_audit.py`](../../scripts/check_ym_cmp116_operator_owner_audit.py).

The finite operator construction is now explicit in
[`check_ym_p408_operator_congruence.py`](../../scripts/check_ym_p408_operator_congruence.py):
on the configured curl carrier, `T = L^T`, `H = I`, and
`T^T H T = L L^T = C`; for `m` in the range, the exact pseudoinverse cost is
the physical tangent energy. The wrong-scale negative control is rejected.
This is the concrete finite target for the missing source construction. It
does not identify the interacting original-Wilson transfer with this operator
uniformly, so it does not populate the P.408 producer or change the Clay flag.

### Producer owner sweep — 18 December 2026

The current source tree was re-audited across the conditional-score Gram,
Perron/Fisher, overlap, spectral, and terminal routes. The exact regressions
for the conditional-score Gram, score weld, score-coordinate route, curl
factorization, global BIDI, and Perron/Fisher weld all pass. They expose the
same unresolved producer boundary rather than distinct missing adapters:

1. the original transfer conditional-score carrier must be identified with the
   projected physical tangent on one moving witness;
2. the weighted P.33/Fisher floor must hold uniformly for that same carrier;
3. the literal `D = M + epsilon`, including moving-mark and ordered-limit
   terms, must be bounded by the resulting Gram cost.

The existing `GeometricDualVisibilityInput` already makes the equivalent
physical reserve inequality explicit as `dualReserveToCostAt`; its Cauchy
identity and absolute norm budget do not derive that field. No current owner
inhabits it. This confirms that the next implementation target is one
cutoff-indexed original-Wilson producer carrying these three fields together,
not another BIDI or metric adapter.

### Perron/Fisher and projection-owner audit — 17 December 2026

The Perron/Fisher route was checked as a possible direct consumer of the new
selected-tangent reserve. `BalabanP408PerronFisherP33SameWitnessExact.agda`
requires `floorAt` for abstract weighted Fisher entries and separately
requires `gramIsFisherAt`. The selected reserve proves a bound for the
physical Wilson Hessian of the selected tangent; it does not identify those
Fisher entries, their weighted Hessian, or their Gram with the original
transfer insertion. Therefore it cannot be substituted into `floorAt` by
rewriting.

The existing coordinate projector and projected-Hamiltonian BIDI are also
terminal consumers: they accept a supplied physical quadratic operator and
explicit projected-energy equalities. They do not construct the operator
from CMP116 or the original Wilson transfer. The existing finite curl
factorization remains valid and useful as the target identity, but it is not
the missing interacting transfer-to-curl intertwiner.

The selected physical reserve is nevertheless now a genuine same-witness
machine-level surface: selected background, physical field, gauge-zero
tangent, shared plaquette family, Wilson signed-local witness, curl floor,
defect budget, and positive margin are all retained in one input. Exact
regressions report `7/128` curl floor, `13/196608` defect budget, and
`10739/196608` positive margin. The remaining construction is consequently
precise: define the cutoff-indexed original-Wilson insertion-to-physical
tangent map, prove its Gram/Hessian equality and response equality on the
same moving witness, then prove the literal `M + epsilon` reserve. No existing
projection or Fisher owner supplies those three fields.

### Terminal-owner repair — 17 December 2026

The selected constrained-tangent terminal owner contained an actual source
defect: `SelectedP408WilsonTangentInput` referred to an undeclared `square`
while its constructor canonically built the background transfer square from
`physical`. The input also carried an equality for a square that the
constructor discarded. The owner now uses the canonical square and closes its
calibration equality by definitional reflexivity. This repairs the existing
P.408/P.33 terminal BIDI surface without adding an adapter or weakening any
physical premise. The terminal-target, global-BIDI, and Q8 same-witness
regressions pass after the repair.

### Original-Wilson reserve-constructor sweep — 17 December 2026

A repository-wide constructor search found no inhabitant of either
`OriginalWilsonRealSameWitnessReserve` or
`PhysicalWilsonReserveCalibration`. The finite source-jet owner supplies the
actual normalized Wilson measure, source directions, and formal connected
covariance, but no equality to the P.408 Gram carrier. The real marked owner
therefore remains an explicit input boundary rather than a hidden producer.

The finite source geometry regression verifies the complete symmetric Wilson
insertion, the common normalized state, the moving-mark response, the
singular Moore–Penrose range identity, and a finite P.33 reserve. Its scope is
strictly finite; it cannot be promoted to the cutoff-uniform producer. The
remaining construction is exactly the quantified inhabitant of
`reserveToGram`/`gramIsPhysicalWilsonAt`, with the same state, mark, and
physical tangent at every cutoff.

### Relative-margin direction audit — 17 December 2026

The route-neutral compiler in `BalabanBidiPhysicalTransferGapExact.agda` was
checked as a possible reverse solve. Its `OverlapGramEnergyCapBidiInput`
reduces the reserve to the exact Cauchy pair

`4 D^2 <= energy * gram` and `grossMargin * energy <= 4 D`.

The second inequality is an upper energy cap relative to the literal marked
normalization. The selected Wilson/P.33 construction proves the opposite
coercive direction, `p33Floor * physicalNorm <= WilsonEnergy`, together with
the defect margin. Thus that reserve cannot be reused as `energyCapAt` by
orientation or scalar renaming. The direct `OverlapGramCostBidiInput` still
requires the same missing `reserveToOverlapGramCostAt` field. This closes the
reverse-solve audit and identifies the remaining physical theorem as a signed
upper/visibility estimate, not another lower-floor transport.

### GB17/TB3 direct-response owner sweep — 17 December 2026

The higher-level joint-response and TB3 owners were searched for an existing
inhabitant of `signedResponseToPhysicalGapAt`, `uniformLocalDelta`, or an
equivalent common-band/contrast floor. None exists. Their records are
consumer-facing contracts: the original-law integration-by-parts and local
conditional decompositions supply finite identities, but the complete signed
physical response on the ordered `[s_*, beta]` interval remains an explicit
L5.b/L5.c input. Consequently the direct GB17/TB3 route does not bypass the
P.408 reserve; it reaches the same missing physical relative estimate.

### Canonical physical-coordinate square — 17 December 2026

The P.408 KKT state carrier is literally the existing finite physical
SU(2) coordinate carrier (`KKT.State = PhysicalSU2Coordinate4`).  The
P.408 owner now exposes the canonical encode/decode maps
`physicalTangentToP408State` and `p408StateToPhysicalTangent`, with both
pointwise round trips and the exact physical/state norm identity.  This is
the valid physical projection/source-coordinate construction and is covered
by `scripts/check_ym_cmp116_operator_owner_audit.py`.

This closes only the finite coordinate leg.  It does not identify the
P.408 transfer-feature matrix with the original Wilson insertion, nor does
it supply the analytic CMP116 reverse derivative.  The remaining forward
square is therefore specifically:

```text
original Wilson marked insertion
  -> P.408 transfer-feature response on the same encoded state
  -> KKT Gram / physical Wilson quadratic equality
```

The current status remains conditional: no Clay promotion is claimed.

### Four-dimensional finite curl operator regression — 17 December 2026

`scripts/check_ym_p408_operator_congruence.py` now checks the actual
four-dimensional periodic `N=2` carrier with all three SU(2) components.
For the incidence operator `L` and its adjoint `T = Lᵀ`, it verifies
`TᵀT = LLᵀ`, solves the same-source equation `C x = m` for `m = L(Tu)`,
and checks the exact pseudoinverse cost `mᵀC†m = ||Tu||²` independently in
each component.  The wrong-scale negative control is also retained.

This pays the finite curl/KKT operator substrate only.  The regression
deliberately leaves the required interacting original-Wilson transfer
realization of that `T/H` pair open; it is not a cutoff-uniform P.408
producer and does not change the Clay status.

### Original source-owner audit — 17 December 2026

The actual varying-cutoff source owners were checked directly.  They do
provide the original Wilson measure at every cutoff, gauge-invariant local
plaquette marks, and exact same-measure connected covariance identities.  They
do not provide a map from a physical tangent field to the corresponding
original source observable/response, nor the response-factorisation and Gram
identity required by the P.408 consumer.  This distinction is now covered by
`scripts/check_ym_p408_original_source_owner_audit.py`.

The next forward weld is consequently the concrete tangent-to-original-source
map.  A covariance theorem for already-selected plaquette marks is not
substitutable for that map.

### Existing finite tangent-source owner wired into P.408 — 17 December 2026

The owner search found that the finite map was already present rather than
missing.  `BalabanP33PhysicalCovariantPlaquetteCurlExact.agda` computes the
ordered original Wilson plaquette first variation from the physical bond
tangent, proves the four insertion terms including the inverse-link signs,
proves the physical plaquette right inverse on unit links, and identifies the
right-trivialized insertion with the covariant plaquette curl.  Its source
calibration is Wilson (DOI: 10.1103/PhysRevD.10.2445), Hall (DOI:
10.1007/978-3-319-13467-3), and Bałaban (DOI: 10.1007/BF01240355).

The P.408 owner now re-exports this same-object finite source map as
`physicalOriginalWilsonTangentInsertion` and exposes the existing covariant-
curl equality as `physicalOriginalWilsonTangentInsertionIsCovariantCurl`.
This is a direct owner weld, not a new scalar adapter.  The audit is covered
by `scripts/check_ym_p408_original_source_owner_audit.py` and the independent
Q8 regressions are in `scripts/check_ym_original_tangent_source_map.py` and
`scripts/check_ym_original_family_tangent_source_map.py`.  The latter checks
411,648 exact periodic-family cases on the complete one-site carrier and
deterministic two-site four-dimensional tori, including transported links,
transported tangents, every plaquette location, and all inverse-link signs.

This closes the exact periodic SU(2) family tangent-to-original-plaquette
leg.  It does not yet prove the continuous varying-cutoff SUN/Haar derivative,
nor that its seam response factors through the P.408 transfer matrix with the
KKT Gram metric.  Those are now the exact forward BIDI obligations; the signed
M+epsilon reserve remains downstream of that response/Gram weld.

### CMP109 derivative-kernel owner audit — 17 December 2026

The next owner search found that the generic varying-cutoff path derivative
kernel is also already present in
`BalabanP33CMP109PeriodicContourEdgeKernelExact.agda`.  It enumerates the
actual periodic oriented bond occurrences, applies the positive/inverse-link
insertion rule, proves support localization, and
`BalabanP33CMP109PeriodicPathHolonomyBridgeExact.agda` identifies the
occurrence holonomy with the repository's literal periodic path holonomy.

Therefore the remaining derivative leaf is narrower than “invent a source
coordinate map”: it is the physical identification of the repository's
curve-valued link exponential with that already-owned left-trivialized kernel.
The module labels precisely this leaf `physicalLinkCurveDerivativeIdentification`
as conditional.  After that identification, the still-independent obligations
are the transfer-feature response factorization, the P.408 KKT Gram equality,
and the signed relative `M+epsilon` reserve on the same moving marked witness.

### P0 regression revalidation — 17 December 2026

The complete finite control set was rerun after the family/kernel audit:

* `check_ym_p408_original_wilson_p0_source.py`: 31 exact same-source checks;
* `check_ym_seam_insertions.py`: 84 exact insertion checks;
* `check_ym_signed_window.py`: signed rank-two/regulator algebra, 216 signed
  windows, and 32 moving-mark derivative cases;
* `check_ym_p408_operator_congruence.py`: the four-dimensional `N=2`,
  three-component incidence/Gram congruence with its wrong-scale control;
* `check_ym_p408_original_source_owner_audit.py`: all finite and periodic
  source owners present, with only the continuous physical derivative and
  transfer/Gram factorization still open.

These regressions establish the algebraic and finite-family surfaces only.
They do not promote the Clay completion flag: no cutoff-uniform original
SUN/Haar transfer-to-P.408 Gram theorem or same-witness signed relative floor
has been added.

### CMP116 / selected-tangent operator search — 17 December 2026

The requested operator-owner search was run before adding another map.  It
found four existing, non-equivalent constructions:

* `BalabanCMP116SharedFirstVariationCoordinateRound256Exact.agda` owns the
  forward source-tangent to substituted-background-tangent map.  Its own
  boundary note explicitly does not provide the reverse physical-to-source
  derivative identification.
* `BalabanP408WilsonFeatureGramIdentificationExact.agda` owns the literal
  finite physical-field ↔ P.408 KKT coordinate encoding, including both
  round trips and the norm equality.
* `BalabanSelectedPhysicalTangentHessianExact.agda` and
  `BalabanSelectedCombinedConstraintTangentProjectorExact.agda` own selected
  tangent/kernel projectors.  The latter is indexed by a full selected Gram
  inverse; neither projector is the original Wilson transfer response.
  `BalabanP33PhysicalCoordinateProjectorExact.agda` is a finite
  self-adjoint coordinate-mask projector, not a transfer map.
* `BalabanP408WilsonProjectedHamiltonianBidiExact.agda` is already the correct
  BIDI middle accepted by both terminal and operator consumers.  It retains,
  correctly, the two producer equalities `projectedEnergyIsLiteral` and
  `projectedEnergyIsProjectedQuadratic`; they cannot be derived from the
  coordinate projectors.

The audit is now executable in
`scripts/check_ym_cmp116_operator_owner_audit.py`.  This search therefore
does not justify a new adapter.  The exact forward weld is the original
varying-cutoff Wilson response factored through the existing P.408 operator
energy on the encoded same field, followed by the signed `M+epsilon` reserve.
The Clay completion flag remains false until those producer equalities are
inhabited uniformly.

### Finite Wilson Hessian operator realization — 17 December 2026

The physical operator search found a direct finite construction that was not
previously surfaced at the P.408 boundary.  The literal Wilson second
variation is a homogeneous quadratic form in the three-component bond
tangent.  `scripts/check_ym_p408_wilson_hessian_operator.py` constructs its
matrix by exact polarization of the actual four-link Wilson jets, including
the positive and inverse-link first/second derivatives, and checks the sparse
matrix quadratic form against the original jet evaluator on N=2
four-dimensional periodic SU(2) backgrounds.  It also checks independent
bilinear polarization pairs and the non-flat-versus-flat distinction.  The
checker reports 3,520 exact checks PASS.

This pays the finite plaquette-local physical-Hessian → sparse symmetric-
operator realization as a concrete mathematical object.  It does not
identify that operator with the
P.408 transfer feature matrix, nor does it supply the cutoff-uniform Haar/SUN
response factorization or the signed relative `M+epsilon` reserve.  Those
remain genuine producer obligations; the new regression is therefore a
forward-edge construction, not a Clay promotion.

### CSK10 typed Gram weld synchronization — 17 December 2026

The sibling Lean typed-span contract was re-audited before changing the
Agda surface.  `YangMills/CSK10/P408CSK10TypedSpan.lean` already carries
`gramQuadratic` and the same-object equality
`effectiveCostIsGramQuadratic`; its `gramQuadraticFloor` theorem sends the
Ward-frame reserve directly to that quadratic.  The Agda typed bridge had
previously discarded this equality when projecting to the legacy span.

The field and its direct theorem
`csk10TypedBridgePreservesGramFloor` are now present in
`BalabanP408PhysicalWilsonReserveReductionExact.agda`.  This closes the
formal forward edge from the typed CSK10 effective cost to the named Gram
quadratic without adding a new consumer or changing normalization.  It does
not create an inhabitant: the physical producer must still prove that its
`gramQuadratic` is the literal original-Wilson `mᵀ C† m` on the same moving
`M+epsilon` witness, uniformly in the cutoff.

### Operator-owner search resolved by reuse — 17 December 2026

The follow-up search was performed before writing a new construction.  The
operator object already exists at the correct boundary:

* `PhysicalWilsonTransferCurlSquare` is the finite transfer-feature/operator
  square. It retains the P.408 calibration, literal curl feature, transfer
  Gram cost, curl cost, Wilson-energy equality, and literal seam-response
  equality in one witness.
* `PhysicalWilsonBackgroundTransferSquare` is the non-flat variant. It keeps
  background Wilson energy distinct from flat curl energy and joins them only
  through the signed background decomposition.
* `indexedPhysicalWilsonCurlFloorToGram` and
  `indexedPhysicalWilsonCurlResponseToLiteral` are the family-level forward
  welds consumed by the existing same-witness P.408 middle.
* `canonicalSourceTangent` is already the Moore--Penrose operator
  `L* C† m`, with exact recovery on the constraint image and exact energy
  identity. The finite physical coordinate encoding/decoding is also already
  proved in both directions.

The CMP116 and selected-tangent owners do not provide a second, hidden
operator map: their source-coordinate and projector surfaces stop before the
original varying-cutoff Wilson response is identified with the P.408
constraint application. Therefore adding another adapter would duplicate the
existing square. The remaining implementation target is precisely one
inhabitation of the existing square for the original Wilson family, uniformly
in the cutoff, including the response equality and the signed relative
`M+epsilon` reserve. No Clay flag is promoted by this audit.

### ZKP control card for the terminal producer — 17 December 2026

**O:** The authoritative owners are the original Wilson finite measure and
marked carrier, the existing P.408 transfer/Gram square, the P.33 physical
Hessian/curl owners, and the terminal BIDI consumer. This roadmap is the
governance surface; no scalar checker can promote the Clay flag.

**R:** Inhabit the existing indexed P.408 producer for the literal original
Wilson family at every cutoff, retaining the same state, moving mark, response,
operator metric, and `M+epsilon` normalization.

**C:** The executable/formal surfaces are
`BalabanP408OriginalWilsonRealMarkedCarrierExact.agda`,
`BalabanP408WilsonFeatureGramIdentificationExact.agda`,
`BalabanP408SU2ConditionalFisherHessianExact.agda`,
`BalabanP408PerronFisherP33SameWitnessExact.agda`, and the P.408 terminal BIDI
modules. Existing exact Python checks remain regression evidence only.

**S:** The finite insertion calculus, physical Hessian operator, coordinate
encoding, curl decomposition, Gram algebra, and terminal forward/backward
composition are closed. The original transfer insertion has not yet been
identified with the physical/KKT response on the same varying-cutoff carrier.

**L:** `finite operator` → `same-witness operator square` → `indexed uniform
producer` → `terminal BIDI` → `Clay promotion`. A lower state cannot be
promoted by renaming fields or by importing a stronger conditional record.

**P:** Construct the original-Wilson response operator and prove, on the same
cutoff witness, (i) response equals `constraintApply`, (ii) its Gram metric
equals the physical Wilson/Hessian operator, and (iii) the signed reserve is
relative to literal `M+epsilon`. Then feed that object into the existing
`PhysicalWilsonTransferCurlSquare` and indexed P.408 weld.

**G:** Promotion requires a source-attributed formal inhabitant of all three
equalities/inequalities, a uniform cutoff quantifier, and exact regressions
covering the same object. Numerical or finite-only checks cannot satisfy this
gate; Agda/Lean typechecking remains intentionally deferred per workflow.

**F:** The remaining distance is the missing original-Wilson-to-P.408
intertwining and its relative signed normalization estimate. The finite curl
operator is not an acceptable substitute because the non-flat defect and the
literal seam response are separate fields in the existing square.

### Source-native Riesz owner re-audit — 17 December 2026

The broader source-native physical surface was rechecked.  The repository
already owns `literalWilsonOperator` and its exact Riesz pairing in
`BalabanPath4SU2LiteralWilsonOperatorRieszExact.agda`.  The same-background
perturbation owner `BalabanP33LiteralPhysicalPerturbationAdapterExact.agda`
also constructs the literal Wilson second variation from the actual background
and field and transports the signed P.33 floor on that same perturbation.

This is a real strengthening of the physical forward edge, but it does not
close the P.408 weld: the Riesz operator is the source-native physical curl
operator, while the P.408 feature response is still only constrained by
`transferFeatureMatrixIsKKT` and `featureResponseIsLiteralSeam`.  No existing
theorem identifies the original varying-cutoff transfer insertion with that
Riesz operator or proves the literal `M+epsilon` reserve.  The owner audit now
checks these source-native surfaces explicitly, preventing them from being
mistaken for the missing transfer intertwining.

### Historical P.408 retained-response route audit — 17 December 2026

The older analytical route was checked before adding any operator wrapper.  The
source document `Docs/physics/YMClayTerminalFixedSmearUrsellCylinder20261208.md`
does contain substantial original-Wilson work: retained forest-family
composition, temporal-holonomy cancellation, positive full-slice transfer,
complete signed determinant propagation, and exact local signed identities.
Its own scope statements are decisive, however: the retained low-action and
neutral coherent response remain open, and the common positive physical
exponent is not proved.  The route therefore does not provide an inhabitant of
`PhysicalWilsonTransferCurlSquare` or
`OriginalWilsonRealSameWitnessReserve`.

The correspondence is explicit:

* historical retained-response estimates are evidence about the original
  measure, not a source-to-P.408 coordinate map;
* the finite insertion and Hessian checks establish the endpoint/interior
  formulas and physical operator assembly, but are not uniform in the
  varying-cutoff carrier;
* the existing indexed weld accepts the physical floor only after the same
  response, metric, and `M+epsilon` reserve are supplied.

This closes the search phase without manufacturing a false constructor.  The
active P0 is still the one same-object original-Wilson producer: an indexed,
cutoff-uniform inhabitant proving the original response/intertwining, the
physical operator/Gram equality, and the signed relative reserve.  The exact
regressions passed after the audit: CMP116/operator-owner audit, original
transfer insertion, 3520 finite Wilson-Hessian checks, terminal BIDI target,
and whitespace validation.  No Clay flag is promoted.

### P0 re-centering after the operator search — 17 December 2026

The follow-up finite controls confirm that the remaining work is an
interacting source theorem, not another representation defect:

* the native side-four SU(2) state preserves the original plaquette words and
  gauge covariance (45,056 exact checks);
* the local continuous-Haar score/Fisher/Hessian square passes (32 symbolic
  checks);
* the score-coordinate, dual-visibility, and normalized-probe implications
  pass, including their negative controls (15, 32, and 608 checks);
* the original-Wilson endpoint/interior insertion plus flat P.33 curl anchor
  passes (65 exact rational checks).

These results establish the finite forward edge and its algebraic BIDI middle.
They do not establish the required family-level implication on the literal
Wilson measure.  The active P0 is therefore the following single theorem on
the same moving witness, uniformly in cutoff:

`complete seam insertion = C h`, `hᵀ C h = projected Wilson Hessian`, and
`grossMargin * (M + epsilon) - residual ≤ mᵀ C† m`.

The first two equalities must be transported through the full marked transfer;
the last inequality must retain the signed physical response and all moving
normalization terms.  No further CSK, projection, or terminal adapter is
justified until this producer is inhabited.

### Certified-core and five-block owner audit — 18 December 2026

The concrete selected-background source leaf was audited with
[`check_ym_p408_certified_core_owner_audit.py`](../../scripts/check_ym_p408_certified_core_owner_audit.py).
The existing chain is complete after its inputs are supplied:

`CorrelatedSingletonExtractionCore`
→ certified interval owner budgets
→ literal selected plaquette family
→ five-block signed residual compiler
→ selected P.33 Wilson reserve.

The missing inputs are not hidden in that chain.  They are the physical
`coreAt`/interval enclosures and the charge-relative bounds for `R₁`, `R₂`,
`R₃`, `R₄`, and the lower bound for `G₁₁`.  The only numeric Round-40
coefficient fixture is explicitly tagged `synthetic_checker_fixture`; it is
not admissible evidence for the original Wilson family.  The audit therefore
closes another owner-search branch while preserving the actual P0: construct
those signed bounds on the same selected moving witness, then identify their
response/Gram carrier with the full original transfer and literal
`M+epsilon` normalization.

### Cross-language P.408 consumer audit — 18 December 2026

The sibling Lean workset was checked before treating it as a possible source
of the missing operator construction.  `YangMills/CSK10/P408CSK10P33Bridge.lean`
and `YangMills/CSK10/P408CSK10Bidi.lean` reproduce the existing terminal
consumer and its same-object algebra, but deliberately leave the physical
inputs explicit: the same-object response lower bound, the probe-variance
upper bound, the physical visibility estimate, and the P.33-to-CSK10 carrier
identification.  They therefore confirm the Agda boundary rather than
providing a hidden inhabitant.

The authoritative finite operator remains the existing P.408 coordinate/KKT
construction (`T = L*`, `C = L L*`) and the source-native Wilson Riesz
operator.  The unresolved theorem is their identification with the complete
original varying-cutoff transfer insertion on one Haar/SUN witness, together
with the signed `M+epsilon` reserve.  No additional map or adapter is
justified by the sibling Lean surface.

### Original finite-jet derivative boundary — 18 December 2026

`YMClayOriginalWilsonFiniteTwoSourceJetExact.agda` was inspected as the next
possible source of the transfer map.  It does provide the actual changing-
cutoff Wilson measure, same-measure one- and two-insertion expectations, and
the formal connected two-source jet.  Its module contract explicitly stops
short of identifying that formal jet with an analytic derivative of the
exponential generating functional.  Consequently it cannot yet produce the
conditional seam score `g`, its centered transfer feature, or the equality of
that feature's Gram with the physical P.33 Hessian.

The remaining forward theorem is therefore narrower than “find a source
coordinate”: establish finite-Haar differentiation for the original transfer
on the same marked witness, transport the full endpoint/interior insertion
sum into the physical P.33 operator, and retain the signed `M+epsilon`
normalization in the resulting relative lower bound.  The finite jet and
finite operator regressions are prerequisites, not substitutes for this
derivative-to-transfer theorem.

### Reflected-response bypass re-audit — 18 December 2026

The strongest non-P.408 alternative, [`YMClayP408ReflectedResponse20261214.md`](../physics/YMClayP408ReflectedResponse20261214.md),
was checked against the current BIDI target. Its reflected positive-transfer
square and visible-energy identities are valid finite controls, and its
continuous slice argument supplies nonzero spectral crossings at every fixed
cutoff. The crossing estimate still contains the normalized far-band weight
`D_far / D`; the source explicitly leaves open a cutoff-uniform positive lower
bound for that weight. Without it, the visible-energy lower bound can shrink
with the cutoff and cannot furnish the common `delta_G` required by the
same-witness consumer.

Thus the bypass reaches the same P0 requirement rather than replacing it: a
uniform physical reserve on the actual marked Wilson witness, with the moving
normalization retained. The finite reflected-response square is reusable
evidence, not a promotion route.

### Physical-forward-edge reduction — 18 December 2026

The selected physical owner was re-run against the shared BIDI consumers.  The
following edge is now closed on one actual selected background, field, and
gauge-zero tangent:

`selected physical tangent`
`→ literal Wilson Hessian ≥ (7/128 - 13/196608) ||h||²`
`→ P.33 terminal forward edge`.

This is supplied by
`BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda`,
`BalabanP408WilsonSignedCurlReserveExact.agda`, and the existing P.33
incidence identity.  The exact regressions `check_ym_selected_tangent_signed_reserve.py`
and `check_ym_p408_global_same_object_weld.py` pass; this is a physical-edge
result, not a Clay promotion.

Accordingly the P0 is reduced to one same-object transfer square, not another
CSK10 or terminal adapter:

1. On the same varying-cutoff Wilson witness, prove that the complete
   endpoint/interior insertion derivative is the literal P.408 feature
   response, including the moving marks and normalization `D=M+epsilon`.
2. Prove that its centered response Gram is the physical Wilson Hessian (or
   an explicitly equivalent projected P.33 quadratic) with one cutoff-uniform
   constant.
3. Transport the signed residual ledger through that equality, yielding
   `grossMargin * (M+epsilon) - residual ≤ mᵀ C† m`.

The existing selected physical reserve cannot discharge these items by itself:
it has the physical Hessian and curl floor, but not the original-transfer
response/Gram identification.  Conversely, the transfer insertion calculus
has the full endpoint/interior formula, but not the physical identification.
The admissible completion is therefore their direct same-witness square;
inventing a path-carrier or a second KKT metric would be a new object and is
out of scope.  Until this square is inhabited uniformly, both Clay flags
remain false.

### Route-S terminal boundary audit — 18 December 2026

The canonical endgame was audited with
[`check_ym_clay_route_s_boundary_audit.py`](../../scripts/check_ym_clay_route_s_boundary_audit.py).

### Restored H3 same-source compiler — 18 December 2026

The historical Round580 owner was audited and restored as
[`YangMillsH3ExactSelectedSpectrumRound580Exact.agda`](../../DASHI/Physics/YangMills/YangMillsH3ExactSelectedSpectrumRound580Exact.agda).
It constructs the P3 indexed spectrum with `source = Direct.spectrumSource`
definitionally and compiles it into the existing
`H3.LiteralSelectedSpectrumIsSameOSHamiltonian` consumer. This discharges
source-selection representation debt only; its two physical fields remain
explicit: the selected R281 spectrum must be the H2 reconstructed spectrum,
and the selected physical Hamiltonian must equal that H2 Hamiltonian. The
physical H3 level therefore remains conditional.

## Historical source-owner audit — 18 December 2026

The likely completion branches were checked directly, including the W1
source-normalization branch, the source-compilers branch, coherent-universal-
inhabitation, automated-factory-proof-weld, source-drain-consumer, and
canonical-convergence refs.  They all resolve to the same source-first
records already present in this worktree.  None contains an inhabiting
constructor for `PublishedLiteralTerminalKP`, pointwise literal-Wilson jet
localization plus the rooted charge tail, or the R281-spectrum to reconstructed
OS-Hamiltonian identification.  The branch audit therefore found no
recoverable completed proof to merge and no justification for promoting a
conditional field.

The restored R413/R415/R556 modules are genuine compiler owners and now form
the explicit finite chain

`R413 path replay → R444 carrier → R415 finite decay → R556 covariance shell`.

They still consume source-specific scalarization, physical calibration, and
same-carrier downstream fields.  Exact route regressions pass after the audit;
the three terminal physical obligations and `clayPromotion = false` are
unchanged.

The consumer-level regression set was rerun after this audit.  The Route-S
boundary, CMP116 owner, CSK10 five-role boundary/source handoff, P.408 global
BIDI, finite original-Wilson insertion, and 65-check score-weld regressions
all pass.  Their common result is fail-closed: the finite algebra and BIDI
compiler surfaces are present, while the physical source producer is not.
In particular, the score weld still reports the uniform source seam

`Wilson tangent norm = projected P.33 Hessian floor`

as open; the finite endpoint/interior insertion identity does not discharge
that cutoff-uniform statement.

### R338 producer audit — 18 December 2026

The existing R438/R435/R444 objects were checked as possible inhabitants of
the shared BIDI middle. They do not provide one. R438 supplies only the
literal CMP116 (1.26)--(1.29) rate split, while R435/R444 supply selected
marks, retained-fibre structure, and support coordinates. None supplies the
R338 fields still proof-bearing on the physical family:

* the differentiated response on the same varying-cutoff Wilson carrier;
* source-coordinate/root and source-distance identification;
* a positive tree-decaying source envelope; and
* the response-to-envelope inequality on the canonical common domain.

Therefore the R438/R435 route is a valid forward support compiler but cannot
be coerced into the backward physical source object. After an R338 source is
supplied, Route-S still requires the same-carrier Wilson expectation limits
and identification of the limiting R281 spectrum with the reconstructed OS
Hamiltonian. The P.408/P.33 weld, and even a completed R338 source, do not by
themselves set the Clay completion flag true.

The native-owner audit gives the corresponding P2/P1 split.  The native
Wilson algebra and thermodynamic producer compile directly to the exact
`PhysicalMeasureConvergenceData` carrier, and the source-first Wilson jet
route compiles directly to the exact R556 covariance carrier.  Their physical
leaves are still explicit: the R445 marked-tail/moment witnesses for P2, and
the source-first bidegree germ, pointwise localization, and rooted shell-charge
sum for P1.  These are terminal producer obligations, not further interface
work.

### R320/CMP116 backward trace — 18 December 2026

The P1 route was traced through its terminal consumer rather than treated as
an undifferentiated applicability gap. `R327` and `R338` already compile

`finite normalized demands`
`→ canonical common radius/domain`
`→ selected-J membership`
`→ R320 marked-decay payment`.

The first missing inhabitant is the source theorem on that exact physical
family: `CanonicalCommonDomainCMP116Source`. Its required fields are the
same-family differentiated magnitude, source root/distance, source envelope,
positive exponential tree-decay witness, and localization inequality on the
canonical domain. No active constructor supplies those fields. In particular,
`R327` cannot be promoted by itself, and the existing real original-Wilson
carrier cannot be substituted because its link-curve/source-coordinate and
envelope calibrations remain independent fields.

This closes the P1 backward audit: the next admissible implementation is a
source theorem on the literal family (or an equivalent direct original-Wilson
uniform envelope), not another domain, R320, P.408, or scalar adapter.

### R445 native-tail closure attempt — 18 December 2026

The tempting P2 shortcut was audited against the actual native Wilson
interfaces. `NativeWilsonThermodynamicInputs` supplies only reflected
pair-tail convergence, while `R445.MarkedPreferredExpectationInputs` requires
single-observable convergence for every bounded observable, a bounded-tail
witness, and the corresponding weak-convergence/uniform-integrability
obligation. The literal Wilson algebra does provide an identity observable and
pointwise unit bounds, but `NativeWilsonOSOperationsInputs` does not expose the
laws needed to identify `reflect(one)` with `one`, nor the expectation law that
would turn `(reflect(one) * observable)` into the individual observable tail.
Thus the pair-tail fields do not inhabit the R445 fields by definition or by
an existing theorem.

This is a genuine missing same-object input, not a missing import or an adapter
opportunity. The valid next weld must add either the actual reflection/unit and
expectation laws together with the specialization of native pair tails to the
R445 single-observable tail, or a direct R445 bounded-observable tail and
uniform-integrability certificate on the same selected family. Until that
certificate is supplied, P2 remains conditional and the Clay flag remains
false. The existing P.408 middle does not discharge this P2 obligation.

### Selected-limit authority negative control — 18 December 2026

The real CMP119 carrier has an additional semantic defect that the BIDI middle
must not hide. `YangMillsFinitePhysicalMeasureLimitExact` defines the continuum
expectation as `Seq.limit sequenceLimit finiteSequence`, while the canonical
selected-convergence field is then discharged by `refl`. Since
`RealSequenceLimitByVanishingError` supplies the limit operation as an
authority and only constrains it when a vanishing error witness is provided,
the finite Wilson family alone does not determine its continuum expectation.

The exact negative control is
[`check_ym_selected_limit_authority.py`](../../scripts/check_ym_selected_limit_authority.py):
it holds every finite normalization, positivity, and reflection receipt fixed
and constructs two legacy selected limits, `0` and `1`, both accepted by the
reflexive convergence interface. A zero-error witness correctly rejects the
false target `1`. This is a semantic non-implication, not a numerical issue.

The corresponding formal source surface is now
`YangMillsFinitePhysicalMeasureLimitExact.agda`: its
`PhysicalSelectedTailWitness` derives convergence through
`Seq.limitFromVanishingError`, and `asPhysicalTailCylinderLimitData` feeds the
existing cylinder-limit consumer with the witnessed target. The legacy
`asCylinderLimitData` path remains explicitly historical and must not be used
as evidence of physical tail convergence.

Accordingly, the same-family tail coordinate in the shared middle must be a
physical target/error/vanishing witness for the actual changing-cutoff Wilson
expectations (and their reflected products), not merely an arbitrary
`Seq.limit` authority. This tightens P2's acceptance condition and identifies
the exact repair surface without adding a new terminal adapter.

The existing generic T5 tail object is now connected to that surface by
`BalabanClayT5PhysicalSelectedTailWeldExact.agda`. Its
`PhysicalAbsoluteTailFamily` requires the real absolute-distance/order
interpretation and physical vanishing of the target tail; the compiler then
constructs `PhysicalSelectedTailWitness` for the existing CMP119 carrier.
Thus the remaining P2 work is one concrete same-family T5 witness, not a
second convergence theory or a new measure.

### P2 route correction — real CMP119 carrier

The rational native/R445 interface is not the only P2 route. The repository's
`YangMillsClayPinnedCMP119CovarianceCarrierExact.agda` constructs the actual
real CMP119 expectation carrier from the pinned finite normalized family, with
boundedness and uniform integrability definitionally attached. On that same
carrier, `YangMillsClayCMP119RealSelectedWilsonH2Exact.agda` constructs all
three selected expectation limits through `selectedExpectationLimits`; no
R445 single-observable tail theorem is needed.

This changes the P2 min-cut, but does not pay it: the real route still needs
an inhabitant of `CMP119RealSelectedWilsonPresentation`, namely the selected
left/right observables as products of the literal Wilson cylinder and the
same multiplication operation. Therefore P2 is now an alternative choice:

* rational native route: R445 marked tail/UI inputs;
* real CMP119 route: same-object Wilson presentation on the pinned carrier.

The second route is the preferred bidi middle for the terminal OS consumer,
because it retains the actual finite family and makes the three limits
compiler-owned. Its remaining physical field is narrower than the rational
route but still uninhabited in the current repository. The audit regression
now checks both routes explicitly.

### Real-carrier P2 backward audit — 18 December 2026

The real-carrier option was traced one level further through
`YangMillsClayCMP119H1OS4AttachmentRound583Exact.agda`. The upstream OS4
meaning provides finite Wilson-*span* density and selected-test span
representations. The terminal `CMP119RealSelectedWilsonPresentation`, however,
requires a stronger object: every selected R281 left and right test must be a
single product of loop observables, with the same Wilson multiplication as the
CMP119 cylinder algebra. No active constructor supplies that product
representation; the only occurrence of the presentation is as a required
field of the physical H5 package.

Consequently the real route removes the R445 tail/UI obligation but does not
remove P2. Its exact remaining witness is the span-to-product same-object
identification (or a direct change to the terminal consumer, which is not
admissible without preserving the stronger physical statement). The audit
rejects the tempting degenerate construction that labels arbitrary selected
tests as Wilson loops: it would satisfy the weak `WilsonCylinderBoundData`
shape while losing the literal Wilson provenance and would not be a valid BIDI
middle.

The terminal boundary check confirms the distinction: `LiteralWilsonSelectedExpectationLimits`
is parameterized by an `R315.PairwiseWilsonCylinderPresentation`, so the real
carrier's arbitrary-test convergence theorem cannot be substituted directly.
`CMP119RealSelectedExpectationLimits` is useful evidence that expectation
limits themselves are cheap on the real carrier, but it is not an inhabitant
of the literal Route-S P2 proposition until the Wilson presentation is welded
to the selected tests.

### Direct original-Wilson middle audit — 17 December 2026

The direct source search found a stronger existing middle; this is a material
reduction, not another adapter.  The pair
`YMClayD1OriginalRealCMP116VariableCutoffExact.agda` and
`YMClayD1OriginalFullWilsonSmallLargeFieldExact.agda` is already the actual
changing-cutoff original-Wilson route.  Its forward compiler is:

`actual original Wilson jet`
`→ original connected covariance`
`→ cutoff-uniform geometric shell`
`→ full original-Wilson clustering consumer`.

The reverse audit is equally important.  The middle is inhabited only from a
`OriginalRealCMP116PhysicalSelection`, whose theorem-bearing fields include:

* selected CMP116 pair admissibility and same-original-Wilson jet
  identification;
* the cutoff/volume-uniform source envelope; and
* the physical, cutoff-independent geometric-rate calibration.

The full-Wilson compiler then sets the large-field remainder to zero only
because those fields already assert the full original covariance bound.  It
does not manufacture the estimate.  Therefore this route removes the
possibility that the remaining P1 issue is a representation mismatch, but it
does not pay the physical source estimate.  The exact remaining forward ↔
middle ↔ backward cut is the pair of analytic source fields above, followed
by the already-compiled continuum and same-H consumers.

This is guarded by the Route-S boundary audit.  It must continue to report the
direct original-Wilson compiler as present while reporting its source estimate
and geometric calibration as conditional.  Promoting either flag without
those fields would be a false completion.

### All-times BIDI owner audit — 17 December 2026

The exact shared middle is already implemented in
`YMClayOriginalWilsonMarkedOS1AllTimesProducerWeldExact.agda`.  Its object is
not a new representation: it keeps one literal Wilson marked source, one
R556 covariance carrier, one R551 continuum limit, and one R281 all-pairs/all-
times spectrum.  Its forward and reverse consumers are therefore correctly
joined:

`literal W1/W3 source`
`↔ one all-times R556/R551 carrier`
`↔ one R281 same-H spectrum`.

This resolves the earlier concern that a separate spectrum or a separate
test family might be selected for each time or pair.  It does not supply the
source itself.  `OriginalWilsonMarkedOS1PhysicalInputs` still requires the
bounded Wilson test family, exact original decoding/translation geometry, and
the `LiteralWilsonMarkedLocalizationSource` W1/W3 fields.  The latter are the
actual mixed-log response and connecting-cluster localization estimates, not
formal carrier equalities.  The H3 same-spectrum witness remains the final
same-H physical field.

The Route-S audit now guards this all-times owner directly.  The remaining
proof target is consequently source construction plus the H3 same-H witness,
not another BIDI or carrier adapter.

### H3 type-level min-cut — 17 December 2026

The H3 search was checked against the existing physical-spectrum owners.  The
available `PhysicalSpectrumInterpretation` records prove only

`no positive R281 subgap`
`→ separation for a supplied physical Hamiltonian`.

That is weaker than the P3 field actually consumed by the terminal route:

`SpectrumOfReconstructedHamiltonian H₂.reconstruction R281-spectrum`.

The direct same-H mass-gap record and the real CMP119 H3 record both retain
this relation as an explicit field.  Their Hamiltonian-equality fields can
identify a supplied physical Hamiltonian with the literal/H2 Hamiltonian, but
they do not prove that the R281 spectrum is the spectrum of that Hamiltonian.
Thus no existing constructor can be wired into P3 by definitional equality;
the missing H3 theorem is exactly the spectrum-to-H2-OS identification, not a
generic Hamiltonian adapter or another gap estimate.

### P1 source-owner min-cut — 17 December 2026

The literal WEXT route was traced one level deeper.  The repository already
has the complete source-side compiler chain:

`literal two-Wilson KP family`
`→ normalized source-first Wilson jet`
`→ CMP116 pointwise charge/two-support tail`
`→ R556/R551 WEXT carrier`.

The remaining source fields are exactly the ones carried by
`BalabanLiteralTwoWilsonSourceFirstJetLocalizationExact.agda` and
`BalabanLiteralTwoWilsonCMP116ConnectingTailExact.agda`: the normalized
physical log jet must be the sum of the actual KP cluster germs, each literal
cluster jet must obey its physical shell charge, and the integrated charge
sum must fit the physical rooted shell.  The underlying six-factor activity
producer is present, but its `literalSixComponentAnalyticInputsLevel` remains
conditional.  Therefore “finite literal-Wilson clustering” is not an
unshaped missing theorem: its exact remaining physical min-cut is pointwise
jet localization + charge-tail summation + the six-component analytic input,
or an equivalent direct original-CMP116 envelope/rate proof.

The constructor-instance audit found no concrete inhabitant of
`LiteralTwoWilsonSourceFirstKoteckyPreissFamily` in the active Yang--Mills
source lane.  The repository contains its records, projections, and exact
downstream compilers, but no source-family value that supplies the analytic
fields.  The similarly named CMP98 path-family records are a different
observable/source object and cannot be reused as this Wilson P1 witness.

A whole-repository search confirms this is not a directory-routing miss: the
only occurrences of the YM source-family type are its definitions and
projections.  The alternate `ConcreteEndpointSourceBundle` / reconstructed-
Hamiltonian route is likewise only a required-input record; no concrete bundle
instantiates its clustering and spectrum authorities.  The next proof must
therefore inhabit the Wilson source estimates or the equivalent direct
original-CMP116 envelope, rather than import an overlooked constructor.

### Source-first owner reconciliation — 18 December 2026

The later source-first files were audited against the Route-S list.  They do
not open a second route; they refine the same route into seven source families
tracked by `YangMillsClayCriticalPathRound558Exact.agda`:

`A3 selected cylinder`
`→ T1 finite/OS same family`
`→ T5 quantitative source`
`→ B1 source-first Wilson WEXT`
`→ B2 same-H transfer coordinate`
`→ G1 actual compact-simple source`
`→ H6 Ward/nontriviality kernel`.

The reconciliation is:

* R573–R576 make the normalized cumulant, rational absolute covariance,
  mixed-log expansion, and WEXT assembly compiler-owned once the actual W1/W3
  Wilson source is supplied.
* R577 makes the Hamiltonian identity definitional by indexing the transfer
  coordinate from the OS reconstruction; it does not prove the transfer
  semigroup calibration.
* R571 packages the actual-group quantitative and five-block owners, but its
  source-first level remains conditional.
* R558 explicitly retains the conservative C-layer and H6 route; the seven
  family path is therefore a dependency reduction, not a completed Clay
  witness.

The next direct implementation target is consequently the original W1/W3
source inhabiting `YangMillsPreferredWilsonWEXTSourceRound576Exact.agda`, with
the same physical family reused by R577, R551, and the terminal OS consumer.
The P.408 square is useful only if it supplies that W1/W3 source on the
identical carrier; otherwise it remains evidence for an intermediate edge and
must not be promoted.

The human-readable route map is
[`YM_SourceFirst_BIDI_20261218.svg`](../physics/YM_SourceFirst_BIDI_20261218.svg).
The imported Route-S Lean artifact pays the literal Wilson compiler and
terminal assembly, but explicitly does not manufacture physical inputs.  The
Agda boundary contains exactly three required physical classes:

* finite literal-Wilson clustering;
* the three same-carrier Wilson expectation limits;
* identification of the R281 spectrum with the actual reconstructed OS
  Hamiltonian.

The audit passes and confirms all three remain conditional.  It also confirms
that the P.408/P.33 same-object weld is a genuine intermediate construction,
not a Route-S completion witness.  Therefore the current ZKP frame is:

`O`: the original Wilson finite family, the OS reconstruction, and the
terminal Route-S consumer are the authoritative owners.

`R`: inhabit the three physical Route-S inputs on one literal Wilson family,
then assemble the already-paid terminal theorem.

`C`: the P.408 same-witness source square, the Route-S three-input boundary,
and the F1/F3/F4 frontier records.

`S`: finite P.408 algebra and Route-S compiler surfaces are paid; the physical
family-level inputs and continuum/reconstruction identifications are not.

`L`: finite same-object weld → uniform physical producer → continuum/OS
identification → terminal Clay conclusion.

`P`: use the existing literal Wilson/T5 carrier and direct Route-S consumers;
do not create another KKT or path-carrier adapter.

`G`: promotion requires inhabited same-family physical fields, exact source
attribution, and a terminal consumer whose proof level is no longer
conditional.

`F`: the remaining distance is not merely CSK10.  It is the physical
inhabitation of the Route-S boundary (or a stronger existing F1/F3/F4 route)
after the P.408 square is closed.

### Terminal route selection and completion test — 18 December 2026

### Recovered literal two-Wilson theorem owners — 18 December 2026

The TOE import audit exposed three zero-byte theorem-owner modules:
`BalabanLiteralTwoWilsonR413FourStageConstructorExact.agda`,
`BalabanLiteralTwoWilsonR415CompletionExact.agda`, and
`BalabanLiteralTwoWilsonR556CompletionExact.agda`.  Their last theorem-bearing
repository versions were restored verbatim into the working tree.  The
restored chain is now explicit:

`R413 path replay`
`→ R444 twice-marked carrier`
`→ R415 finite covariance decay`
`→ R556 quarter-dyadic Wilson carrier`.

The Route-S audit now guards the three owner declarations and all exact
Python/SymPy route regressions pass.  This repairs a terminal import defect;
it does not inhabit the physical R413/R445/R451 inputs and therefore does not
change the Clay promotion flag.  In particular, it is not evidence for the
same-witness P.408 reserve or for the R281-to-reconstructed-Hamiltonian H3
identification.

The current route choice is now explicit.  The P.408/P.33 construction is an
intermediate BIDI object, not the Clay terminal.  It proves a useful forward
physical reserve and exposes the exact same-witness transfer square, but the
Route-S terminal consumes a different object: a continuum literal-Wilson
clustering bound attached to the same reconstructed OS Hamiltonian.

The shortest admissible completion path is therefore:

`original Wilson family`
`→ finite WEXT shell on the exact selected covariance`
`→ same-family continuum Wilson limit`
`→ half-rate bound on the reconstructed Hamiltonian`
`→ physical mass-gap certificate`
`→ literal-Y attachment`
`→ Route-S terminal theorem`
`→ Clay solution`.

The existing owners already compile every arrow after the physical inputs:

* `YangMillsSourceFirstWilsonCovarianceExact.agda` makes finite-to-continuum
  covariance convergence compiler-owned once the exact WEXT carrier is given.
* `YangMillsWilsonContinuumClusteringExact.agda` transfers the finite shell to
  the continuum half-rate bound.
* `YangMillsWilsonSameHMassGapRound552Exact.agda` and
  `YangMillsSourceFirstWilsonMassGapRound557Exact.agda` compile that bound to
  a mass-gap certificate, subject to the same-H transfer coordinate.
* `YMClayRouteSToLiteralYGapAttachmentExact.agda` performs the literal-Y
  transport once the certificate has the same Hamiltonian and gap.
* `YMClayLiteralTopDownRouteSClosureExact.agda` assembles the official Clay
  solution from the Route-S integration and the already-paid structural/local
  field inputs.

Consequently, the completion test is not “P.408 `clayPromotion` becomes true”.
It is the conjunction of these three same-object physical obligations.  P1
has two admissible existing owners, which are alternative source proofs of the
same requirement rather than additional obligations:

1. `WEXT` shell: the original Wilson covariance is bounded by the half-rate
   shell on the exact physical marked family, uniformly in cutoff.  This can
   be supplied either by the direct original-CMP116 covariance envelope/rate
   route, or by the literal W1 mixed-log plus W3 connecting-cluster
   localization route.  Both compile to the same R556/R551 middle.
2. Continuum carrier: the same Wilson pair, translation, support distance, and
   scalar order converge on the same carrier.
3. Same-H attachment: the resulting decay coordinate is the spectrum/transfer
   coordinate of the OS Hamiltonian used by the literal-Y endpoint.

The P.408 square remains reusable evidence for obligation 1 only if its
response/Gram identification is proved on that same carrier.  It cannot be
used as a substitute for obligations 2 or 3, and no generic adapter may be
promoted as their inhabitant.  Until all three obligations are inhabited, the
Clay completion flag must remain false.

This is the bidirectional acceptance rule for the next implementation round:

`forward Wilson shell`
`↔ one exact physical Wilson/OS middle`
`↔ backward same-H spectral consumer`.

The middle is accepted only when it carries the literal field, moving
normalization, cutoff family, continuum limit, and reconstructed Hamiltonian
identity together.  A P.408-only middle is intentionally rejected as
insufficient.  The exact Python boundary audit is
[`check_ym_clay_route_s_boundary_audit.py`](../../scripts/check_ym_clay_route_s_boundary_audit.py).

### Route-wide terminal audit — 17 December 2026

The older Balaban RG route was re-audited as a possible bypass of the three
Route-S physical inputs.  It is not a bypass.  `BalabanRGStepVLane.agda`
consumes the Step-V certificate through explicitly imported or postulated
DLR-LSI, lattice-gap, A2/B6, and RG-Cauchy witnesses.  Its state deliberately
retains `clayYangMillsPromoted ≡ false`.  `YMMassGapRoute.agda` likewise records
the physical action/Hamiltonian, common-core, OS evolution, finite-to-continuum,
and continuum OS/Wightman fields as false, with equality proofs to false.

The current owner-to-obligation map is therefore:

* P1: `BalabanCMP116DifferentiatedLocalizationSourceExact.agda` owns the
  source theorem ABI and Cauchy lift, while the selected physical
  coordinate/radius calibration remains conditional.  The direct R320 and
  W1/W3 routes are alternative producers of this one WEXT shell, not extra
  adapters.
* P2: `BalabanClayT5MarkedPreferredExpectationRound445Exact.agda` and
  `YMClayLiteralWilsonP2NativeMeasureExact.agda` compile the marked moments and
  native Wilson expectations.  The bounded-observable tail and same-family
  convergence fields remain conditional.
* P3: `YangMillsH3ExactSelectedSpectrumRound580Exact.agda` removes the
  representation mismatch and compiles the endpoint, but its exact R281
  spectrum-to-H2 Hamiltonian equality remains a physical input.

The acceptance middle must consequently carry, in one indexed object, the
literal Wilson field and moving mark, the cutoff family, the continuum limit,
and the reconstructed OS Hamiltonian identity.  A finite P.408/P.33 square,
an imported RG theorem with postulated physical witnesses, or a scalar equality
between differently indexed gaps cannot inhabit that middle.  No promotion
flag was changed by this audit.

### Direct H3 owner audit — 17 December 2026

The H3 search also checked the older real CMP119 route rather than treating
Round580 as the only endpoint.  `YangMillsClayCMP119CoreSemigroupH3Exact.agda`
already provides `coreH3AsLegacy`: once one `CMP119CoreSemigroupH3` witness is
present, it constructs the legacy same-OS H3 record directly.  Its selected
R281 covariance equality is definitionally attached to the H2 core
semigroup, and the physical Hamiltonian is the reconstructed one; no further
representation adapter is warranted.

The remaining fields of that same witness are the actual physical theorem:
the OS transfer-semigroup realization, exact Wilson matrix-element identity,
nonzero selected overlap/cyclicity, and physical-sector spectrum completeness.
Thus the H3 gate is reduced to one existing consumer input, not an additional
source-coordinate weld.  The Round580 compiler remains useful for the rational
source route, but neither route inhabits the physical H3 field on its own.  The
Clay flag remains false.

### Reverse-solved Route-S BIDI middle — 17 December 2026

The forward/backward intersection was checked explicitly rather than by adding
another adapter.  The shared middle is one indexed physical Wilson carrier,
with the same marked normalization, cutoff family, continuum limit, and OS
Hamiltonian.  Its projections preserve the endpoint requirements:

* forward: uniform CMP116/Wilson localization and same-family tail convergence;
* backward: the same tail convergence, plus transfer-semigroup matrix-element
  identification and overlap/spectrum completeness.

The finite W1 measure identity, finite R445 deficit bound, and all-times index
shape inhabit only the structural carrier portion.  They do not inhabit any of
the three analytic coordinates.  The executable dependency check is
[`check_ym_route_s_bidi_terminal_middle.py`](../../scripts/check_ym_route_s_bidi_terminal_middle.py).
It fails closed and currently reports all three gates open.  This is the exact
BIDI result: the common middle is now normalized, but no endpoint implication
has been inverted into an analytic estimate.  The Clay completion flag remains
false until one genuine same-family physical witness supplies all three gates.

### Selected-distance BIDI interface repair — 17 December 2026

The focused owner audit found a genuine contract defect in
`BalabanLiteralWilsonMarkedLocalizationSourceExact.agda`: its downstream
semantic record quantified over every candidate distance function.  That is
the impossible universal rejected by
`YMClayWilsonWEXTSelectedDistanceNonVacuityExact.agda` (the zero distance
would force `0 ≡ 1`).  The record now carries one selected physical distance as
part of its type and requires Euclidean-time support only for that distance.
The OS1 producer and R445 two-mark family were updated to pass the selected
metric directly.  This repairs the forward-to-middle carrier contract; it does
not prove the selected metric, the CMP116 rate, or the OS spectrum theorem.
The parallel normalized marked-jet producer was repaired to carry the same
selected-distance parameter, and its source-first caller now passes that exact
metric as well.

The backward coordinate is now audited at the actual H3 field granularity:
the shared middle must contain (i) the OS transfer-semigroup realization,
(ii) the exact Wilson matrix-element identity, (iii) selected overlap/cyclicity
for the physical sector, and (iv) physical-sector spectrum completeness.  H2
and H5 provide the reconstructed Hamiltonian and package plumbing, but
`coreSameOSH3` remains an explicit field; none of those four premises is
silently inherited from H2.

For P2, the exact algebraic middle is the existing
`SelectedExpectationTripleWeld` in
`BalabanRationalRealConnectedCovarianceExact.agda`.  Its compiler proves the
rational-to-real connected covariance and magnitude identities from the three
same-observable expectations.  The missing physical input is therefore the
producer of that triple on the same changing-cutoff Wilson family; finite
R445/W1 identities do not supply it automatically.  The BIDI checker now
 tracks this triple separately from tail convergence.

The backward audit also now records the non-duplicative route: the four H3
fields may be discharged by one same-H OS transfer/spectrum authority, if it
is indexed by the same Wilson family.  This is the shape of the existing
R552/R331 route; it is not permission to assert the authority without its
physical transfer-coordinate and Wilson matrix-element hypotheses.  The
executable checker tests both the fine-grained H3 route and this compressed
same-H route, avoiding needless re-proving of equivalent terminal leaves.

The plain-language BIDI view is rendered by
[`scripts/ym_route_s_bidi.svg`](../../scripts/ym_route_s_bidi.svg), generated by
[`scripts/render_ym_route_s_bidi.svg.py`](../../scripts/render_ym_route_s_bidi.svg.py).
It is explanatory evidence only: the forward and backward arrows meet at one
indexed Wilson family, while the three analytic gates remain explicit.  The
executable route check remains
[`scripts/check_ym_route_s_bidi_terminal_middle.py`](../../scripts/check_ym_route_s_bidi_terminal_middle.py).

The rendered view marks the real pinned-carrier expectation tails as paid and
reserves the red gates for literal Wilson provenance, CMP116 localization, and
same-H OS identification.

### Concrete-endpoint consumer audit — 18 December 2026

The proposed direct Route-S projection was checked against
`YangMillsConcreteEndpointSemanticsRound511Exact.agda` and rejected as
duplicate: `ConcreteEndpointSourceBundle.gapCertificate` already feeds its
own clustering data, Euclidean-to-Hamiltonian authority, spectrum authority,
and typed Hamiltonian equality into the existing OS compiler.  No second
bridge is needed.  The P3 obligation is the inhabitation of that existing
same-family source bundle (or an equivalent same-H Wilson authority), not
another terminal adapter.

### Real-carrier expectation-tail reduction — 18 December 2026

`CMP119RealSelectedExpectationLimits` was audited as an actual consumer.  Its
three convergence fields are produced directly by the R278 carrier theorem;
the Wilson presentation argument was phantom and unused in the proof body.
It has been removed from that consumer.  This discharges the real-carrier
expectation-tail sub-obligation on the actual pinned family.  The stronger
singleton Wilson presentation remains separate physical provenance for the
literal H2/OS package and is not silently claimed by this reduction.
The formal level is exposed as `cmp119RealSelectedExpectationTailLevel`.

### Terminal-consumer BIDI ownership audit — 18 December 2026

The terminal route is normalized around the existing indexed compiler, not
around CSK10.  `IndexedPhysicalWilsonP408Calibration` feeds
`indexedPhysicalWilsonToPhysicalSameWitnessBidi`, and the P.33
`P33SameObjectProducer`/charge-eighteenth route feeds the same physical
same-witness middle.  This is the forward-edge/intermediate-object/backward-
edge junction consumed by the P.408 reserve and terminal transfer machinery.

The executable route audit records that this terminal compiler is present and
separately reports the remaining producer obligations.  CSK10 remains a valid
finite insertion/algebra route, but it is not the terminal owner and cannot
discharge the indexed physical calibration by itself.

The remaining analytic gates are therefore precisely:

1. cutoff-uniform CMP116/Wilson localization on the original family;
2. same-family thermodynamic/continuum tail convergence for the literal
   Wilson presentation; and
3. one same-H OS transfer/matrix-element/overlap-spectrum authority indexed
   by that same family.

The route audit is intentionally fail-closed: the existing terminal compiler
does not promote any of these physical inputs.

### R413-to-R415 same-family compiler — 18 December 2026

The R415 tail consumer now has a direct source-native compiler from
`LiteralTwoWilsonR413FourStageSource`.  Its response, connected-core path, and
physical decay calibration are all indexed by the single R413-derived R444
object before entering `LiteralTwoWilsonR415Source`.  This removes a genuine
same-family representation defect: three independently supplied R415 fields
could previously be assembled over mismatched four-stage data.

This closes the source-index weld only.  It does not prove the R413 source,
the R445 mixed-log estimate, the R451 physical calibration, or the original
Wilson thermodynamic limit; those remain analytic producer inputs.

### R278/R556 tail compiler boundary — 18 December 2026

The same-family limit theorem is not an additional independent analytic
construction once the exact R556 carrier exists.  `indexedAsContinuumClustering`
constructs the R551 consumer from the literal R278 covariance carrier, and its
three-moment convergence is supplied by R278.  The BIDI audit now records this
compiler as paid while keeping the physical R556/WEXT source and literal
Wilson presentation separate.

Thus the tail gate is reduced to inhabiting one source-side carrier with its
finite WEXT bound, bounded Wilson tests, support-time identity, and order
closure.  No second continuum-limit adapter or independent expectation limit
is permitted.

### Round580 OS compiler boundary — 18 December 2026

The selected-spectrum side has the same shape.  `YangMillsH3ExactSelectedSpectrumRound580Exact.agda`
already compiles the selected R281 source into the H2-reconstructed endpoint
shape and exposes `asEndpointH3`; its compiler level is machine-checked.
Therefore the remaining OS obligation is not another R281/H3 representation
adapter.  It is one physical same-H authority inhabiting that endpoint: the
Wilson transfer semigroup/matrix-element identity together with the selected
cyclic overlap and physical-sector spectral completeness.

The BIDI audit now records the Round580 compiler as paid while keeping its
physical authority open.

### CSK10 relative-reserve weld — 18 December 2026

The typed CSK10 route now has an exact consumer-facing reserve theorem:
`csk10TypedBridgePreservesGramReserve` in
`BalabanP408PhysicalWilsonReserveReductionExact.agda` transports
`δ·D ≤ Gram` to `δ·D − residual ≤ Gram` on the same literal witness.  The
residual is required to be nonnegative, and no replacement of `D=M+ε` is
introduced.  The global BIDI audit checks this weld and its rational order
instance.

This is a completed algebraic middle, not a physical promotion.  The theorem
still requires the actual cutoff-uniform typed CSK10 bridge; it does not prove
CMP116 localization, the literal Wilson tail, or the same-H OS authority.

### R415-native same-carrier tail compiler — 18 December 2026

`BalabanLiteralTwoWilsonR556CompletionExact.agda` now exposes
`LiteralTwoWilsonR415NativeFamily` and `asR556FromR415NativeFamily`.  The
family fixes one R444 carrier for every `(cutoff,left,right)`, requires the
R445 response cutoff and observable identities explicitly, and transports the
existing R415 finite physical-envelope estimate into the exact R278 covariance
used by R556.  R278 then supplies the continuum convergence on that same
indexed family.

This pays the representation/limit weld for the native R445 route.  The
remaining fields are source mathematics on that family: the quarter-amplitude
bound, physical half-power calibration, support/time identity, bounded tests,
and order closure.  No alternate expectation measure or independent tail
compiler is introduced.

The existing `LiteralTwoWilsonQuarterDyadicFamily` now compiles directly into
this native family through `quarterDyadicFamilyToR415NativeFamily`: its R445
response, R453 path, R450 separation, quarter-amplitude bound, order
reflection, and downstream test semantics are reused on the same R444 index.
Thus the R415-native family is not a new conditional source owner; it is a
consumer-facing normalization of the existing quarter-dyadic source.
The direct composite `asR556FromQuarterDyadicFamilyViaR415` now exposes the
complete route to the existing R556 consumer in one term.

## Route-S bidi shared middle — 17 December 2026

`YMClayRouteSBidiSharedMiddleExact.agda` now records the normalized
forward-edge/backward-edge intersection.  Its constructor preserves the
original carrier and projects the exact forward and backward propositions; it
does not weaken a tail theorem, manufacture CMP116 localization, or infer an
OS transfer/spectrum identity.  The Python route audit checks these projections
and the fail-closed physical promotion flag.

The accompanying [Route-S bidi diagram](../diagrams/YMClayRouteSBidiSharedMiddle.svg)
is a plain-language visual proof map.  It makes the completion condition
explicit: populate the three red gates on the original Wilson witness—uniform
CMP116/Wilson localization, same-family tail inhabitation, and OS
transfer-spectrum identification—then the existing P.408 and H3 consumers
compose.  This is a genuine boundary normalization, not a Clay promotion.

The junction is explicitly same-witness: it requires equality of the forward
and backward carrier witnesses and equality of their same-family tail
propositions.  Merely sharing a carrier type was insufficient for the BIDI
invariant.  The backward projection transports the shared tail through that
equality, so an unrelated limit theorem cannot enter by type coincidence.

## Cross-reference audit of source/compiler branches — 18 December 2026

The canonical local branches `ym-source-compilers-master`,
`local/master-pre-source-materialisation`, and `integrate/remaining-prs`, plus
the relevant remote refs, were searched for exact owner symbols rather than
similar filenames. They contain the same conditional surfaces:

* `OriginalRealCMP116PhysicalSelection` still requires
  `uniformSourceEnvelope` and the original-Wilson response identification;
* the native R445 route still requires the bounded-observable tail and
  uniform-integrability inputs;
* `CMP119CoreSemigroupH3` still requires the same-H matrix-element,
  cyclic-overlap, and physical-spectrum-completeness fields.

No alternate branch contains an inhabiting constructor for those fields. This
closes the branch-recovery search and confirms that the current shared middle,
rather than stale branch material, is the authoritative route.

### Three-gate normalization — 18 December 2026

The BIDI surface and executable audit were normalized to the actual analytic
min-cut.  The rational/real expectation triple is retained as an explicit
same-carrier attachment, but it is not counted as a fourth physical theorem:
it belongs to the literal Wilson presentation whose tail must converge on the
same changing-cutoff family.  The remaining analytic gates are exactly:

1. cutoff-uniform CMP116/Wilson localization on the original family;
2. same-family thermodynamic/continuum tail convergence for that literal
   Wilson presentation; and
3. one same-H OS transfer, Wilson matrix-element, overlap/cyclicity, and
   physical-spectrum authority indexed by the same family.

This is a classification repair, not a promotion.  The shared-middle
constructor still requires the carrier weld and exact carrier/tail equalities,
and `routeSBidiPhysicalPromotion` remains false.  R278 remains the compiler
for expectation limits after the exact carrier is inhabited; it does not
inhabit the Wilson source, CMP116 localization, or OS authority.

### Shared-middle soundness repair — 18 December 2026

The first version of `YMClayRouteSBidiSharedMiddleExact.agda` stored the edge
requirements only as `Set`-valued proposition types.  That allowed the
constructor to project a type while carrying no inhabitant, so it was not yet
an accepting BIDI middle.  The surface now carries explicit witnesses for the
carrier weld, CMP116 localization, same-family tail, and transfer-spectrum
identification; its forward/backward projections return typed acceptance
records containing those witnesses.  The carrier universe was widened to
`Set₁` so the existing proof-bearing Wilson/H3 records can be used as carriers.

This repairs a genuine formal defect in the intermediate object.  It does not
invent any of the three physical witnesses: the promotion flag remains false
and the executable audit still reports the same three analytic gates open.

### Same-witness tail equality repair — 18 December 2026

The first witness-carrying repair still equated only the forward and backward
tail proposition types.  That was insufficient for the stated same-witness
BIDI invariant: two inhabitants of the same transported tail type could still
be joined without an equality between those inhabitants.  The constructor now
requires the transported forward tail proof to equal the backward tail proof,
stores that equality in the shared middle, and returns the backward edge's own
tail witness.  The module also exposes the equality as a rewrite theorem for
terminal consumers.  This closes the proof-object identity at the junction
while leaving the three physical analytic gates fail-closed.

### Direct Route-S terminal projection — 18 December 2026

The official `LiteralWilsonRouteSPhysicalInputs` consumer previously had no
constructor from the shared middle and stored its three fields at `Set` level,
which could not carry the existing proof-bearing `Set₁` source objects.  It is
now `Set₂`-valued and `routeSPhysicalInputsFromSharedMiddle` projects the same
middle witnesses directly into its P1/P2/P3 fields: localization, same-family
tail, and OS transfer-spectrum identification.  This is a direct consumer
construction, not a new adapter or an analytic promotion.  The three fields
remain open unless the shared middle itself is inhabited.

### Same-H weld normalization — 18 December 2026

The generic BIDI constructor is retained for auditing independently supplied
edges, but it is not the preferred physical route: it can require separate
tail equalities from separate endpoint records.  The canonical physical
surface is now `RouteSSameHPhysicalWeld` in
`YMClayRouteSBidiSharedMiddleExact.agda`.  One record owns the indexed carrier,
the CMP116/Wilson localization witness, the same-family tail witness, and the
same-H transfer/spectrum witness.  `routeSSameHForward`,
`routeSSameHBackward`, and `routeSSameHSharedMiddle` derive both edges and the
intermediate object from that record; the carrier and tail joins are therefore
reflexive and preserve the literal witness.

This is the requested forward edge ↔ one intermediate object ↔ backward edge
construction.  It removes a genuine interface loophole, but it is not a proof
of the physical weld: `routeSSameHPhysicalPromotion` remains false until a
same-family analytic source inhabits all four fields.  The remaining
substantive work is therefore unchanged and sharply typed: construct that
same-H object with (i) cutoff-uniform original-Wilson CMP116 localization,
(ii) thermodynamic/continuum convergence on the identical family, and (iii)
OS transfer-spectrum identification with the reconstructed H.

### Direct source/H2/H3 BIDI inhabitant — 18 December 2026

The existing direct source route was then wired into the canonical weld in
`YangMillsDirectSourceOSSelectedWilsonH2Exact.agda`.
`directSourceOSSelectedWilsonBidiWeld` takes the existing
`LiteralGroupDirectSourceSameHGap` and its literal Wilson presentation, and
constructs one `RouteSSameHPhysicalWeld` whose fields are:

* the exact CMP116 selected-localization record already carried by `direct`;
* all three same-carrier expectation limits, obtained pointwise from R278's
  `selectedWilsonExpectationLimits` on the same `Direct.dataSet`; and
* the existing physical-spectrum interpretation on the R281 spectrum.

`directSourceOSSelectedWilsonBidiMiddle` derives the forward edge, shared
middle, and backward edge from that single object.  Thus the P2 expectation
tail is now directly inhabited by an existing owner once the literal Wilson
presentation exists; it is not an independent missing tail theorem.  The
remaining uninhabited inputs are precisely the direct source/H1 localization
application and the physical spectrum interpretation themselves.  No new
expectation-limit or OS adapter was introduced.

### BIDI carrier-universe repair — 18 December 2026

The shared-middle audit found a real universe mismatch: the BIDI carrier had
been declared at `Set₁`, while the existing proof-bearing CMP119/H5 and same-H
packages are `Set₂`-valued.  Consequently the advertised terminal physical
object could not actually be passed as the carrier, even when its fields were
inhabited.  The BIDI records and direct Route-S projection now use a `Set₂`
carrier and live at `Set₃`, preserving the same-witness/reflexive construction
at the level where the existing physical records reside.  This is an
interface repair; all three analytic promotion fields remain explicit.

### Compact-simple H5 terminal projection — 18 December 2026

The existing `LiteralGroupDirectSourcePackage` already owns the selected H1,
Wilson H2, and H3 same-OS fields for one compact-simple group.  The missing
terminal composition has now been added directly in
`YangMillsDirectSourceOSCompactSimpleH5Exact.agda`:
`sameHPackageBidiMiddle` feeds that package's `h1h3` and `h2SelectedWilson`
members into `directSourceOSSelectedWilsonBidiMiddle`.  The Route-S boundary
then exposes `routeSPhysicalInputsFromDirectSourcePackage`, so the actual H5
terminal consumer receives the shared middle rather than a parallel set of
three proposition-shaped inputs.

This closes the package-to-consumer weld by exact projection.  It does not
construct the H5 package itself: `continueLiteralDirectSource` remains the
physical parametric continuation carrying CMP116 applicability, the literal
Wilson presentation, and the same-OS spectrum authority.  Therefore the
promotion flags remain false and the remaining gap is still analytic source
inhabitation, not terminal BIDI plumbing.

The same projection is also exposed as
`sameHPackageBidiMiddleForEveryLiteralGroup`, using the existing H5
classification quantifier.  Thus all-group qualification is no longer a
separate terminal-interface obligation; it reduces directly to the existing
physical continuation field.

The literal capstone now exposes that same object through
`compiledRouteSBidiMiddle` and `compiledRouteSPhysicalInputs` in
`YangMillsDirectSourceOSLiteralClayMaxCutExact.agda`.  Consequently the full
Clay input record and the Route-S terminal consumer cannot silently select
different Wilson/H3 families.  This is the final terminal composition weld;
it leaves only construction of the upstream physical continuation itself.

### Real CMP119/H5 BIDI weld — 18 December 2026

The upstream audit found a stronger existing owner than the rational direct
wrapper: `YangMillsClayCMP119CompactSimplePhysicalH5Exact.agda` carries the
actual real CMP119 package with its published CMP116 source, same-family
Wilson presentation, and same reconstructed-H H3 record.  The BIDI surface
was widened to retain these `Set₂` proof-bearing records, and
`legacyGroupPhysicalBidiWeld` / `legacyH5GroupPhysicalBidiMiddle` now project
that exact package into the shared middle.  The joins are reflexive and use
the package's own carrier, so this is a genuine same-object construction, not
another rational-to-real adapter.

The tail field is the actual R278
`CMP119RealSelectedExpectationLimits` family on the package's real selected
tests, not merely the Wilson presentation record.  The presentation remains
the same-carrier source used by that compiler.

`physicalPackageBidiMiddle` additionally performs the existing compact-simple
classification/package lookup and returns the BIDI middle directly for each
literal group.  No second carrier or independently selected quantitative
package is introduced at this terminal boundary.

This closes the shared-middle construction on the existing real H5 owner.
The H5 continuation object itself remains the upstream physical input; no
claim is made that its analytic fields were manufactured by this projection.

### Discrete-to-wave route boundary — 18 December 2026

The repository's discrete-to-wave formalism was audited as a candidate source
for the Route-S shared middle.  `Base369WaveContinuousSymbolicCodingExact`
proves lossless payload retention, and `ShiftWaveRefinementSeam` plus
`ShiftWaveScalingInterface` prove finite projection/transport identities on a
shared carrier.  These are valid finite BIDI components.

They do not, however, supply the original Wilson physical measure, a changing-
mesh gauge-equivariant continuum limit, a continuum generator, or a same-source
OS transfer/spectrum identification.  `DiscreteContinuumKernelTargets` leaves
stability, generator identification, and convergence as theorem-facing inputs,
and its explicit depth boundary keeps generic continuum convergence and
reversible/dissipative operator identification false.  The existing
`YMClaySUNDiscreteWaveExistingProducerCrosswalk20261123` makes the same
promotion boundary explicit.

The executable guard is
`scripts/check_ym_discrete_wave_h5_boundary.py`.  It confirms that the
discrete-to-wave route may preserve the original carrier inside a future
physical weld, but cannot currently inhabit any of the three H5 analytic fields
or set the Clay promotion flag.  No wave adapter was added; the next producer
must still be a same-Wilson analytic construction consumed directly by the
existing Route-S middle.

### All-times original-Wilson/OS BIDI audit — 18 December 2026

`YMClayOriginalWilsonAllTimesOS1R556R281BIDIExact.agda` was audited as the
highest-value existing middle because it uses one indexed carrier for every
Wilson pair and Euclidean time.  Its forward side is genuine: the R278
expectation-limit compiler and the R551 half-rate bound are transported through
the same R556 source, and the OS1 time/distance equality is composed from the
existing R332 and R304 identities.  Its reverse side is also correctly shaped:
R281 is required to index the same pair/time family rather than selecting a
separate spectrum for each observable.

The audit nevertheless finds no inhabitant for the terminal physical inputs.
The R556 carrier is over the rational CMP119/T5 presentation, while the
original finite Wilson source is real; the file explicitly leaves their
same-source measure/carrier identification open.  The R281 spectrum record and
its equality with the reconstructed OS Hamiltonian are likewise premises, not
constructors.  Therefore this module is a valid BIDI compiler but cannot be
promoted into the P0 middle without proving the original-Wilson localization,
the real-to-rational same-carrier transport, and the OS spectral
identification.

The exact regression set passed after this audit:

* `check_ym_discrete_wave_h5_boundary.py`;
* `check_ym_three_analytic_gates.py`;
* `check_ym_route_s_bidi_terminal_middle.py`;
* `check_ym_p408_global_same_object_weld.py`;
* `check_ym_selected_tangent_signed_reserve.py`.

These checks establish finite carrier preservation, BIDI composition, and the
selected physical reserve.  They do not establish the missing uniform
transfer-feature/Gram equality or the signed `M+epsilon` reserve.  The Clay
completion flag therefore remains false; no conditional field was promoted.

### Finite transfer-calibration regression — 18 December 2026

The finite part of the forward weld is now executable in
[`check_ym_p408_finite_transfer_calibration.py`](../../scripts/check_ym_p408_finite_transfer_calibration.py).
For several positive rational noncommuting transfer kernels and lengths it
checks, on the literal `K_t = exp(t O/2) K exp(t O/2)` carrier, the complete
endpoint/interior derivative, the partition first and second derivative
identities, centered seam variance, and the exact
`m^T (L L^T)^+ m = ||h||^2` feature/Gram identity for an adjoint-range
witness.  The regression passes 53 exact SymPy checks.

This pays the finite algebraic sub-weld only.  It does not identify the
abstract `L` with the moving original-Wilson P.408 feature map, transport the
identity uniformly through changing cutoffs, or provide the continuum and
all-group quantifiers.  Those remain the required physical theorem rather
than being inferred from the finite regression.

### Cutoff-uniformity boundary control — 18 December 2026

[`check_ym_cutoff_uniformity_boundary.py`](../../scripts/check_ym_cutoff_uniformity_boundary.py)
now records the precise limitation of the finite route.  On one fixed strictly
positive rational transfer kernel and one fixed source generator, the complete
endpoint/interior insertion identity holds for every tested transfer length,
while the conditional insertion response grows with that length (24 exact
checks pass).  This is not a Yang--Mills counterexample.  It proves that the
finite P.408 algebra and positivity alone do not entail a cutoff-uniform
physical response bound.

The remaining uniform estimate must therefore come from an actual
source-specific localization/renormalization theorem on the changing Wilson
carrier.  No finite regression or BIDI compiler can be promoted as that
theorem.

### Same-carrier continuum transport calibration — 18 December 2026

[`check_ym_continuum_transport_h5.py`](../../scripts/check_ym_continuum_transport_h5.py)
adds the exact transport algebra that the forward and backward edges require:
one positive projective cylinder family, exact pushforward under refinement,
preservation of normalized cylinder observables, and the nonzero-denominator
quotient stability inequality.  It passes 16 exact rational checks.  The
generated [shared-middle diagram](../../scripts/ym_continuum_transport_h5.svg)
shows the source/normalization edge and the transported-observable edge meeting
on the same carrier.

This is a genuine finite transport weld, but it is not the continuum producer:
the projective family is a calibration object and is not identified with the
original Wilson Haar measure uniformly in cutoff.  In particular, the current
repository still has no inhabitant for the three fields required by
`CMP119CompactSimplePhysicalH5`: uniform CMP116/Wilson localization, a
same-family thermodynamic/continuum tail theorem on that Wilson family, and
OS transfer-semigroup/spectrum identification.  The all-group compiler already
exists and is exact once a single parametric physical continuation supplies
those fields; the missing step is the analytic producer, not another BIDI
adapter or a classification quantifier.

### Direct source-constructor audit — 19 December 2026

The direct route was checked against the source-facing owners rather than the
generic H5 wrapper:

* `BalabanT5DirectSelectedMarkedDecayRound320Exact.agda` has the correct
  one-field selected-carrier target, but
  `round320DirectSelectedMarkedDecayLevel` is `conditional`; its
  `mixedDerivativeMagnitudeBelowSelectedShell` field is the physical theorem,
  not a derived finite identity.
* `BalabanCMP116CanonicalCommonDomainSourceRound338Exact.agda` and
  `BalabanCMP116Equation126129ToRound406Round422Exact.agda` transport an
  already inhabited CMP116 source theorem into the canonical domain and R406
  carrier. Their source theorem/physical coordinate attachment remains an
  input, so this chain cannot manufacture the Wilson localization estimate.
* `BalabanCMP116SelectedJCommonDomainRound327Exact.agda` closes common-radius
  and selected-domain membership once the physical J-coordinate equality and
  localization application are supplied. Those are precisely the same-source
  fields still absent from the original Wilson carrier.
* `YMClayF3SprintConstructionFrontierExact.agda` independently keeps the
  actual sampling/interpolation, gauge-quotient, residual, energy-recovery,
  vacuum-stability, and literal Wilson measure-convergence inputs conditional.

Therefore the direct source path and the discrete-to-wave path meet at the
same proof-theoretic boundary: no existing constructor inhabits the original
Wilson uniform estimate or the continuum OS producer. This is a constructor
audit result, not a promotion of the Clay flag and not permission to replace
those inputs with a vacuous record.

### Finite original-Wilson carrier weld confirmed — 19 December 2026

The finite source side is stronger than the continuum audit wording alone
suggests. `YMClayOriginalR445NativeF19WeightedPhysicalSourceBIDIExact.agda`
and `YMClayOriginalWilsonCanonicalBlockedMarkF19Exact.agda` retain the full
original Wilson weight on the canonical 1,024-link carrier, including the 896
spectator links, and prove the marked numerator and partition identities for
every blocked observable through the same Haar/Fubini disintegration. This is
the finite forward edge and its normalized source semantics; it is not a bare
coarse Wilson replacement.

The exact remaining transport is therefore narrower and explicit. The finite
F19 identity must be extended along the actual changing-cutoff family by an
adjacent normalized expectation increment with a uniform vanishing tail. The
repository already has the exact telescope consumer in
`YMClayE1OriginalNormalizedRefinementCauchyExact.agda` and the rational
same-family summable-increment compiler in
`BalabanTopDownSummableRGIncrementExact.agda`, but no theorem identifies a
uniform real increment for the original Wilson family with that compiler's
source-native increment. This is the same-source continuum weld, not a missing
finite normalization lemma.

The native dyadic identity is also executable in
[`check_ym_original_dyadic_cross_factor.py`](../../scripts/check_ym_original_dyadic_cross_factor.py):
81 exact rational perturbation checks pass. It verifies the same-source split
into observable transport and normalized-measure residual, and the exact
cross-numerator factorization by the two original Wilson partition functions.
The test deliberately uses a nonzero residual, so it validates the transport
formula without smuggling in projective consistency. The missing physical
payment is specifically a cutoff/volume-uniform vanishing bound for that
normalized-measure cross residual.

### Native centered-marginal reduction of the continuum weld — 19 December 2026

The stronger existing forward owner is
`YMClayNativeEffectiveRefinementCenteredSourceExact.agda`, applied to the
native E1 sequence by
`YMClayE1NativeCenteredRefinementApplicationExact.agda`.  Its
`iteratedCrossIsNativeCenteredCross` theorem identifies the dyadic original
Wilson cross numerator with the literal centered density

    I (crossDensity_m * (f_m - c_m)),

and `iteratedLocalCrossBound` then disintegrates this expression over the
selected local support while retaining the complete interacting exterior.
Thus the required same-source estimate is not a global total-variation
estimate and does not require an independent coarse Wilson law.  The exact
consumer `iteratedCauchyFromLocalMarginalTail` already converts a uniform
vanishing bound for this local centered marginal into the original-Wilson
continuum Cauchy witness.

This closes the algebraic and geometric forward reduction more sharply.  The
remaining physical statement is the cutoff/volume-uniform summable decay of
the local centered marginal itself, with the moving support and normalization
retained.  The module proves cancellation of the exterior mass mode and the
absolute local bound, but does not prove that decay.  No global-TV surrogate
or independent coarse measure may be substituted for this source-native
quantity.

The finite guard
[`check_ym_native_centered_marginal.py`](../../scripts/check_ym_native_centered_marginal.py)
replays this exact reduction on a fine carrier with an interacting spectator:
six rational checks pass, including zero cross mass, constant-shift
cancellation, the fine/bare partition cross factor, and a deliberately
nonzero signed residual.  It is a finite algebra regression only; it supplies
no cutoff-uniform tail or continuum estimate.

### Cluster-tail to native-marginal square — 19 December 2026

The T5/WEXT audit identifies the remaining forward square precisely.  The
existing `BalabanLiteralTwoWilsonCMP116ConnectingTailExact.agda` compiler
turns a same-carrier two-mark CMP116 shell payment into an absolute connecting
cluster tail and hence a Wilson covariance bound.  The existing
`BalabanClayT5ConfiguredGeometricTailExact.agda` and
`BalabanClayT5ConfiguredPhysicalTailMomentInstanceExact.agda` then reduce the
configured boundary/continuum arithmetic to the explicit
`1/4 * 2^{-depth}` majorant.

What is still absent is the source-preserving square from that cluster tail to
the native normalized refinement marginal used by
`iteratedCauchyFromLocalMarginalTail`: an equality or one-sided estimate that
expresses the changing-cutoff density

    Z_b effective_m - Z_f bare_m

against the same two-mark boundary-crossing cluster family, retaining the
moving local mark and the full interacting spectator fibre.  A covariance
bound for fixed observables does not provide this identity.  The terminal
forward proof therefore requires this exact cluster-tail/native-marginal weld,
followed by the existing dyadic Cauchy compiler; no total-variation estimate
or independent coarse law is admissible.

### Fixed R445 three-moment transport boundary — 19 December 2026

`YMClayE1OriginalR445ThreeMomentCutoffTransportExact.agda` already pays the
finite 3-to-1 instance for all three marks F, G, and FG. Each actual original
fine-minus-bare moment is transported to the corresponding R445
effective-minus-bare moment, and the quantitative three-moment compiler then
bounds the connected-covariance discrepancy. This is a genuine same-source
finite weld, stronger than a covariance-label assertion.

It is not the required changing-cutoff theorem. The native continuum
consumer needs the analogous identity for every indexed
`m -> nextCutoff(m)` on the original variable Wilson family, with the full
effective density, partition factors, moving mark, and spectator fibre. The
fixed 3-to-1 owner cannot be reindexed by notation: its source carrier and
R445 parameterization are fixed. The all-cutoff cluster-tail/native-marginal
identity remains the exact next implementation target.

The subsequent source audit tightens this wording: the all-cutoff algebraic
identity itself is already present.  `YMClayE1OriginalDyadicRefinementSourceExact.agda`
proves `actualDyadicCrossNumeratorFactor` for every native dyadic refinement,
and `YMClayE1NativeCenteredRefinementApplicationExact.agda` proves
`iteratedCrossIsNativeCenteredCross`, identifying compatible iterated Wilson
tests with `Center.nativeCross` on the same carrier.  Therefore no duplicate
identity or R445 reindexing adapter should be added.  The unpaid theorem is
the quantitative, cutoff/volume-uniform cluster-tail bound on that exact
centered expression, followed by the already-existing Cauchy compiler.

### Direct continuum-transport and all-group re-audit — 20 December 2026

The source-first route was rechecked from its terminal consumers rather than
from the generic continuum records. `YangMillsSourceFirstWilsonCovarianceExact.agda`
constructs `R551.WilsonContinuumClusteringInputs` directly from one indexed
`R556.IndexedSourceFirstWilsonCovarianceData`: R278 supplies convergence of
the same three Wilson moments, R556 supplies the literal finite covariance and
the Euclidean-time/support equality, and R551 closes the half-rate inequality.
`YangMillsSourceFirstWilsonMassGapRound557Exact.agda` then consumes that same
continuum object together with one same-H transfer/spectral authority. Thus
continuum transport is not a separate missing adapter or a second measure
identification.

The all-group side was likewise rechecked through
`YangMillsActualGroupCompleteSourceRound543Exact.agda` and
`YangMillsDirectSourceOSCompactSimpleH5Exact.agda`. R543 preserves one
compact-simple structural source, its aligned quantitative package, and its
five-block source for every group. The H5 compiler classifies that package and
projects it into the existing same-H BIDI middle. It does not, however, turn
the quantitative package into the physical `continueLiteralDirectSource`
field. That field still has to supply the literal Wilson WEXT/localization
source and the same-family transfer/matrix-element/overlap/spectrum authority.

This re-audit closes the proposed discrete-to-wave-to-H5 route at the exact
consumer boundary: the transport and all-group quantifier are paid compilers;
the remaining source theorem is the same-object Wilson WEXT/H5 producer. No
new adapter or conditional wrapper is justified. The promotion flag remains
false until that producer is inhabited.

