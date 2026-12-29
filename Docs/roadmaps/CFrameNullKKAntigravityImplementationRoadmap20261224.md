# C-frame / Null-KK / Antigravity implementation roadmap

Date: 2026-12-24

This roadmap is the implementation cut for the stationary-light, near-zero-frequency and antigravity synthesis. It is attached to the existing C-frame/null-KK branch and PR #1601.

## Decision

The highest-alpha route is:

\[
\text{null cone / c-depth}
\rightarrow
\text{null-KK fibre momentum}
\rightarrow
\text{reduced 4D mode}
\rightarrow
\text{radion stress}
\rightarrow
\text{same-source metric response}
\rightarrow
\text{common receiver}.
\]

The implementation target is not a photon timelike rest frame and not a generic “soft photon becomes massive” theorem. It is a same-source null carrier whose ordinary 3+1 projection can become stationary/low-frequency while retained fibre momentum and phase remain active.

For a Jordan-frame KK mode:

\[
Q =
g_4^{-1}(p-\kappa p_y A,p-\kappa p_y A)
+
\frac{p_y^2}{b^2}.
\]

The three channels must remain separate:

1. p_y^2/b^2: positive reduced KK mass;
2. p-kappa p_y A: odd, connection-sensitive direction/charge;
3. partial_b(p_y^2/2b^2)=-p_y^2/b^3: radion source.

Only the full same-action stress and receiver sign can decide whether the radion channel is attractive, repulsive, inertial or merely a fifth-force response.

## Attribution and scope

External and historical KK, GR, OS/Wick, antigravity and bulk-shortcut mathematics remain attributed to their original authors and source papers. Existing DASHI owners are reused, not re-claimed:

- DASHI/Physics/Foundations/TSFVKKSelectedHorizontalMetricSchurExact.agda owns the finite KK horizontal/Schur identity.
- DASHI/Physics/YangMills/YMClayLorentz31DirectionalKKHodgeExact.agda owns the selected source-level KK/YM continuation contract.
- KSW668/Caldwell–Langlois owners own the AdS5 bulk, moving-brane, Israel and bulk-shortcut geometry; this remains attributed to the original source paper and repository owner.
- DASHI/Reasoning/ZetaRetainedPacketExact.agda owns the retained C3/zeta packet and coarse/fine commuting square.
- AntigravityStrongestConditionalTheoremExact.agda owns the conditional material-effective negative-G theorem.
- CMP119AntigravityTraceVsActiveStressFirewallExact.agda owns the trace-versus-active-stress obstruction.
- This branch owns only the cross-domain typed weld, exact finite consumer witnesses, roadmap and implementation adapters.

No current item promotes a measured preferred frame, a physical null-Killing field, a graviton detector, universal negative G, a photon mass, or a Clay result.

## Already paid

| Surface | Existing result | Status |
|---|---|---|
| Null cone / 3+1 | Cone-to-signature spine and selected induced 3+1 metric | Reuse; physical hypotheses remain explicit |
| KK reduction | Exact horizontal lift recovers the same supplied g4; gauge shift preserves G5 | Implemented |
| KK mode | p_y^2/b^2 mass term and p_y A_mu horizontal shift | Symbolically checked |
| Fibre parity | +p_y and -p_y have equal reduced mass | Implemented |
| Radion channel | Bare derivative -p_y^2/b^3 | Symbolically checked |
| Direction packet | C3/zeta retained packet; round-trip closure does not erase fine direction | Reused |
| AdS5 bulk/brane | Einstein+Lambda source, moving brane, induced cone and same-receiver bulk arrival | Existing exact/source-owned fixtures |
| Bulk shortcut | Same-receiver bulk-null/brane-confined comparison | Existing exact fixtures |
| Finite receiver | Ambient test-scalar response arrives at the same clock before brane photon | Implemented non-descent witness |
| Antigravity firewall | Negative trace is not active stress; same-action stress and receiver required | Reused |
| Wick/OS | Euclidean contraction is not real-time unitary; generator weld is conditional | Reused |

## Phase P0 — exact mode and null-lift fabric

### P0.1 Complete the KK mode shell

Owner: DASHI/Physics/Foundations/CFrameNullKKDirectionalConsumerExact.agda, reusing TSFVKKSelectedHorizontalMetricSchurExact.agda.

Remaining lemmas:

- kkMassContributionNonnegativeProof
  - Prove 0 <= p_y^2/b^2 from b^2 > 0, rather than retaining only the proposition-shaped claim.
- kkModeNullQuadraticToReducedMassShell
  - Derive the 4D mass-shell equation from the 5D null quadratic.
- kkOppositeFibreModesHaveSameMass
  - Exact equality under p_y -> -p_y.
- kkHorizontalMomentumGaugeCovariance
  - Reuse the existing A -> A+dLambda, fibre-coordinate shift and horizontal-lift identity.
- kkRadionModeEnergyDerivative
  - Exact derivative/finite-difference form for V_n(b)=p_y^2/(2b^2).
- kkZeroModeSeparatesFromFibreMode
  - p_y=0 is the massless zero mode; p_y != 0 is a distinct reduced sector.

Deliverable: one exact mode record carrying the null parent, reduced mass, horizontal momentum and radion derivative, without identifying any of them with antigravity.

Acceptance: Agda kernel acceptance plus the existing SymPy metric/connection regression.

### P0.2 Inhabit the null-Killing candidate

Owner: new adapter in the same Foundations surface; reuse Cartan/tetrad/null-cone owners when located.

Remaining lemmas:

- nullGeneratorIsMetricNull
  - G(xi,xi)=0.
- nullGeneratorIsKilling
  - Lie_xi G=0.
- nullKillingQuotientHasBaseClock
  - Construct the quotient/base clock structure.
- nullLiftReducesToKKModeShell
  - Show that the quotient mode shell is the P0.1 reduced shell.
- nullLiftPreservesFullNullCarrier
  - The parent remains null even when the projection is massive.

Deliverable: an inhabited null-KK lift record, not a photon observer frame.

Acceptance: same ambient metric/source object supplies G, xi, quotient and reduction; no independent labels.

## Phase P0.3 — AdS bulk/brane embedding weld

AdS is a critical concrete ambient realization, but it must not be silently identified with the compact KK circle. Its role is to provide an actual warped Lorentzian bulk and moving brane in which a bulk-null path can project to a slower brane-confined path.

Existing owners:

- scripts/ksw668_caldwell_langlois_original_eq19.py
- scripts/ksw668_brane_bulk_shortcut_same_metric.py
- DASHI/Physics/Gravity/KSW668BulkScalarReceiverRationalSliceExact.agda
- Docs/physics/KSW668CrossProgrammeMaxCut.md
- Docs/physics/KSW668BraneBulkLevinStringTSFVMaxCut20261115.md

Already paid:

- AdS5 Einstein-plus-cosmological-constant source equations and local Israel junction checks;
- induced 3+1 brane metric/cone from the selected embedding;
- bulk null chord versus brane-confined null path;
- same receiver proper-time ordering;
- exact finite test-scalar front/response witness.

AdS does not yet pay:

- a compact null-Killing fibre or identification of the AdS radial direction with p_y;
- a stabilized radion with the same matter/controller action;
- a physical tensor Green function and graviton detector response;
- calibrated physical units, source emission and full boundary conditions;
- antigravity or negative-G sign.

Remaining lemmas:

- ads5SourceAndIsraelSameMetric
  - Bind the selected AdS5 metric, moving brane and Israel source as one source object.
- adsInduced31Cone
  - Derive the selected brane cone from the same embedding and clock.
- adsBulkNullFrontBeforeBranePhoton
  - Preserve the exact common-receiver causal ordering.
- adsReceiverProperTimeInvariant
  - Express the comparison using receiver proper time, not remote synchronization.
- adsRadialDirectionIsNotAutomaticallyKKFibre
  - Keep AdS radial geometry distinct from a compact KK p_y sector.
- adsRetardedTensorGreenFunctionNonzero
  - Upgrade the test-scalar front to an actual tensor/source transfer.
- adsToKKModeCoupling
  - Supply, rather than assume, the map from the selected AdS carrier to the KK mode/radion record.

Deliverable: an AdS-backed ambient null carrier and induced brane receiver that can consume the P0.1 mode shell without conflating bulk radial propagation, compact fibre momentum and ordinary brane light.

Acceptance: same metric, source, brane embedding and receiver clock; no path-only promotion. A null geodesic is a geometric prerequisite, not a detector result.

## Phase P1 — same-action radion and antigravity weld

### P1.1 Derive the source stress

Owners: existing KK Earth/radion material and antigravity stress owners.

Remaining lemmas:

- kkModeStressFromSameAction
  - Derive the mode contribution by varying one selected action.
- radionStressIsNotMassTerm
  - Distinguish p_y^2/b^2 from partial_b V_n.
- sameActionStressConservation
  - Include mode, radion, gauge, matter, controller and support terms.
- radionTraceToActiveStress
  - Supply the timelike rho term required by the CMP119 firewall.
- materialEffectiveCouplingScope
  - Keep material-effective sign reversal distinct from universal negative G.

Deliverable: a conserved T_AB and reduced T_munu from one action, with explicit frame and normalization.

Acceptance: no negative-trace-only proof; no component-by-component stress substitution; no source mixing between KK and antigravity branches.

### P1.2 Compute the physical sign

Remaining lemmas:

- radionGradientToReceiverAcceleration
- materialEffectiveRepulsiveResponse
- ordinaryEMAndMechanicalChannelsClosed
- sameSourceRemoteReceiverSign
- positiveGNegativeGFingerprintSeparated

Deliverable: a signed common-receiver observable. A radion fifth force that remains attractive is a valid result; it does not get promoted to antigravity.

Acceptance: calibrated source, metric, clock, free-fall, EM pickup and support reaction all use the same apparatus.

## Phase P2 — directional/light-compass consumer

### P2.1 Couple the retained packet locally

Existing finite theorem: bulkScalarReceiverNonDescent.

Remaining lemmas:

- sameSourceDirectionalDetectorCoupling
- lightCompassRecordDependsOnFibrePhase
- directionalRecordDoesNotFactorThroughEinsteinTrace
- roundtripEqualityRetainsRadionResidual
- rotationHolonomyMatchesClockResidual

Deliverable: a local detector record whose output differs for +p_y and -p_y, or for two null-lift paths, while the coarse round-trip trace agrees.

Acceptance: the record is gauge-invariant, locally coupled and same-source. A synchronization convention alone is rejected.

## Phase P3 — bulk receiver and physical propagation

The existing test-scalar witness is finite and exact but is not a graviton result.

Remaining lemmas:

- bulkNullFrontToPhysicalReceiver
- branePhotonAndBulkModeShareReceiverClock
- retardedTensorGreenFunctionNonzero
- bulkModeFrontArrivesBeforeBranePhoton
- receiverSignalSurvivesSourceSupportAndBoundaryConditions

Deliverable: a tensor/scalar source-to-receiver transfer on the actual selected bulk/brane solution, with the same receiver proper time.

Acceptance: source emission, wave support, Israel/boundary conditions, retarded Green function, detector coupling and physical units are all paid. A null geodesic alone is insufficient.

## Phase P4 — Wick/OS and YM continuation

Reuse:

- TSVFOSRealEuclideanTimeSeparationExact.agda
- TSVFOSRealTimeDifferenceQuotientGeneratorWeldExact.agda
- YMClayLorentz31DirectionalKKHodgeExact.agda
- TSFVKKSameMetricTransportExact.agda

Remaining lemmas:

- sameSourceKKOSMetric
- nullPacketWickContinuation
- sameHilbertDensePhysicalDomain
- realTimeAndEuclideanTransferShareH
- KKReceiverObservableDescendsFromOS
- massiveModeDoesNotEqualYMGAP

Deliverable: a same-source OS/Wick continuation that transports the retained mode/receiver observable without identifying Euclidean contraction with real-time unitary evolution.

Acceptance: actual Hilbert completion, self-adjoint H, dense domain, analytic continuation, physical clock units and full observable algebra.

## Phase P5 — promotion gates

Only after P0-P4:

- preferred vacuum clock or null-Killing field has an inhabited source;
- fibre mode and radion stress come from one action;
- directional/antigravity receiver is calibrated;
- ordinary EM, mechanical, thermal and support channels are closed;
- external replication exists;
- universal negative G remains separate from a material-effective response.

## Priority order

1. Complete P0.1 mode shell and attach the existing KK Schur identities.
2. Bind that shell to the existing AdS5/moving-brane source without identifying AdS radial motion with compact p_y.
3. Use the AdS same-receiver proper-time construction as the ambient propagation consumer.
4. Locate or construct the actual null-Killing quotient owner.
5. Derive same-action radion stress and active-stress control.
6. Upgrade the finite scalar receiver witness to a physical tensor/source transfer.
7. Add the directional Light Compass consumer.
8. Weld Wick/OS only after the same physical source and receiver exist.
9. Treat universal antigravity promotion as the final, not initial, gate.

The highest-alpha implementation is therefore the null-KK mode/radion/receiver weld, not another generic discussion of soft photons, metamaterials or photon rest frames.
