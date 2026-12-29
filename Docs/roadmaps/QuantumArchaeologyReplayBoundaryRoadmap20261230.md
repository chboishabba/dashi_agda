# Quantum-Archaeology Replay Boundary

## Purpose

This phase closes the reusable formal boundary behind the proposed pipeline:

```
source event
  -> physical observation
  -> retained coordinate
  -> decoder
  -> replay
```

The repository must distinguish an exact replay theorem for a genuinely retained
coordinate from the unsupported claim that an ordinary wall preserves a historical
quantum recording.

This is a DASHI formal boundary and integration phase. It is not a claim that
room-temperature drywall, glass, furniture, or other ordinary materials are
quantum memories.

## Existing prior art reused

| Existing owner | Reused role |
|---|---|
| `DASHI/Biology/SpectralMemoryCausalConeExact.agda` | finite causal-cone induction and retained-coordinate consumer invariance |
| `DASHI/Physics/QuantumSensors/NVConstitutiveCovarianceReadoutExact.agda` | classical covariance/readout lane for engineered sensor models |
| `DASHI/Physics/Materials/FangDainingInverseDesignSourceReplayExact.agda` | source-attributed engineered elastic/phononic mode and replay-coordinate boundary |
| `DASHI/Quantum/QuantumBirthmarkCorrectedRTSameObjectExact.agda` | finite density/partial-trace same-object discipline and state/contract mismatch no-go |
| `DASHI/Promotion/FiniteQuantumPhysicalScopeDecision.agda` | finite quantum computation accepted; general Hilbert/QFT promotion rejected |
| `Docs/physics/MMPLeanFockParityQuantumSourceCrossPollination20261024.md` | environment-loss and false parity-herald counterexample |
| `Docs/formal/FerrocellSacredGeometryQuantumAudit.md` | operational quantum evidence, calibration, and non-promotion boundary |

No dedicated repository owner was found for MWPM, surface-code decoding, Loschmidt
echo recovery of macroscopic matter, classical-shadow tomography of solids, or
historical NV/phonon replay. Those names therefore remain external terminology,
not silently promoted DASHI mechanisms.

## Phase P0 — exact formal boundary

### Deliverables

1. **Replay kernel**

   Add `DASHI/Physics/QuantumArchaeologyReplayBoundaryExact.agda` with:

   - `ReplayKernel`;
   - retained-state decoder;
   - exact right-inverse replay certificate;
   - sufficient-observation factorisation law.

2. **Information-leakage obstruction**

   Close a finite Boolean counterexample:

   - two distinct source histories;
   - identical local observation;
   - no decoder can recover both;
   - contradiction is kernel-level, not a probabilistic intuition.

3. **Causal integration adapter**

   Attach the module to the existing
   `SpectralMemoryCausalConeExact` owner through
   `CausalReplayAdapter`. The adapter does not assert that an arbitrary physical
   material satisfies the cone hypotheses.

4. **Promotion decision**

   Record exact scope decisions:

   - live classical vibration sensing: admissible lane;
   - actively monitored engineered memory: conditional lane;
   - closed-system controlled echo: conditional lane;
   - ordinary post-hoc room-temperature historical replay: rejected;
   - unqualified physical quantum promotion: rejected.

5. **No silent inverse**

   The only replay constructor is the supplied
   `decode (retain source) = source` law. Tomography, phonon language, entropy
   language, or a decoder name cannot synthesize that law.

### Exact lemmas now present

- `canonicalExactReplayCertificate`;
- `canonicalSufficientObservation`;
- `binaryDecoderImpossible`;
- `canonicalNonInjectiveObservationWitness`;
- `canonicalOrdinaryPostHocReplayFalse`;
- `canonicalPhysicalQuantumPromotionFalse`;
- `exactReplayRequiresNoAdditionalPhysics`.

## Phase P1 — physical-instantiation gates

These are not missing abstract algebra. They are the exact inputs a physical
consumer must supply before the P0 replay theorem can be instantiated:

1. a same-object source identity;
2. a declared source and environment state;
3. a measurement map;
4. a retained coordinate or complete environment record;
5. a right-inverse or sufficient-statistic theorem;
6. calibration and noise bounds;
7. an independent held-out replay test.

If any of these are absent, the result remains a formal conditional replay
certificate, not historical signal recovery.

## Phase P2 — engineered-memory lane

For an engineered phononic or NV-style memory, the future consumer must bind:

- pre-event encoding;
- active syndrome/monitoring operation during the event;
- physical error model and threshold;
- environment coupling;
- retained logical state;
- readout calibration;
- decoded replay against a known input.

The existing phonon and NV modules provide classical/material scaffolds, not
these quantum-memory witnesses. They must not be upgraded by terminology alone.

## Phase P3 — open-system and leakage lane

The MMP/Fock prior art supplies the relevant direction:

- local parity or local readout can accept a state after environmental loss;
- a successful local flag is not a no-loss certificate;
- environment information or a same-object global state is required for exact
  recovery.

The next formal extension, if needed, should define a typed
`EnvironmentAwareReplayKernel` whose observation includes both local and
environment records. It must prove recovery only for the combined observation,
and prove non-recovery for the local projection when it is non-injective.

## Phase P4 — verification and attachment

Before promotion:

- run `agda --safe` on the new module and its test consumer;
- add the module to the relevant physics aggregate import graph;
- run the repository preflight;
- preserve source attribution for Fang, NV, MMP/Fock, finite RT, and causal-cone
  donors;
- report any physical instantiation as conditional unless all P1 gates are paid.

## Explicit non-claims

This phase does not prove:

- that ordinary solids store coherent historical audio;
- that thermal noise is invertible from a later scan;
- that MWPM applies to unengineered matter;
- that NV centres replay old room audio;
- that tomography of a macroscopic object is computationally feasible;
- that an entropy-reversing Maxwell demon exists;
- that a source-written fictional pipeline is an operating device.

It does prove the useful architectural distinction: exact replay is trivial once
a sufficient retained coordinate and right-inverse are supplied, while a
non-injective observation has an exact no-recovery obstruction.

## Attribution and status

This module is a new DASHI formal boundary built from existing repository
constructors and explicitly named source owners. It is not an attribution claim
for quantum information theory, surface codes, NV centres, phononic crystals,
or visual microphones. External physical laws and experimental numbers remain
source-owned and require their own receipts before any physical promotion.
