# NS369 Vortex-Fossil Producer — Max-Cut Completion Status

Date: 24 December 2026  
Branch: agent/vortex-fossil-369-producer-bridge-20261224

## Implemented this round

New source owner:

DASHI/Physics/Closure/NS369VortexFossilProducerCompletionExact.agda

The module is attached to DASHI/Physics/Closure/Everything.agda.

### P1 — Explicit admissibility

Implemented:

- AdmissibleProducerInput;
- canonical reuse of the existing selected-leg/inner-waist InterfaceMatch;
- provenance receipt;
- residual-input equality;
- admissibility transport under each existing generator action.

The producer no longer has to treat a synthesis cell as an untyped free field:
the finite input is seam-backed.

### P2 — Generated action interface

Implemented:

- SymmetryWord;
- identity and generator extension;
- word append;
- point, residual and producer actions on words;
- point, residual and producer composition lemmas.

The existing vertical reflection, horizontal reflection and antipodal
involution generators remain the primitive owners. No second reflection or
antipodal formalism was created.

### P3 — Computed synthesis cell

Implemented a finite, explicit, two-input synthesis rule:

- agreement retains the common trit;
- opposite poles synthesize the neutral midpoint;
- neutral/pole pairs retain the non-neutral pole.

The rule is applied coordinatewise to the two 27-state input cells. It is not a
copy of either input.

Implemented:

- midpoint synthesis;
- input recovery;
- synthesis-cell equality;
- equivariance under vertical reflection;
- equivariance under horizontal reflection;
- equivariance under antipodal involution;
- computed producer equivariance.

This is a finite 369 synthesis law. It is not asserted to be Schneider's
physical mantle law.

### P5 — Existing typed seam

Implemented by making admissibility carry the existing
TypedHyperfabricPantsGluing owner’s selected-leg/inner-waist InterfaceMatch.
The source provenance is retained.

No new hyperfabric seam formalism was added.

### P4 — Consumer-specific 369 factorisation

Implemented a concrete producer observation consumer:

[
Pmapsto
(	ext{three-cell 369 carrier},	ext{orientation residual}).
]

The observation factors through the producer observation surface using the
existing FactorsThrough generic. The orientation residual is retained and is
not silently collapsed.

The action-compatible observation equation is also source-written.

### P6 — Conditional locking/persistence

Implemented a finite locking transition:

[
P_{mathrm{fluid}}mapsto P_{mathrm{locked}}.
]

The transition preserves the producer exactly, marks the state locked, and is
idempotent under repeated locking.

This discharges finite carrier persistence only. The physical phase-change,
density, thermal and mobility premises are represented as explicit hypotheses,
not claimed as proven geophysics.

## P7 — finite NS/Boussinesq attachment

The finite same-object weld is now implemented in
NS369VortexFossilProducerCompletionExact.agda.

FiniteRotatingBoussinesqState contains:

- the producer as velocity source;
- the producer synthesis cell as vorticity carrier;
- the input-plus cell as temperature carrier;
- the input-minus cell as composition carrier;
- the producer orientation residual as phase field.

The exact weld lemmas now paid are:

- finiteVelocitySameObject;
- finiteVorticityCarrierWeld;
- finiteTemperatureCarrierWeld;
- finiteCompositionCarrierWeld;
- finitePhaseResidualWeld;
- finiteBoussinesqStateReconstructsProducer;
- finiteBoussinesqActionCompatible.

Thus the finite same-object source witness is no longer absent.

The remaining boundary is narrower: the repository still lacks a literal
continuum rotating-Boussinesq mantle operator and a theorem identifying this
finite source with that continuum operator. That upgrade is represented by
NSBoussinesqContinuumAttachmentContract and is not silently promoted.

Clay NS remains unpromoted.

## Final max-cut status

| Obligation | Status |
|---|---|
| P1 explicit admissibility | Implemented on finite carrier |
| P2 generated action interface | Implemented |
| P3 computed synthesis cell | Implemented as finite midpoint law |
| P5 existing typed seam | Attached |
| P4 consumer-specific 369 factorisation | Implemented |
| P6 conditional locking/persistence | Implemented conditionally |
| P7 finite NS/Boussinesq attachment | Implemented; continuum operator weld remains open |
| Unrestricted Clay NS | Not pursued |
| Empirical promotion of vortex hypothesis | Not pursued |

The remaining work is now a single source-specific physical weld, not another
generic quotient, reflection, seam, or carrier construction.
