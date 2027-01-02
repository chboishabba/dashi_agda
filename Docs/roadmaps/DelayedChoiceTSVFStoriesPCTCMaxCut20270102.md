# Delayed-choice / TSVF stories / P-CTC max-cut

## Scope

This tranche closes the finite, source-attributed formalisation cut for the
three constructions discussed in the external comparison:

1. delayed-choice entanglement swapping;
2. TSVF stories and finite strict non-separability;
3. postselected-teleportation CTCs.

The common theorem surface is intentionally only **boundary-conditioned
selection**.  The three physical frameworks are not declared identical.

## Source ownership

| Source | Stable identifier | What DASHI reuses | What remains source-owned |
|---|---|---|---|
| Ma et al., *Experimental delayed-choice entanglement swapping* | DOI `10.1038/nphys2294` | four-photon/two-pair operational shape | the 2012 laboratory experiment and its physical calibration |
| Aharonov, Bergmann & Lebowitz, *Time Symmetry in the Quantum Process of Measurement* | DOI `10.1103/PhysRev.134.B1410` | pre/post-selection and time-symmetric measurement precedent | the external quantum formalism and historical result |
| Michalski & Dragan, *Stories in the two-state vector formalism* | DOI `10.1088/2399-6528/ae0b2c` | story/strictly-non-separable terminology | the source definitions and general Hilbert-space analysis |
| Lloyd et al., *Closed Timelike Curves via Postselection* | DOI `10.1103/PhysRevLett.106.040403` | postselected teleportation and consistency-filter shape | the P-CTC proposal and experimental interpretation |

The finite Agda witnesses are DASHI extensions.  They do not transfer priority
or authorship from the cited sources.

## Implemented phases

### P0 — attribution and separation

Deliverable: `DASHI/Quantum/BoundaryConditionSourceRegistryExact.agda`.

- all four external sources have recoverable DOI metadata;
- bounded source roles are explicit;
- physical identity between the three frameworks is explicitly false.

### P1 — delayed-choice operational carrier

Deliverable: `DASHI/Quantum/DelayedChoiceEntanglementSwappingExact.agda`.

- four named photons and two prepared pairs;
- endpoint registration before Victor's later choice;
- Bell and product measurement branches;
- exact finite joint-count tables;
- conditional Bell-branch correlation witness;
- same endpoint marginal for Bell and product choices.

The carrier is an exact finite operational table, not a full complex Fock-space
or laboratory-optics reconstruction.

### P2 — TSVF stories

Deliverable: `DASHI/Quantum/TSVFStoriesExact.agda`.

- a story is a two-state-vector label, ideal intermediate measurement, outcome,
  and compatibility/nonzero-amplitude witness;
- a finite separable-mixture carrier is enumerated;
- one strict candidate differs from every member of that finite carrier;
- arbitrary unbounded Hilbert-space mixture completeness remains explicitly
  unpaid.

This prevents the existing structural `TSFVNonseparableTransitionKernelExact`
from being mislabelled as the source's strictly non-separable concept.

### P3 — P-CTC circuit

Deliverable: `DASHI/Quantum/PostSelectedCTCExact.agda`.

- Bell resource and postselected teleportation circuit;
- accepted consistent branches;
- zero-weight grandfather-paradox branch;
- finite renormalised branch map;
- explicit separation from delayed-choice and TSVF.

No literal spacetime CTC, time machine, or physical chronology violation is
constructed.

### P4 — limited common bridge

Deliverables:

- `DASHI/Quantum/BoundaryConditionedFrameworkBridgeExact.agda`;
- `DASHI/Quantum/BoundaryConditionedFrameworkTests.agda`.

The bridge proves only that all three finite surfaces instantiate the shared
structural pattern `boundaryConditionedSelection`.  It records that physical
equivalence is false, rather than silently promoting structural reuse into a
same-mechanism theorem.

## Verification boundary

The new modules are `--safe` and contain no postulates, holes, unsafe
termination pragmas, or fabricated source metadata.  The repository's
sanctioned Agda wrapper was unavailable in the current executor because Agda
and Nix are not installed; therefore exact-head kernel acceptance is still a
separate verification step.  Source construction is not reported as kernel
acceptance.

## Remaining physical leaves

These are deliberately not papered over by this finite tranche:

- full complex Hilbert/Fock-space reconstruction of the Ma et al. apparatus;
- laboratory source, detector, timing, and Bell-witness calibration;
- general Michalski–Dragan twin-space separability and distinguishability over
  arbitrary mixtures;
- density-matrix P-CTC semantics and its full nonlinear renormalisation law;
- any theorem identifying the delayed-choice experiment, TSVF stories, and
  P-CTCs as one physical mechanism;
- exact-head Agda verification through
  `scripts/run_agda29_parallel_check.sh`.
