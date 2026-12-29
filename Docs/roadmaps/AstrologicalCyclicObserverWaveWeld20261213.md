# Astrological Cyclic Observer / Wave Weld Roadmap — 2026-12-13

## Controlling objective

Represent astrological traditions as source-labelled semantic fibres over
explicit astronomical/cyclic observers, reusing DASHI's existing observer,
phase, Fourier and discrete-to-wave owners.

No astrological causal, predictive, physical-energy, or biological claim is
promoted by this roadmap.

## Reused owners

- `DASHI/Physics/WaveAlgorithmLift.agda`
- `DASHI/Foundations/Base369CirclePhase.agda`
- `DASHI/Geometry/GielisBase369NyquistPhase36Exact.agda`
- `DASHI/Geometry/GielisNineModeFourierExact.agda`
- `DASHI/Dynamics/LogisticPolyphaseSelectionBoundary.agda`
- `DASHI/Reasoning/FibreRoutingJoinedObserverAdequacyExact.agda`
- `Docs/SourceAttributionPolicy.md`

## A. Semantic-carrier layer

- [x] Exact local Degree30 carrier.
- [x] Exact Sign12 carrier.
- [x] Exact 12 x 30 absolute-degree index.
- [x] Stojanović-style 1..12 repeating degree observer with 0 kept separate.
- [x] Traditional critical-degree predicate indexed by modality.
- [x] Sabian layer limited to 360-position indexing; no copied symbol wording.
- [x] Source-labelled semantic-claim carrier.
- [ ] Add a separate modern-gloss registry for reel/social-media wording with
      source URL/date and no canonical promotion.

## B. Shared cyclic geometry

- [x] Reuse existing phase360 owner; do not introduce a new 360 cyclic type.
- [x] Exact 12*30, 36*10, 5*72, 6*60, 3*120, 2*180 refinement receipts.
- [x] Preserve explicit non-identification boundary between Degree30, Phase36,
      C3/C6/C9, C5 and other finite carriers.
- [ ] Add an explicit sampled-observer map from the existing Phase36 owner into
      the existing 360 chart rather than merely cardinal/refinement identities.
- [ ] Add a separate fivefold sample observer; do not call the physical
      Venus/Earth trajectory an exact C5 orbit.

## C. Astronomical calibration

- [x] Pin NASA/JPL Solar System Dynamics sidereal orbital-period literals for
      Mercury through Neptune in the exact Python regression.
- [x] Compute Venus/Earth mean synodic period exactly from source decimals.
- [x] Verify 5 synodic periods are close to but unequal to 8 Earth periods.
- [x] Verify 13 Venus periods are close to but unequal to 8 Earth periods.
- [ ] Pin a JPL Horizons state-vector/longitude fixture with explicit body IDs,
      centre, frame, time scale and epoch.
- [ ] Instantiate geocentric and heliocentric observation maps from that fixture.
- [ ] Add observer-location inputs and instantiate Local Space azimuth only
      after the astronomical horizontal-coordinate transform is explicit.
- [ ] Bind epoch-specific synodic longitude to the relative-phase observer law.

## D. Wave/Fourier weld

- [ ] Choose a declared signed/support encoder for a specific semantic consumer.
- [ ] Route only that encoding through the existing WaveAlgorithmLift.
- [ ] Reuse existing Fourier owners for explicit sampled harmonics.
- [ ] Prove any cancellation/interference statement with an actual cancellation
      witness; astrological opposition is not automatically wave cancellation.
- [ ] Test which semantic/physical fibres are adequate for each declared query.

## E. Verification

- [x] Exact finite Python regression authored.
- [x] Attribution and non-claim boundaries documented.
- [ ] Execute committed Python regression from a checkout.
- [ ] Run pinned local Agda kernel for AstrologicalCyclicObserverExact.
- [ ] No CI required; local verification remains authoritative.
- [ ] Record exact-head source hashes and kernel receipts after execution.

## Current shortest path

1. Obtain a reproducible Horizons ephemeris fixture.
2. Add explicit 360-grid sampling maps for Phase36 and fivefold phase.
3. Instantiate the abstract RelativePhaseObserver on the pinned fixture.
4. Only then add semantic lookup and optional signed wave encoding.

The principal open boundary is therefore **real epoch-specific ephemeris
instantiation**, not cyclic algebra.
