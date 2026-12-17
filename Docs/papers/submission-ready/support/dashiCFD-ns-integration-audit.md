# dashiCFD → Paper 1 integration audit

## Scope

This is a repository audit, not a manuscript. It checks dashiCFD PRs [#3](https://github.com/chboishabba/dashiCFD/pull/3)
and [#4](https://github.com/chboishabba/dashiCFD/pull/4) against the existing
Navier–Stokes formal and manuscript owners.

## PR #3 — sparse vortex atoms

The PR adds a deterministic CPU-float64 vertical slice with periodic smoothing,
anisotropic signed atom extraction, spectral velocity recovery, atom transport,
viscous decay, pruning/merging/genealogy, an MDL event ledger, and bounded
one-step/finite-rollout defect metrics. Its tests establish implementation
regressions for the selected finite functions. The PR explicitly does not
claim a uniform atom-frame bound, continuum commutation, speedup, fidelity
theorem, NS closure, regularity, or Clay authority.

The Agda side already has the matching formal interfaces:

- `DASHI.Physics.CFD.SparseTwistLESOperator` — signed sparse carrier, twist,
  lossless structural codec, and abstract commuting-square obligations;
- `DASHI.Physics.Fluid.BandedVorticitySpinTwist` — periodic banded signed
  vortex atoms and faithful-to-fast erasure boundary;
- `DASHI.Physics.CFD.SparseTwistFluidCrossPollination` — explicit carrier
  permutation, atom embedding, and fining-policy adapter;
- `DASHI.Physics.Closure.NSFilamentFiningCore` and its runtime bridge — finite
  support/lifetime laws and the tested sibling parity receipt.

This is a genuine plug-in point for Paper 1: use the Python implementation as
a bounded finite producer/diagnostic and the Agda modules as the typed contract
and claim boundary. The abstract formal commuting law must not be reported as
having been instantiated by the current proxy unless an actual same-step
correspondence is proved.

### Required integration work

1. Match the PR’s atom parameterization and periodic grid conventions to the
   Agda atom/band carrier without silently changing sign or support semantics.
2. Run a real parameterized lifetime/MDL sweep, not filename-only baseline,
   lifetime, and strict variants.
3. Compare truth, decoded field, proxy step, and finite rollout on identical
   snapshots, resolutions, and seeds; report defect, support, enstrophy, and
   circulation errors.
4. State whether the result is a calibration, negative control, or conditional
   finite estimate in Paper 1. It cannot discharge the physical continuum,
   BKM/Serrin, or Clay gates.

## PR #4 — reduced free-surface hull model

The PR adds a deterministic 2D Saint-Venant/shallow-water finite-volume
producer with Rusanov fluxes, a fixed hull mask, reflective wall states,
positive-depth and bounded-mass diagnostics, and a reproducible fixture. Its
own fidelity marker excludes 3D VOF/RANS/LES, breaking spray, cavitation,
moving-hull coupling, and NS Clay authority.

This is not the same mathematical object as Paper 1’s periodic incompressible
Navier–Stokes carrier. Its useful role is narrower: a separately labelled
physical-model fixture, boundary-control example, or future CFD companion. It
should enter Paper 1 only if a same-object map to an existing NS source is
proved; otherwise it remains support and must not be used as evidence for NS
regularity or continuation.

## Editorial disposition

No new standalone paper is justified by these two PRs at present. PR #3 is a
Paper 1 integration lane. PR #4 is a support/companion lane pending a real
same-object question. The existing formalism is therefore useful and already
implements the carrier-level match, but the numerical implementations still
need their own correspondence, calibration, and fidelity evidence.
