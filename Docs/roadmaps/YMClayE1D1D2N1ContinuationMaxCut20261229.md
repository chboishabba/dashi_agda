# YM E1 / D1 / D2 / N1 continuation max-cut

## Scope

This cut stays on the original 4D SU(3) Yang–Mills source. It does not use a surrogate measure, an auxiliary Hamiltonian, or a selected finite-dimensional model as a continuum substitute.

The new Agda owner is:

`DASHI/Physics/YangMills/YMClayE1D1D2N1ContinuationExact.agda`

It is wired into the analytic spine and `DASHI/Everything.agda`.

The owner now directly reuses `YMClayE1VariableCutoffCylinderLimitExact.ActualVariableCutoffCylinderFamily.originalWilsonConverges` through `E1SelectedConvergenceAdapter`; it does not introduce a new convergence oracle.
The owner now also binds the existing `BalabanOSMassGapClosure` and `BalabanClayLocalNoncollapseExact` carriers. `sameE1PhysicalGapCompiler` is a real conditional compiler from D1 clustering plus the existing same-H authority to a mass-gap certificate; it does not inhabit the clustering or spectral premises.
The owner now exposes the assembled OS0/OS1/OS2/OS3/OS4/OS5 projections and the N1 positive-norm-to-nonzero-vector compiler directly. These close only the logical consequences of supplied E1/N1 witnesses.

## What is now composed

| Gate | Structural result | Physical status |
|---|---|---|
| E1 | One changing-cutoff Wilson source parameterises the continuum carrier and all downstream routes | Conditional: cutoff/volume trajectory, same-source OS limit, and interacting identification remain required |
| D1 | Existing retained-residual factorization and finite dyadic scale composition are attached to the E1 source | Conditional: full original Wilson small+large clustering with uniform physical (q < 1) remains required |
| D2 | Hamiltonian, scale, dense spectral detection, and spectral exclusion are typed as a route over the same E1 object | Conditional: same-H physical gap and full nonvacuum exclusion remain required |
| N1 | Renormalized local gauge-invariant observable, noncollapse cumulant, and same-E1 nontriviality are typed together | Conditional: a genuine continuum noncollapse witness remains required |

## Exact same-object rule

The D1, D2, and N1 records are parameterised by the same `E1OriginalContinuumSystem`. Therefore the composition cannot silently change the continuum carrier between clustering, Hamiltonian, and nontriviality claims.

The carrier equalities exposed by the module are definitional identity projections. They prove the weld shape, not the physical fields.

## Remaining source-native lemmas

1. E1.01: construct the literal changing-cutoff (a -> 0, L -> infinity) trajectory.
2. E1.02–E1.05: construct fixed-physical-support gauge-invariant cylinders, the uniform Cauchy limit, same-source OS axioms, and interacting identification.
3. D1.03: prove the full original Wilson small+large physical clustering estimate with one cutoff/volume-uniform (q<1).
4. D1.04: transport that estimate to the same E1 Schwinger limit.
5. D2.01–D2.05: reconstruct one same-E1 (H_{OS}), prove a common physical mass scale, detect the full nonvacuum gauge-invariant core, exclude the full low-energy spectral interval, and interpret the gap in physical units.
6. N1.01–N1.03: construct the renormalized gauge-invariant observable, prove a nonzero interacting cumulant/variance after renormalization, and place that witness in the same E1 OS theory.

`clayYangMillsPromoted` remains `false`.


## Source-native next producers

The exact source owners are now pinned:

- **E1:** `YMClayE1OriginalNormalizedRefinementCauchyExact.GroupRefinement.ActualNormalizedRefinementSource`. The required inhabitant is an adjacent-increment majorant whose cutoff tails vanish uniformly in the starting cutoff. The existing telescope then constructs the selected real Cauchy law.
- **D1:** `YMClayD1OriginalRealCMP116VariableCutoffExact.OriginalRealCMP116PhysicalSelection` plus the literal full-Wilson small/large bridge in `YMClayD1OriginalFullWilsonSmallLargeFieldExact.OriginalSmallLargePhysicalSource`. The missing payment is the same-source large-field remainder and one physical (q<1), uniform in cutoff and volume.
- **D2:** `YMClayDirectSourceOSMassGapFrontierExact.directSourceOSBuildsPhysicalMassGap` is the terminal compiler. The missing input is a dense centered gauge-invariant core bound for every nonvacuum vector, with one common physical decay rate and no invisible low-energy sector of the same (H_{OS}).
- **N1:** `BalabanClayPlaquetteNoncollapseContinuumCalibrationExact` supplies the finite calibration shape. The missing payment is a genuinely renormalized local observable whose OS norm/cumulant survives the same E1 limit and is demonstrably interacting.

These owners are source-specific and same-object. No finite fixed-length bare plaquette result substitutes for the E1/N1 continuum payments.

## Source-native compiler max-cut

Added DASHI/Physics/YangMills/YMClayE1D1D2N1SourceNativeMaxCutExact.agda and wired it into DASHI/Everything.agda.

This cut closes the following implications without changing the carriers:

- the existing E1 telescope is recorded as consuming the exact tailVanishes source field;
- the existing D1 full-Wilson theorem is recorded as consuming a genuine large-field remainder, and the zero-remainder shortcut is not accepted as a physical payment;
- the existing dense-core theorem is exposed as the direct implication from uniform same-H core decay to full positive-subgap spectral exclusion;
- the existing N1 calibration theorem is exposed as the direct continuum OS lower-bound and nonzero-observable implication.

The four source payments remain conditional. This is intentional: the repository still has no literal inhabitant for E1 tail vanishing, the original-Wilson large-field remainder plus uniform q, the same-H dense-core physical decay, or the renormalized interacting E1 observable. No promotion flag changed.
\n