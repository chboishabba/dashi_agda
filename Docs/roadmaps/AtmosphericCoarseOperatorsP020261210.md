# Atmospheric P0: directly acquired coarse Maxwell operators

Parent: [RTX finite visibility frontier](RTXFiniteVisibilityFrontierP020261208.md). Implementation: [direct operator kernels](../../scripts/atmospheric_coarse_operator_core.py), [Agda identities](../../DASHI/Environment/LESAtmosphericCoarseOperatorExact.agda).

Reuse: CoarseDynamicsCommutatorExact, RTXQuantitativeRefinementExact, LESMultiphysicsFidelityEscalationExact, existing Filsinger PR #1524 indexed Cayley face (cross-branch; not imported). Prior art: Weiland/Clemens FIT DOI 10.2528/PIER00080103; classical separable sine-transform Laplacian, Galerkin projection, discrete summation by parts. No new generic reduction or Maxwell theory claimed.

## Executed lanes

- Direct rectangular identity-Hodge Maxwell modes: eigenvalues are sums of two sine-square factors; input column projects by horizontal sine difference times vertical DST. Each mode advances a scalar complex Cayley recurrence. Recover the full longitudinal component from cumulative original current minus its transverse projection, independently of admitted wave modes.
- Uniform all-prefix error: for each mode bound omitted amplitude by min(|b| sum |j|, (|j0|+max|j|+TV(j))/(dt omega)), with b=1/(1+i dt omega/2). Orthogonality gives root-sum-square over omitted modes. Bound follows summation by parts and |r|=1; source summaries precede evolution. No reference solution selects modes. Fixed archive, zero initial field, uniform closed identity Hodge; no physical SI, open radiation or nonlinear feedback claim.
- Spatial ternary blocks: P0 bilinear nodal interpolation, P1 longitudinal 1/r times transverse linear interpolation, P2 1/r². Gf P0=P1 Gc and Cf P1=P2 Cc. M=P1^T P1, K=P2^T P2 acquired directly from 1D hat Gram sums. Source restriction P1^T I from block sums. Coarse charge is P0^T rho, NOT the entire fine Gauss constraint. Coarse work balances. Lifted fine defect bound: sum of norms of fine midpoint equation residuals, since Cayley is orthogonal and inverse left block contractive. Residual evaluation currently uses full lift and is charged.

## Verification

Independent local Python diagnostics using these kernels on the preceding local archive (8470 events, 240 ticks, 9x12 mesh, normalized dt=.15): 4375 exact assertions, 66 synthetic modal comparisons, full-mode max state error 6.074e-13; 53/108 modes at budget 5 with bound 4.883 and max all-tick error 1.817, Gauss 4.974e-14; 12720 versus 25920 mode updates. At budget 1, 93/108 modes, bound .974, error .383. No measured wall-clock speedup or free source acquisition. Spatial 3x4 coarse mesh 43 vs 345 coordinates, Gauss 7.15e-14, work 4.43e-13, lifted error 39.294, residual bound 273.582: reject for tight budgets. 858 exact Gram/hat assertions and 170 additional commutation/Gram/source projection comparisons on 16 geometries (max 2.23e-16). Full diagnostics and archive in local bundle; standalone repository core has no dependency on unavailable archive. Source-written Agda, no kernel/CI receipt.

## P0 remaining gates

| Gate | Status | Remaining payment |
|---|---|---|
| Direct modal construction | candidate / executed | arbitrary geometry/material, physical Hodge, native lowering |
| State budget | conditional / executed | outward rounding; varying operators; online future-source bound |
| Spatial compatible coarse block | candidate / executed | strong local residual bound without full lift; adaptive interface and reflux; tight-budget case currently rejected |
| Multidimensional matter | leafOpen | compatible multidimensional moist transport and current/force/contact work |
| Plasma and TLE | leafOpen | natural-event ion/electron kinetics, conductivity, optical and RF calibration |
| Persistence | partialPaid | original path/trace/residual/zero/sign maintained by archive; persistent full material and changing-operator codec open |
| Native/formal | leafOpen | Rust and Agda/Lean acceptance, independent benchmark, measured costs |

Next: use local cochain blocks and existing LES fidelity escalation, real commutator residual bounds and source-owned regional updates; add physical Hodge and material coupling before claiming a weather prediction. Controlled assumptions, testable acceptance, reproducible source/clock, explicit refusal and revision trace; no ISO/NIST certification claimed.
