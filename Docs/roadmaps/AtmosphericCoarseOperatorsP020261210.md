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


## Heterogeneous material correction — 2026-12-10 continuation

Implementation: [local heterogeneous Maxwell](../../scripts/atmospheric_heterogeneous_core.py), [independent geometry controls](../../scripts/check_atmospheric_local_operator_controls.py), [formal identities](../../DASHI/Environment/LESAtmosphericHeterogeneousWorkExact.agda).

The exact finite midpoint Schur system is A = I + h² CᵀC + U diag(m-1+h sigma) Uᵀ, h=dt/2, fixed positive electric Hodge m, magnetic identity. The background inverse uses the existing separable sine operator (resolvent identity); acquire only support Green block Uᵀ A0⁻¹ U. Classical Woodbury/local Schur elimination; FIT attribution Clemens/Weiland DOI 10.2528/PIER00080103; reuse existing CoarseDynamicsCommutatorExact and RTXQuantitativeRefinementExact. Filsinger PR #1524 owns indexed local Cayley/ADE source stages; not duplicated or silently imported. No new Maxwell theory.

All dielectric corrections mandatory. For admitted sigma_hat, omitted conductivity residual r=dt(sigma-sigma_hat) E_mid_hat; error in fixed W=diag(M,I) norm bounded at every prefix by sum ||M^-1/2 r||. Proof: the full passive midpoint step is contractive by discrete energy, and the forced defect resolvent is contractive in W. Compute residual using the support Green block, without a fine reference solution. Batched reopening predicts an omitted squared-norm tail, then recomputes the coupled local field before accepting; finite termination by admitting every active edge. Independent charge ledger uses material impulse plus admitted conduction current; it does not claim equality to full-model charge after omission. Source work and passive heat balance for admitted model. Fixed displacement during dielectric revision gives signed storage change D²(1/m_new-1/m_old)/2; variable Hodge integration remains open.

Executed local archive experiment: 237 E edges, 108 B faces, 49 material edges (12 dielectric), 240 ticks, fixed illustrative dielectric and time-varying illustrative passive conductivity. Full-support max discrepancy versus independent sparse midpoint 7.025e-13; uniform reduction control 7.795e-13. At total budget 5: mean admitted 25.775/49 edges, max weighted field error .746845, prefix bound 4.218336, Gauss 7.106e-14, work 4.939e-13, full-target charge discrepancy norm 1.05935. Six budgets tested, no reference used for admission. Single-edge greedy 3546 local solves at budget 5; batched 446, same accepted history in this fixture. Sum of local factor dimensions cubed: 5,589,396 vs full-support 28,235,760 (80.2% reduction); all runs still 529 background inverse calls (49 acquisition, 480 evolution). No end-to-end speedup claim, no proof that local block is cheap for dense support. 3529 rational assertions (154 scalar elimination, 1125 each forced work, revision storage and scalar equation balance); 60 independent geometry/material comparisons with max 4.98e-15, replay and undeclared-support refusal passed; prior homogeneous standalone controls rerun. Full archive diagnostic, plot, material trace and receipts are in local bundle, not committed. The standalone geometry controls require only committed core and prior coarse core.

Remaining: weighted global proof and outward-rounded arithmetic; direct hierarchical support Green acquisition or clustered compression (avoid one full transform per support edge); retain common flux/cochain interface during adaptive spatial refinement; evolving Hodge/revision work and dispersive ADE with actual charged species; reciprocal multidimensional material trajectories and calibrated ion/electron reactions; natural-event optical/RF and plasma qualification. Normalized replay does not imply SI weather, physical radiating boundary or a self-consistent discharge. Persistent conductivity event trace supplements original material archive; full production codec and native Rust/kernel acceptance remain open.
