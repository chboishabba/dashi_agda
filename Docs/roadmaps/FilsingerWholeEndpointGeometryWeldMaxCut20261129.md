# Filsinger / solar source — whole-endpoint, geometry-forward maximum cut

**Controlling cut:** 2026-11-29, from PR #1537 HEAD `fdfa2ed61c84caf75f43e0ab1c30829fde8f44ff`. Original normalized model is **not** an Earth/device proof. This document ranks reused theorem owners before any new lemma, tracks actual proof obligations from the current 599D/451D/48-cell state to all the endpoints, and provides concrete algebraic reverse targets. **Written does not imply kernel checked; no physical claim is admitted without original-world data.**

## I. Evidence / source-of-truth reconciliation

| Subsystem | Existing source owner (not missing) | Verified content | Missing *inhabitant* / execution |
|---|---|---|---|
| Finite Maxwell/Whitney | `solar_spherical_whitney.py`, `solar_steelman_whitney_lift.py`, `solar_steelman_seven_edge.py`, `solar_steelman_material_metric.py` PR #1537 | Original 18-vertex, 72-edge, 104-face, 48-tetrahedron cochains; exact `D²=0`, SPD kinetic Gram via 144+3 Schur; full rank72 enriched current trace; reciprocal field energy | physical mesh constitutive identification, convergence and calibrated field/port mapping |
| Matched high/low source/receiver | `solar_steelman_loaded_material.py`, `solar_steelman_autonomous_mediator.py`; `solar_steelman_full_rhs.py` | Exact normalized high/low matched work, 48-cell force decomposition, 47 signed face flows, local source/cell-energy cancellation. Positive store offsets (~6.8×10⁴) already retained | physically derived HF material response and externally paid modulation |
| Current delayed return | `solar_steelman_delayed_tangent.py`, `solar_steelman_history_section.py` | Original 599 ambient; 451 exact invariant leaf; two signed delay channels, exact ratio/phase endpoint. First [0,1/100] polynomial enclosure and 12/12 sampled cross-owner tangent checks | original source differentiation identity independent of sampled parity; full-period history map and return stability |
| Exact local arithmetic | `solar_steelman_history_harmonic_enclosure.py`, `solar_steelman_history_coefficient_partition.py`, `solar_steelman_history_endpoint_partition.py`, `solar_steelman_history_polynomial_defect.py`, `solar_steelman_history_defect_replay.py` | `Q(√2)` outward balls, local positive Bernstein store floor, 48 additive row-error receipts, polynomial defect and exact clock conversion | full-period cheap periodic coefficient templates; complete trace slabs or alternate coarse stability gate |
| Cross-object conservation | master `DASHI/Physics/Motors/SmithFilsingerFullVectorPoyntingPortWeldExact.agda` (`1661ea45`), `SmithFilsingerFiniteVolumeMaxwellBoundaryWeldExact.agda` (`801c8ce`) | existing three-component Poynting identity, actual finite-volume oriented face law and same signed selected port balance | `SameOriginalPhysicalFieldBoundary` and `OriginalFiniteVolumeAdmission` with physical E/H/J, exact measured face/port quadrature |
| Whole cycle and independent donor | master `SmithFilsingerReplenishedCycleCapExact.agda` (`ea8fa9ad`), `SmithFilsingerTimeIndexedTransferExact.agda` (`ae92d7ae`), PR #1537 `SmithFilsingerRetardedFaceCycleWeldExact.agda` | same-cycle natural+controller work cap once every storage/flight state returns, launch+flight=arrival; no free energy assumption | `SameOriginalCycleAdmission`, independent solar/ionospheric source budget, simultaneous original pins/return/load records |
| Original apparatus identification | PR #1537 `SmithFilsingerSourceEdgeAdmissionBidiExact.agda`, `SmithFilsingerWindingOwnerReturnCutBidiExact.agda`, `SmithFilsingerSwitchedCoupledStorageBidiExact.agda` | exact multiple wiring hypotheses and no-unique-winding-from-words counteridentification | authentic original circuit/pin assignments and synchronized measured power in same boundary |
| Signed solar flux donor | PR #1555 `scripts/smith_filsinger_solar_vortex_sympy.py` (`284c4ca4`) | cylindrical three-component MHD Poynting flux, affine twist reverse target and source work integral, with zero-slope all/none/undecided | independently observed Earth coupling; Gong simulation is NOT a ground measurement |
| Force/antigravity discriminator | PR #1537 `YMEMForceGravityFilsingerSameOriginalPhysicalCutExact.agda`; master finite source/boundary owners | exact five-channel confounding logic and ordinary EM comparator; not a gravity measurement | controlled calibrated force–acceleration, clock, optical, TT or free-fall discriminator as applicable |
| Data / environment | PR #1537 `solar_earth_retarded_current.py`, `solar_earth_coupled_cell.py`, original data receipts and study-tier provenance | exact normalized retarded/synthetic Drude operators, source-tier distinction and external-data index | simultaneous *measured* time series at the source/ground ports; cannot infer 3.915/7.83Hz Earth response from AusLAMP 0.000015625–0.1875Hz |

The actual local 48-cell checkpoint result is recorded at `Artifacts/smith-filsinger/solar_history_actual_distributed_execution_20261129.json`: A 599×599; B1 599×48; B2 599×48; R 48×599. No full-period strict return certificate in that receipt. The original closed PR #1524 is **merged**, so these physical-source owners must not be marked missing simply because they are outside PR #1537. PR #1555 remains separate; preserve donor attribution and no invented measurement.

## II. Geometry-forward solution of the whole before the detail

```text
Original Whitney/Maxwell + local material (EXISTS)
        | exact energy Pcore=diag(M,N,2H)
        v
  323D Pcore Acore + Acore' Pcore = 0   [EXECUTED, TRUE]
        | weld original 48-cell signed material/store/port work
        v
  599D coupled A(t), B1(t), B2(t), R(t) [FIRST SLAB EXECUTED]
        | exact 451D invariant Q,L, three delay tangencies [EXECUTED]
        | exact 48 algebraic endpoints [EXECUTED]
        v
  full interval/history state operator T : X -> X
        | coarse route A: cross-term/hypocoercive energy with delayed
        |                  passivity plus finite-window observability
        | coarse route B: finite-return T^p with weighted Lyapunov P
        |                  and certified history/smoothing residual
        | conditional shortcut: uniform signed weighted Halanay gate
        v
  strict ||T^k||<1 on the full invariant history section [OPEN]
        | natural nonlinear Lipschitz/tube + positive stores [OPEN]
        v
  same state multi-cycle stable normalized model [OPEN]
        | Maxwell face + same calibrated source/ports + measured loss
        v
  same-original physical cycle / independently bounded source [OPEN]
        | matched original measurements and mechanism discriminator
        v
  original-world acceptance / alternative-mechanism comparison [OPEN]
```

The *coarse whole-theorem* is an implication whose hypotheses are independently auditable: (1) exact invariant leaf; (2) compatibility (h(0)=R(0)x(0)); (3) pointwise/interval energy and delay inequalities or a validated return-power inequality; (4) strict operator norm of a full history return power; (5) quadratic nonlinear remainder and store floor; (6) same-original field/port/source witness. Failure of a sufficient inequality is **not** proof of instability.

## III. Exact structural obstruction and resulting path

**Proven on the existing real core:** (P_c=operatorname{diag}(M,N,2H)), (P_c A_c+A_c^\top P_c=0) in 323 coordinates. This is not damping. For every block-diagonal full metric (P=\operatorname{diag}(P_c,P_t)), choose a nonzero vector ((v,0)). Its instantaneous weighted quadratic energy derivative vanishes:

[
(v,0)^\top(PA+A^\top P)(v,0)=v^\top(P_cA_c+A_c^\top P_c)v=0.
]

Consequently **no strict negative uniform instantaneous logarithmic norm can be certified in that unchanged block metric**, regardless of a sampled spectrum or first-slab row norm. This precise noncoercivity claim does **not** rule out eventual coupled decay. The correct geometric construction is (i) an **off-diagonal cross-term hypocoercive metric** (P_h=P_0+C+C^\top\succ0), (ii) an exact integrated dissipation/observability inequality on the invariant leaf, or (iii) a **multi-period weighted Lyapunov** (T^{p\top} P_h T^p\prec P_h), including continuous-history approximation error. Use signed face and loss ports; never treat a positive infinity row-sum bound as an instability witness. Before claiming solution, test for remaining exact neutral/Jordan directions after projection.

## IV. New reusable executable constructors, written this cut

`scripts/solar_steelman_history_weighted_reverse_cut.py` supplies:

1. `psd`: exact rational symmetric Schur/LDL test with zero-pivot off-diagonal refusal; strict positive variant.
2. `weighted_inequalities`: the **four** exact weighted operator gates
   [
   2\mu P-(PA+A^\top P)\succeq0,\quad
   b^2 H-B_1^\top P B_1\succeq0,\quad
   c^2 H-B_2^\top P B_2\succeq0,\quad
   r^2P-R^\top H R\succeq0.
   ]
   These are separate *inputs to prove*, not assumptions silently inserted as PASS.
3. `bernstein_controls` and `polynomial_witness`: prove a signed quadratic-form inequality for every time in a rational slab by positive-semidefiniteness of **every exact Bernstein control matrix**, not three sampled times.
4. `norm_error_transfer`: converts existing exact infinity-norm polynomial errors into outward rational energy-metric errors only after checking (H\succeq\alpha_HI) and (P\preceq\beta_PI); preserves the source of approximation error.
5. `lossless_core_obstructs_diagonal_damping`: records the precise instant-decay no-go above.
6. `reverse_whole_period`: sufficient **coarse complete-period** delay comparison. For (x'=Ax+B_1h(t-\tau)+B_2h(t-2\tau)) with (h=Rx), a rational (\eta>0) and verified uniform coefficients must satisfy
   [
   \mu+\eta+r\bigl(b e^{\eta\tau}+c e^{2\eta\tau}\bigr)<0.
   ]
   With complete initial history compatibility, the derived return cap is
   [
   g\le\max(1,r)\max(1,r^{-1})
            e^{-\eta(T-2\tau)}<1.
   ]
   Its exponential approximations are exact outward rational bounds. This path is mathematically **conditional** and specifically blocked for naive block-diagonal (P_c\oplus P_t).
7. `nonlinear_tube`: after a certified linear return norm (q<1), a proven quadratic remainder/lipschitz constant (K), positive-store floor (s>0), and coordinate transfer factor (d), exact (\rho>0) satisfies (q\rho+K\rho^2\le\rho), (q+2K\rho<1), and (d\rho<s). Rejects missing margin; this does not construct (K).

**Local acceptance:** synthetic scalar/matrix PSD, positivity/refusal, Bernstein whole-slab inequality, rational norm conversion, coarse delayed return positive/negative and nonlinear tube positive/negative controls have passed in Python. The exact repository module was committed but still requires a byte-identical module-level run, not merely the matching standalone construction. Rechecking strict positivity of the full 323×323 exact Gram using a generic dense LDL exceeded 90s: **use the existing 144+3 block-Schur and Whitney SPD witnesses**, not that slow generic check. The original physical-core **skew identity** itself was independently rerun and passed in 2.325s.

## V. Precise remaining lemmas: proof search priorities, owners, inverse targets

| ID | Exact missing lemma / weld | Reuse-first construction | Reverse-solve success criterion |
|---|---|---|---|
| **L0** | Differentiating original full nonlinear source/face RHS yields the independent (A,B_1,B_2,R) on the **same** 599 state and delays | `solar_steelman_full_rhs.py`, `solar_steelman_reservoir_return.py`, `solar_steelman_delayed_tangent.py`, `solar_steelman_history_matrix_enclosure.py` | an exact symbolic chain rule / source identity for all 48 cells, not sampled 12/12 parity |
| **L1** | Full-period coefficient enclosure in less than bounded execution budget | 48 additive source partitions, certified local store Bernstein floors, periodic Fourier carrier | periodic phase-translation reuse + rational interval subdivision; deterministic manifest/complete coverage and signed per-row error sums |
| **L2** | SPD full compatible metric and signed energy/delay map for invariant leaf | (P_c) core and exact (Q,L,R); source/face skew ledgers; Gram Schur | exact cross-term (P_h\succ0) and LMI / integrated signed energy inequality on leaf and delay channels, no invented damping |
| **L3** | Finite-window observability, including neutral/Jordan exclusion | 47 face-tree transfers, load/source ports, reciprocal Maxwell core, anchored rotor | either finite observation Gram positive definite on `ran Q` **or** actual noncontracting kernel witness |
| **L4** | Full continuous-history (T^{p+1}) strict certificate | existing `history_trace_certificate`, `history_clock`, `history_acceptance`, local-growth/defect replay, new weighted gate | one **complete** period, every history position, authenticated aggregate error, strict (<1) margin and independent parity. A finite matrix spectrum alone does not suffice |
| **L5** | Local nonlinear return map and invariant positive-store tube | original energy/store ratio vector field, 48 positive periodic store primitives | explicit rational radius/second-derivative bound and (q+2K\rho<1,;d\rho<s) |
| **L6** | A physically derived local high-frequency force, passive causal material tensor and finite-width parameter | loaded exact two-band field; 48 cell `K`; reciprocal component/Drude donor `solar_earth_coupled_cell.py` | same `E,H,J` across driven and received sidebands; signed measured work pays modulation; check passivity, causality, bandwidth and material bounds |
| **L7** | Original spatial/time-indexed field-to-face and port quadrature | **master** `FullVectorPoyntingPortWeldExact`, `FiniteVolumeMaxwellBoundaryWeldExact`, `TimeIndexedTransferExact` | inhabit the existing `SameOriginalPhysicalFieldBoundary` and `OriginalFiniteVolumeAdmission` with original conductor/return and displacement-current geometry |
| **L8** | Original source replenishment and independent accessible work | master `ReplenishedCycleCapExact`, `SunEarthCoupledSourceExact`; #1555 MHD reverse twist | actual calibrated (\int E\cdot J\), source/driver partition, independent source cap and all storage/flight states restored at cycle boundary; no controller counted as natural source |
| **L9** | Original-pin identification and four-world falsification | PR #1537 source-edge/winding/spoken no-unique theorems and ordinary EM/GR comparators | synchronize original pin/ground returns with source/load timing; discriminate ordinary EM, source misattribution, constitutive HF and genuine gravity mechanism. No inference from anecdote/simulation |
| **L10** | Formal acceptance of composed same-object endpoint | existing Agda finite-volume, same-field, cycle-cap records, exact source tiers | Agda/Lean kernel checks, actual instantiated records, independently paid data assumptions; no bare record of arbitrary `Set` tokens passed off as experiment |

**Dependency-critical path:** L0 → L1 → (L2 and L3 in parallel) → L4 → L5 is the normalized stability theorem. L6 → L7 → L8 → L9 → L10 is a distinct physical-world theorem with independent evidence. Neither can be deduced solely from the other. A geometric mathematical construction may close L0–L5 while original apparatus evidence leaves L6–L10 uninhabited.

## VI. Execution and acceptance regime

- Source files, roadmap and receipts **stay committed with PR #1537**, not delivered as unrelated chat attachments. No GitHub CI. Use local SymPy/NumPy/SciPy with **90-second per-worker timeouts and checkpoints**.
- Stage one: exact source chain rule (single cell, one directed signed edge, then shared symbolic template across 48), property-based perturbation against original nonlinear RHS. Produce exact nonzero counterexample if parity fails.
- Stage two: full-period Fourier phase-template/enclosure reuse. Certify endpoints + interval coverage independent of integration resolution; save source and checkpoint SHA256 provenance, and compare degree refinement. Stop monolithic 48×~628 recomputation.
- Stage three: factor (P_c) from existing Whitney SPD Gram; search off-diagonal (C) using reverse-solved signed port constraints and the finite-window observability Gram. A coarse certificate should cover the entire return first; refine only the worst cells/time intervals.
- Stage four: strict return Lyapunov/power and local nonlinear tube with positivity. Report necessary neutral-mode exclusions, exact margins and full history norms. If the bound fails, distinguish a failed *sufficient* estimate from an actual unstable eigenvalue/witness.
- Stage five: compose only existing formal owners for pointwise Maxwell/finite volume/work cap; treat empirical source and original pin evidence as **explicit open witnesses**. Preserve uncertainty and competing mechanisms; no fabricated measurements.

**100% checkpoints:** (a) all original 48 cells and both signed delay channels = 100% coverage; (b) all 451 leaf coordinates and their history compatibility = 100% tangency; (c) entire period and every history knot/continuous sector = 100% return coverage; (d) positive-store and dissipative source ledger = 100% physical boundary work; (e) all same-original field/pin/temporal/evidence records = 100% physical admission. A PASS of (a,b) is not (c,d,e).

**Next implementation route:** factorized observed dissipation on the 451D leaf and original 599D nonlinear Taylor remainder; there is no further need to rediscover the already merged Maxwell/cycle constructors. The weighted one-step uniform Halanay shortcut is for geometries with an actual strict signed metric—it will *correctly refuse* the uncoupled lossless core. The main route is finite-window/return hypocoercivity, not wishful instantaneous damping.
