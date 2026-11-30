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

## VII. Executed time-order geometry cut — 2026-11-29, superseding frozen-only screens

The exact first-slab 451-leaf rationalized present generator has modular frozen rank 369/451 at time zero for **both** p=65537 and p=104729, with 82 frozen zero directions. This is **not** 82 common static modes: the stacked three sampled A(s) (s=0, 1/2, 1) has rank 451/451 at both primes. The source/load + 47 relative rotor differences + anchor observation rows, evaluated through each isolated frozen Krylov model, remain rank 369. Adding original material-coordinate readbacks gives rank 451 at frozen time, but those readbacks are *not* actual installed sensors or a dissipative physical law.

Cross-time noncommutative algebraic word transport reuses **only original port/rotor observation rows** and yields exact rational-centre modular ranks 369 -> 417 -> 451 at normalized s=0,1/2,1, under both primes. This demonstrates a generated word-space mechanism but **arbitrary switching is not the actual clock**.

The **correct prescribed-clock** Taylor construction `solar_steelman_history_fixed_clock_jet.py` now solves (on s in [0,1], h=1/100)

[
(k+1)U_{k+1}=h\sum_{j=0}^{\min(k,4)}A_jU_{k-j},\quad U_0=I,
qquad J_k=O U_k.
]

`scripts/check_solar_steelman_history_fixed_clock_jet.py` reconstructs exact modular polynomial coefficients, projects with existing Q,L, and checks the **actual fixed-clock ordering**. The original 56 source/load/rotor observation rows reach ranks 56 at order 0, 144 at 5, 344 at 30, 424 at 40, 448 at 43 and **451 at order 44**, independently under primes 65537 and 104729. These are true algebraic full-column-rank witnesses for the **exact rational polynomial centre's analytic ODE**, not for the unrounded Fourier coefficient law, and not for the delayed system. Executed receipt: `Artifacts/smith-filsinger/solar_history_prescribed_clock_451_observability_20261129.json`. Previous mixed-time receipt: `Artifacts/smith-filsinger/solar_history_mixed_time_port_observability_20261129.json`.

**New exact missing weld L3a:** rank of jet observation must be upgraded to a **quantitative finite-window Gram lower bound** robust to the certified uniform Fourier/polyball coefficient error. Do not compare 44 high derivatives using a mere uniform error bound: amplitude enclosure does not imply derivative enclosure. New owner `solar_steelman_history_observation_gram_weld.py` constructs a rational polynomial fundamental matrix U, bounds the exact differential residual via Bernstein, and compares the positive rational approximate Gram (G=\int_0^1(OU)^\top(OU)ds) against its perturbation. Its explicit sufficient robust condition is

[
G\succeq\alpha I,qquad
\epsilon_U\le e^{h(\|A_0\|+\delta_A)}
(\|U'_N-h A_0U_N\|+h\delta_A\|U_N\|),\qquad
n m[2\|OU_N\|\|O\|\epsilon_U+(\|O\|\epsilon_U)^2]<\alpha.
]

This is proved for rational toy controls (positive/negative), **not yet for the 451D model**. The ambient bound A≈7852 is too large for naive `exp(h A)`; factor physical core's exact skew and derive a hypocoercive **signed growth** bound first. L3b then extends Gram from nondelayed ODE to the *full method-of-steps delayed history* and produces a genuinely signed loss/observability lower bound. This is the explicit proof route from rank to true continuum observability, with no inferred missing device sensors.

**New exact missing weld L4a:** link the same-state finite-window observed dissipation to the existing signed source, retarded-flight and restored storage records. New owner `solar_steelman_history_observation_energy_weld.py` accepts the rigorously paid hypotheses (E(T)+D+L=E(0)+S,, D\ge\alpha E(0),,S\le\sigma E(0),,L\ge-\ell E(0)), then derives (E(T)\le(1-\alpha+\sigma+\ell)E(0)). Reverse-solve for a requested rational q<1 via (alpha\ge 1+\sigma+\ell-q^2). This is a valid algebraic *conditional* return theorem, **not an admitted signed source/flight identity on the 599D retarded system**. Pull source/flight witnesses from existing master `ReplenishedCycleCapExact`, `TimeIndexedTransferExact` and PR #1537 `RetardedFaceCycleWeldExact`, not a new arbitrary source.

**New L6 reverse physical cost:** `solar_steelman_paid_material_damping_weld.py` and `check_solar_steelman_paid_material_reverse.py` compute exact (Q)-rational kinetic phasor work of a *hypothetical additional* passive term -gamma H z. To keep the existing two-band orbit, an **extra compensated source** +gamma H z_star(t) is mathematically mandatory. On the original normalized 48-cell checkpoints its mean source work is gamma times **59046.25528162709** (approximately; w1 59000.82256039561, w2 45.432721231483875), evaluated in 0.284 seconds at gamma=1. Therefore the reverse available gain is gamma <= independently_paid_extra_work / exact_kinetic_mean. With **zero** admitted *additional* source work, this particular orbit-preserving material damping shortcut admits gamma=0, not free stabilization. This is neither a measured watt figure nor proof that natural solar input pays the new loss. Receipt: `Artifacts/smith-filsinger/solar_history_paid_material_damping_reverse_20261129.json`. Preserve exact original high/low matched unit useful output separately.

### Revised critical-path owners

- **L0:** symbolic original RHS-to-tangent equality all 48 cells/time, plus compatible phase/ratio derivative. An analytic template proof can reuse the already verified source/edge tensors, not rerun unbounded finite differences.
- **L1:** certify complete period efficiently via phase-indexed cached Fourier templates and outward rational piecewise coefficient errors. Existing first 0.01 slab does not cover 2pi.
- **L2:** factorized SPD/hypocoercive coupled metric (lossless core no-go demands cross terms or finite-window comparison); 323D generic dense LDL timed out after 90s, so reuse existing 144+3 Schur owner.
- **L3:** prescribed-clock full-column **rational-centre** rank is now obtained (jet order44); true Fourier robust finite-window Gram **OPEN**. The exact input gaps are positive lower Gram witness and observation-error budget, *not more modular rank experiments*.
- **L4:** full delayed-history observability/energy/flight signed identity, exact restore, and strict return margin **OPEN**; source and flight accounting owners EXIST.
- **L5:** nonlinear normed-history derivative and positive-store tube **OPEN**; exact arithmetic implication already written.
- **L6–L10:** physical constitutive/source/pin/face/measurement admissions stay independent; extra damping cost demonstrates why no unsupported passive sink/source may be inserted.

**Stop conditions at every 100% gate:** rank 451 on rational centre is not full clock-plus-delay continuum stability; local mathematically possible compensation is not a measured natural source; pointwise Maxwell conservation is not a calibrated same-original face/source receipt. All status promotion must cite a complete committed execution or kernel receipt.

## VIII. Reuse-first source-to-tangent and full delayed observation weld — executed local identities

The original exact RHS owners were re-read at PR #1537 HEAD: `solar_steelman_full_rhs.py`, `solar_steelman_reservoir_return.py`, `solar_steelman_retarded_face_return.py`, `solar_steelman_source_backreaction.py`. Their actual formula layout is consistent with the matrix enclosure's mechanism groups. **New owner** `scripts/solar_steelman_history_tangent_template_exact.py` now checks a single symbolic Jacobian template for every exact occupied cell and directed face, including:

- Ratio (\lambda=(e_0+e_1)/S(h_1-h_0)), with (\delta\lambda=(\delta e_0+\delta e_1)/S +(S'/S)(\delta h_0-\delta h_1)). The material force derivative is (f\delta\lambda+f'(\delta h_1-\delta h_0)). Source material power (-z\cdot f\lambda) follows the same common differential.
- Store halves (\dot e_a=\dot e\,e_a/(e_0+e_1)): at occupied equal halves the two split rows receive (\delta\dot e/2) plus **signed** (\pm(S'/2S)(\delta e_0-\delta e_1)); this is already in the existing 599D matrix.
- Directed positive launch (L=(F+g)\lambda_{src}(t)+(F-g)\lambda_{dst}(t-\tau)) to first order, and delayed arrival (L(t-\tau)) containing (\lambda_{src}(t-\tau)) and (\lambda_{dst}(t-2\tau)). Negative original flow swaps the source/destination labels first. The two flight coordinates remain energy-ledger dependent, not deleted.
- Rotor relative phase/velocity and anchor derivative (\delta\tau=2\delta h_{1,0}-2\delta h_{0,0}-\delta\phi+\delta p_0-\delta q/2) at anchor gain (1/2). The source current and reservoir derivatives include the same (\sqrt{W/W_*}) backreaction, so no independent source work is invented.

The symbolic local templates execute with PASS; **the next exact L0 theorem must map these templates to every index of the original 599D global RHS and the composed delayed pair, retaining the signed face active-branch conditions and every coordinate**. A template PASS alone is not the entire-indexed equality.

**Fixed-clock robust observation owner** `scripts/solar_steelman_history_observation_gram_weld.py` implements a true finite-window Gramian from exact polynomial fundamental-solution approximant (U_N(s)), its exact Bernstein defect and a **uniform coefficient-error** (\delta_A). It checks the Gram floor (G_N\succeq\alpha I) and the perturbation margin via an actual rational matrix PSD test. This is a mathematical alternative to attempting 44th derivative error bounds from a uniform coefficient ball. Local 2-state exact positive/negative controls PASS; the actual 451D quantitative floor remains OPEN.

**Complete delay-charge owner** `scripts/solar_steelman_history_delay_observation_weld.py` proves the conditional forcing adjustment

[
\int\|Ox\|^2/E_0\;\ge\;
\max\bigl(0,\alpha/2-\kappa^2\beta\bigr),
]

provided the same ODE observation Gram has lower bound (\alpha), the true full-system input/output operator has gain (\kappa) and the two **charged** delayed-history source inputs satisfy (\|f\|^2\le\beta E_0). Combining with the same-object flight/source energy owner gives the strict return sufficient inequality

[
q^2\ge 1-\max(0,\alpha/2-\kappa^2\beta)+\sigma+\ell,qquad q<1.
]

The reverse-solve slack explicitly states how much **additional** delayed forcing, source work and flight-boundary loss may be admitted. Synthetic exact positive/negative controls PASS. **No original 48-cell (\kappa,\beta,\alpha,\sigma,\ell) are currently admitted**. Check original source/flight ledger for *same history fibre* before any assertion of strict normalized-model return.

**Go/no-go criteria for completing L0–L5 (not new ad hoc research):**

1. Source-template-to-599D equality and active-directed-face branch sign verified on **all** cells/edges, all time.
2. Original complete 2pi Fourier coefficient/error and dense history trace constructed with checked provenance, or a rigorous whole-period coarse Lyapunov/observability comparison proven instead.
3. Full original 451D, not merely rational-centre, prescribed-clock observation Gram lower bound paid against original Fourier coefficient error.
4. Extended delayed input-to-output/flight energy inequality with all past-history uncertainty and restored storage accounted.
5. Requested rational return bound q<1 and quadratic nonlinear positive-store tube radius admitted by strict inequalities; then kernel checks of formal same-original claims.
6. Independently validated physical source/Maxwell/material/pin/time evidence for L6–L10; no invention of data, physical damping or source amplitude.

The proof direction has advanced from **frozen rank369 and cheap global infinity growth** to a **full 451D prescribed-clock rational-centre observation geometry** and exact quantified continuum/delay/source targets. The final quantitative witnesses, whole retarded return, nonlinear tube and original-world physical data remain OPEN.

## IX. Reconciliation correction: store positivity **already closed**, and formal acceptance gates

The actual original `mediator.pkl` 48-cell Fourier coefficients were independently checked on 2026-11-29. For **every cell** the exact identity

[
c_{0,i}-2\sum_{k=1}^{4}(|\Re c_{k,i}|+|\Im c_{k,i}|)=1
]

holds, along with (c_{-k,i}=\overline{c_{k,i}}). Therefore the original nominal periodic store (S_i(\theta)\ge1) uniformly in clock phase for **48/48** cells. This is not a hypothetical positivity assumption. The local exact run took 0.561s; receipt: `Artifacts/smith-filsinger/solar_history_all48_positive_store_floor_20261129.json`; committed reproducible source: `scripts/check_solar_steelman_actual_store_floor.py`. **Delete "prove nominal positive store" from L5 remaining lemmas.** L5 remains the *perturbed* coordinate-to-store factor, second derivative/Lipschitz bound of the full **delayed** return and radius (\rho\) satisfying all positivity/contraction margins. Do not confuse large positive offsets with independently paid physical energy.

`scripts/solar_steelman_history_tangent_template_exact.py` now establishes the five local Jacobian templates for the original source/retarded full RHS, so L0's remaining proof is **index transport/composition** across the actual original 599 coordinates, not rediscovering single-cell ratio differentiation. `scripts/solar_steelman_history_delay_observation_weld.py` and `solar_steelman_history_observation_energy_weld.py` are the conditional exact algebraic completion of the integrated dissipative-output/flight/source return implication, awaiting the true full-history paid constants. This is a **larger coherent endpoint route** rather than repeated finite differences or unverified additional damping.

**Controlling standalone acceptance runner:** `scripts/check_solar_steelman_history_whole_endpoint_fixtures.py --out <local-receipt.json>`. It executes all eight new exact mathematical proof-owner fixtures locally, each with a 90s cap, records SHA256 and exit codes, and explicitly labels successes **FIXTURE_PASS_ONLY** rather than strict 451D delayed or physical completion. Actual original-model runners for the 451D frozen/mixed-word screen, 451D prescribed-clock jet, material-cost reverse and exact 48-store floor are also committed. Current complete gate ledger `Artifacts/smith-filsinger/solar_history_whole_endpoint_geometry_gate_20261129.json` explicitly lists L0–L10 status. Checkpoint/data files stay in the user's trusted local work directory; no GitHub CI is required or claimed.

**Final remaining critical path, prioritized without artificial bite-size milestones:** (A) symbolic global RHS↔599D delayed derivative; (B) reusable Fourier phase-domain whole-period enclosures and a robust true-Fourier observed energy Gram; (C) method-of-steps original delayed history forcing bound and physical signed flight/source ledger; (D) strict return Lyapunov/power and nonlinear second-derivative tube using the *already proven* unit store floor; (E) original-world source/Maxwell/material/pin/time empirical evidence and formal Agda/Lean kernel acceptance. If the original orbit admits a true unstable/neutral mode or an energy source payment deficit, preserve that as a valid falsifier, not conceal it behind a conditional record.

## X. 2026-11-30 correction — quotient ledgers, then solve the full history endpoint

Re-audited #1537 at `a098c1352c2d0c91a1a35f06f31936e40201bc80`; master search confirms the V2 nonlinear causal/retarded-memory proof roadmaps, full-vector Poynting, finite-volume, replenished-cycle and Green owners. #1519 (open, exact rational periodic powers and binary work Gramians), #1521 (open, nonlinear dispersive work/modulation and Hall/Pedersen split), #1524 (merged, indexed face/Cayley/source identity), #1555 (open, signed solar MHD, not a ground-port measurement) are donor lanes, not physical admission. Do not copy source attribution or borrow empirical authority.

**Structural correction:** the 599-coordinate present vector includes one accumulated heat coordinate, which is independent of dynamics. The 693 unreduced vector also includes 94 flight coordinates. Heat evolves quadratically away from the lock; zero heat is only tangent-invariant, not nonlinear-invariant. An independent heat offset and each independent flight offset are exact neutral ledger directions. The correct contracting section is the existing 451D affine dynamic leaf plus continuous 48-ratio history on [-2 tau,0], with the 598 feedback coordinates represented before restriction. The affine constraints are b in im C, equal store halves, fixed lower phases, weighted position sum(theta1)+2 phi=0 and weighted momentum sum(p)+2 q=0. Nonlinear preservation follows from b'=-C E, the common proportional split of every material/face source, pairwise opposite edge torque, anchor (-2 tau,+tau), and position derivative equal to momentum. The heat coordinate must be omitted from the dynamic projection and accumulated, not set to zero as a physical condition. Compatible flight at t is the integral of the actual directed launch over [t-tau,t]; its derivative is launch(t)-launch(t-tau). Independent offsets are refused as physical compatible flight, not hidden by a contraction claim. Heat increment need not vanish on a perturbed cycle.

**Same-RHS weld:** `solar_steelman_retarded_face_return.py` now exposes one shared present RHS taking ratio history (two delayed samples), with its legacy full RHS delegating to that kernel. `solar_steelman_nonlinear_history_quotient.py` consumes the existing exact Q,L and target/derivative, provides the nonlinear dynamic deviation adapter, explicit heat/flight outputs, flight integrand, exact local structural identities and all-time tube guard. The adapter is numerical parity only; the independently indexed analytic derivative equality against the exact polynomial enclosure is still L0. No rounding-based equality is promoted. The ratio endpoint is h(0)=ratio(t,x)-1; initial history must be continuous and compatible. The guard requires all-time ambient gain G, not only return radius. With radius rho, store floor s, global Fourier derivative bound s', ratio deviation delta=max(rho,2(1+s')G rho/s). Every signed face with F=|f|>0 must satisfy F>2 max(F,g) delta+F delta^2; this preserves both occupied and inactive positive-part branches. Require G rho<s/2 and G rho<Wstar. Return defect eps must satisfy eps+q rho+K rho^2<=rho and q+2K rho<1. The nominal s=1 is already paid; G,K and actual margins remain to be constructed. Local identities are not a complete original indexed proof.

**Strict history endpoint (primary route):** `solar_steelman_history_power_profile.py` reuses the original compatible embedding U,V,J and smoothing-first return. In the finite section norm ||Jz||inf use c_0=1 and exact c_j>=||A^j||, A=VMU, with c_j<=the smaller of the two valid upper estimates ||J A^j||inf||V||inf and ||J A^j V||inf (or the paid rational endpoint-majorant equivalents). Direct embedded powers retain cancellation rather than use c_1^j. For full true return norm g, smoothing error e, section error u, p>=1:
```
k = g sum_{j=0}^{p-1} g^(p-1-j)c_j
||T^(p+1)|| <= g c_p + g^p e + (e+u) k
```
Exact reverse error budgets are returned. The first exact T acts on arbitrary compatible initial history; no claim that arbitrary history interpolation is uniformly small. Existing `history_acceptance.complete(...,power_profile=True)` consumes the same authenticated aggregate and clock/trace defects; L3 is **optional** for this route. The loss-energy alternative must use a coercive complete carrier, not only current energy; an L2 history weight alone does not control the C-sup norm. Positive observation rank is not a signed loss lower bound. Use V2 relative energy/Green and genuine loss rows only if the energy route is competitive.

### Superseding maximum-cut schedule and exact blockers

| Gate | Next source-level deliverable / acceptance |
|---|---|
| L0 | Shared ratio kernel and ledger factorization source-written; prove indexed analytic RHS derivative = A,B1,B2,R for all cells, active branches and phase indices, with exact source coefficients. Reuse tangent templates and exact Q,L; do not claim numerical adapter proves symbolic equality. |
| L1 | Reuse coefficient partition, trace certificate, defect replay and signed local-growth owners; full-period deterministic partition/coverage and error aggregate, or a rigorous alternative. Original checkpoint required; first slab only. |
| L2/L4 | Primary smoothing-first exact embedded power profile, seek a strict multi-period bound with actual certified coefficients/errors and original section. Alternative relative/hypocoercive energy with genuinely full-history metric. Preserve exact neutral ledger witnesses; a failed upper estimate does not refute stability. |
| L3 | Conditional energy-route dependency only: robust true-clock quantitative loss Gram, delay forcing charged to complete history, signed loss versus drive. Rank451 rational-centre is not missing; loss observability is. |
| L5 | Nonlinear quotient and branch/positivity/defect guard source-written; actual all-time gain, Hessian/remainder and endpoint compatibility/strict tube required. Heat is a consumer, not a zero coordinate. |
| L6–L9 | Existing constitutive/Maxwell/Green/face/cycle/identification owners first; same calibrated E/H/J, independently attributed drive/natural energy, original pins and discriminatory measurements. No fabricated physical inputs; no simulated ground-port watt admission. |
| L10 | Compose only instantiated original-object records and kernel-check; distinguish conditional mathematical theorem, executed model certificate and measured world admission. |

Acceptance: existing local fixture runner includes the two new modules, 90s cap per owner, progress/rate/ETA. This commit is source-written; no fixture execution, Agda kernel, full-period replay, or physical admission claimed at commit time. Use existing trusted checkpoint/data workflow; expensive dense rational power profiles may require bounded separate execution and refinement. Do not run CI. Next high-alpha cut is authenticated coefficient/trace completion plus exact indexed parity, then the primary power-profile acceptance and nonlinear gain/Hessian witness, not another rank campaign.


## XI. 2026-11-30 — indexed composition and multi-period nonlinear endpoint

Re-read actual full_rhs, source_backreaction, reservoir_return, retarded_face_return, matrix_enclosure, coefficient_partition, local_growth, defect_replay and acceptance at 782fab490e87e5e4ea2f719a121620ffc7b7f53a. Rechecked #1519 (rational period powers), #1521 (paid constitutive work), #1524 (indexed face ownership) and #1555 (signed MHD), plus master full-vector Poynting owner at c67d5d0e51. These remain reusable, not original-device evidence.

- L0: scripts/solar_steelman_history_indexed_derivative.py independently assembles the four exact structural matrices from the shared RHS first variations and compares every sparse entry to the enclosure's structural mode. Explicitly checks zero heat row, signed directed edge ownership, split cancellation and source debit. The checkpoint-dependent comparison is **source-written**, not executed. It depends on the occupied nominal rate S' and source phase/drive identity; exact orbit and Fourier specialization still require same-input proof. Do not confuse structural symbols with authenticated coefficients.
- L1: existing coefficient_partition, local_growth and defect_replay already own additive cell/face coverage, signed slab gains and causal forcing replay. Reuse these; extend their authenticated coverage to the rational trace clock and true period. First-slab receipts are not whole-period proof.
- L4/L5: strict contraction of T^(p+1), not necessarily T, is the primary target. Nonlinear compatible history is not the tangent history subspace: chart the whole history by adding ratio(t,x)-1-R(t)x as a constant correction, with the inverse at output. scripts/solar_steelman_history_multiperiod_tube.py implements this chart and same-horizon linear response/forcing comparison. If q bounds the linear return power, G0,I,D bound its all-time ambient response, initial history-only response and uniform forcing response, and Hratio/Hrhs are actual tube Hessian bounds, reverse solve the strict bootstrap and return Lipschitz margins. The nonlinear tube must cover all intermediate periods and preserve all original positive branches. This avoids incorrectly using a one-period gain with a multi-period contraction bound. Exact nominal orbit required, not an unpaid defect. Current implementation is a conditional arithmetic consumer, not an actual nonlinear witness.
- Next coordinated cut: (1) original exact indexed comparison and nominal Fourier coefficient specialization; (2) complete authenticated phase/trace coverage, exact embedded power profile and same-horizon replay; (3) rowwise Hessian majorants of original force/store ratio, occupied bilinear launch, rotor sine and reservoir sqrt, and chart tube reverse radius with branch guard; (4) compose same-model mathematical endpoint; (5) independently instantiate existing material/Maxwell/source/face/pin and discrimination records, then pinned Agda/Lean kernel acceptance. No mandatory L2/L3 rank/Gram search if primary route succeeds.

Local acceptance runner registers new synthetic fixtures; actual checkpoint comparison has its own --metric --mediator --out CLI. No CI or original checkpoint execution performed. The runner's fixture receipt cannot promote L0–L10. No natural source, apparatus or measured field is inferred from normalized-model arithmetic.


## XII. 2026-11-30 — actual-model Hessian construction and periodic phase lift

scripts/solar_steelman_history_model_tube.py now constructs exact rational rowwise second-derivative majorants of the actual occupied affine leaf, consuming the original metric/material/mediator phasors and directed faces. Equal store halves make their proportional split exactly one half on this leaf. The remaining nonlinearities are the Fourier store reciprocal, force times ratio, material power, active bilinear launch/arrival, rotor/anchor sine and reservoir square root. Heat is excluded only from feedback. Bounds use outward rational magnitudes and require a positive reservoir and all store halves; both active/inactive launch branches are guarded with the all-time mixed ratio radius.

The same module lifts already-certified one-period slab bounds to the upper rational horizon of the true multi-period return. It takes the maximum over all possible overlapping phase slabs at each true-period uncertainty seam, not a rational-period replacement. It then calls existing defect replay and the exact chart bootstrap consumer with the actual-model Hessian bounds and reverse radius. The input linear certificate, local bounds and exact orbit must be independently authenticated to the original same model. A loose bound/refusal is not an instability proof. If global phasor Hessians are pessimistic, reuse phase-local Bernstein balls and signed local gains, preserving the same algebra.

L5 proof geometry is now source-written through model-specific bound construction and composition, not merely a free Hessian assumption; actual radius and whole-period acceptance are unpaid. L0 structural comparison and exact nominal/phase specialization remain separate. L1 complete authenticated coefficient/trace campaign and L4 exact power margin remain the critical computational dependencies. L6–L10 still require the independent original-world calibration/source/discrimination records and formal kernel acceptance. New fixture and checkpoint-dependent consumer have not been executed. No CI.

## XIII. 2026-11-30 — exact nominal harmonic weld and original trace campaign

Reopened full_rhs, reservoir_return, retarded_face_return, autonomous_mediator, history_section, matrix_enclosure, trace_certificate, local_growth, clock, acceptance and power_profile at 4f1cb3dcc8f7. Rechecked #1519 a9e827f40adf8dabab174b92604dc661c60dcd37, #1521 88b53fcb24b68bc37e0834a00a55279306f87018, merged #1524 be26bcef22884f08381d9db7616414c79d59281f and #1555 be212eec07c0475117c8985f08fdd7a21e4907e7; master Poynting owner at c67d5d0e51. Existing authority boundaries unchanged.

- L0: solar_steelman_history_nominal_exact.py reuses the original harmonic state/blocked oscillator construction, exact metric equations, local force/power convolution, all 9 store harmonics per cell and signed face divergence. At the rotating lock ratios are identically one, active launches constant, torque zero, heat zero and source debit equals independently prescribed feed. The exact positive-frequency residual uses the same phase lift as matrix_enclosure.wave; execute on the trusted original checkpoint. Structural indexed equality and all-branch nonlinear tube remain distinct. No natural source inference.
- L1/L4/L5: solar_steelman_history_original_campaign.py consumes the existing raw section block/trace format, checks common rational delay, clock, exact knot grid and complete disjoint column coverage, replays each trace defect, sums block row-error bounds using the existing clock.aggregate, constructs the compatible leaf and exact ratio endpoint, then calls the existing smoothing/power-profile and model-tube consumers. It also constructs complete local growth coverage out to the true period upper bound. Source/checkpoint/trace hashes bind locally generated resumable progress; they are not proof of untrusted external receipts. No integration tolerance is interpreted as a rigorous bound.
- Local bounded slices (90 seconds maximum by SIGALRM; per-slab atomic checkpoints), progress, rate, ETA. The initial exact nominal/indexed/leaf stages and dense power stage are not internally resumable; if any one exceeds the cap, split that owner into index/row partitions before handoff. A timeout or loose bound is not an instability result. This runner consumes existing exported trace blocks; generation of those blocks and original quantitative execution remain separate. No CI. Fixture runner registers both new owners.
- Next: tighten signed growth in the actual weighted/core geometry (first-slab ambient infinity estimate is known pessimistic), avoid global ratio majorants where certified phase-local readback bounds are available, and partition dense power/identity work if necessary. Execute strict return and nonlinear radius only on original accepted carrier; independently retain L6-L10 physical calibration/source/discrimination/kernel gates. Source-written only.

### XIII.a — causal phase-local readback (same cut)

The first-slab receipt records global Fourier ratio majorant about 38052.68 versus first-slab certified row norm about 3.27. Reusing the global worst case on both delayed inputs at every phase throws away the indexed geometry. The original coefficient owner now exposes ratio_operator, which assembles exactly the same ratio rows without the unrelated ambient matrix. Trace defect replay consumes the actual shifted interval's certified ratio norm; negative-time ratio history has gain exactly one. Final knot readback uses its own outward point norm. Local-growth replay checkpoints each phase ratio bound and charges each delayed slab with the maximum over its actual intersecting phase fibres. Public six-column local slab format stays unchanged for existing nonlinear periodic lifting. Uniform global ratio and ratio derivative bounds remain in the final clock/chart fallback: no hidden norm change. The first-slab ambient logarithmic norm (about 7852.65) remains too pessimistic; weighted skew-core coupling and same-norm transfer still need implementation/quantitative acceptance. No contraction claimed or original execution performed.

## XIV. 2026-11-30 — same-carrier energy-core comparison

Reopened original full RHS, boundary_weld.branch, material_metric (144+3 Schur), Whitney-lift mass geometry, exact weighted reverse and core-energy owners. The exact positive Foster source/receiver storage extends the 323D Maxwell/material skew block to a 355D energy block: P=diag(M,N,2H,Ls,Ks,I,I,Lr,Kr,I,4I). The source and receiver diagonal loss terms remain dissipative. The new energy_bridge checks constant-centre symmetric energy derivative is diagonal nonpositive; refuses any unproved core cancellation. Exact block SPD/inverse diagonal uses original Schur factorization for H and rational LDL (or strict diagonal dominance) for other blocks. No dense 355D SPD factorization. Metric inverse checkpoints are trusted local, source/checkpoint-hash-bound.

Internal state norm is max(scale sqrt(x_core^T P x_core), ||x_tail||inf). Certified rational factors up,down map ambient infinity to this norm and back; ratio history is unchanged. Core-to-tail row gains use individual dual coordinate bounds sqrt((P^-1)_ii)/scale. Tail-to-core uses row Bernstein majorants and the absolute energy Gram. Signed tail logarithmic norm and core coupling produce the weighted comparison; full coefficient error is still charged up*down*ea. No unsupported cancellation of coefficient uncertainty. All propagation input defects/jumps/initial state are charged up, delayed readbacks down (prehistory exactly one), and final errors down. Return/clock and nonlinear budget remain in the original ambient-compatible norm, converting only at the complete propagation boundaries. Growth uses actual final-window states and phase ratios rather than global max for return and clock derivative. Nonlinear multi-period replay uses weighted phase slabs and transfers all three gains back before the existing Hessian/branch budget. The campaign supports --norm energy (default) or --norm ambient, with --energy-scale rational, isolated cache identity. These are sufficient bounds, not a strict contraction result. A single weighted slab can still exceed 90s; all original execution and kernel acceptance remain unpaid. Dense power partition and trace-generation partition next.

### XIV.a — bounded embedded powers and endpoint phase readback

The same compatible section A=VMU now has an optional row-partitioned exact-arithmetic dyadic implementation (default in the original campaign). Quantize A to Ar with induced infinity error ae; store integer dyadic row blocks. Each exact integer product and nearest dyadic rounding produces explicit row error. With Pj the rounded approximation and ej the power error, ej <= ||P_(j-1)|| ae + e_(j-1)(||Ar||+ae) + rounding_error. Each c_j charges min(||U Pj|| ||V||, ||U Pj V||) and ||U|| ||V|| ej, with actual compatible endpoint factor. The endpoint R(0) row majorant is computed directly from exact algebraic rows rather than using the global Fourier maximum for section powers and endpoint projection. Raw block/trace hashes, precision, partition, model and sources bind cached rows; no numeric eigenvalues admitted. Exact unrounded profile remains an optional comparison. Leaf and successful tangency are separately cached. Original trace generation still needs a resumable local producer, and individual nominal/indexed/leaf/slab operations can still exceed a bounded slice; no handoff or full acceptance yet. No CI or new executed receipt.

## XV. 2026-11-30 — resumable original causal trace producer

The original section's reduced(m,a), delay readback and DOP853 dense representation are reused; no replacement differential model. New solar_steelman_history_trace_producer.py writes independent causal slabs per column block, resumes only the previous two-delay window, preserves binary64 DOP853 coefficients exactly in the existing block/trace format, and binds checkpoints to model/source hashes, dependency versions, clock/grid/tolerance/column layout. Rational checks enforce every binary64 slab length <= delay. Atomic local writes, exit 75 on incomplete slices, rate/ETA. Complete trace publication is digest-bound; this is a numerical proposal only, not a certificate. Original campaign can generate missing traces (--produce) or consume a pairs manifest (--pairs-file), and incomplete replay also exits 75 rather than success. Defaults one column, four history intervals, half-delay slabs; these are conservative computational choices, not mathematically optimal parameters. Independent trace verifier now decodes only required dense pieces with an indexed bounded cache, not the full symbolic trace on every resume. Final publication still reads/concatenates raw arrays; large data may require streaming storage or smaller column blocks. No original checkpoint execution or kernel acceptance. Next: original exact identity/cell coefficient partition and proof campaign verification.

### XV.a — canonical phase bank, not independent per-column coefficient work

The existing 49-piece coefficient partition is now the default campaign provider. A canonical exact delay-width phase slab is constructed once (global + 48 source-owned cell pieces), atomically cached per piece and assembled with noncancelling errors. Each trace cut includes canonical phase boundaries and both shifted boundaries, so restriction of the same exact polynomial centre to a subinterval preserves its uniform error. Growth, all trace columns, delayed ratio readbacks, and final point readback share these paid coefficients. The global metric inverses are cached as exact rational solves. This removes recomputing complete unrelated coefficient matrices for each adaptive integration substep and column. Direct coefficient construction remains an explicit fallback (separate cache identity). Disk cost may be large; bank stores sparse rational polynomial packets. A single cell or assembly may still exceed a bounded slice, and nominal/indexed and leaf checks still need measured partitioning. No execution claimed.

## XVI. 2026-11-30 — exact identity partition on the original leaf

Nominal harmonic owner caches each of the 48 cell Laurent identities and both occupied frequency checks separately. Indexed derivative independently compares each source-owned structural contribution (global + 48 cells), including its directed edges, with the existing additive matrix owner; disjoint full face coverage is checked. Each contribution also satisfies leaf tangency via K=I-QL, namely K A_k Q=0, K B_k=K C_k=0. Additivity pays assembled tangency. Original leaf constructs direct-sum left inverse using only magnetic image solve; equal-half and rotor coordinates use explicit pivot readbacks. Exact endpoint rows separately cached. These checks precede numeric trace generation. Trusted local hash-bound caches only. A single magnetic inverse or global contribution can exceed a 90-second slice; original execution and kernel acceptance remain unpaid. No CI.

### XVI.a — reverse return and constructive nonlinear radius

Holding the authenticated section profile and errors fixed, the smoothing cap is monotone in g. Exact rational bisection brackets its strict return-norm threshold; report both an admitted lower and refused upper endpoint. The reverse bound is a budget only, not evidence for the true return. For nonlinear completion, choose a positive interior ambient cap from the original global store floors, reservoir and all signed face margins, without trial trajectories. For full-horizon gains G0,I,D and Hessian bound H, take G=4G0 and L=max(1,r0)(I Hratio+D H G^2)+2 Hratio G^2. Choose rho <= min(C/(2G), 1, 1/(max(1,I)Hratio), 1/(4 D H G), (1-q)/(2L)), omitting zero-denominator terms. Replay the original tube gate to verify the constructed radius and all guards. The same-horizon comparison remains conditional on independently paid original identities and strict return. Default campaign attempts the constructive radius automatically after a strict bound; --linear-only explicitly skips it. Persist linear receipt before the nonlinear stage; exit 2 on a completed sufficient-bound refusal, exit 75 on incomplete slice; never classify a loose bound as instability. This is source-written, not executed. Scale selection and quantitative tightening still outstanding.

### XVI.b — fixed whole-period energy scale reverse screen

New scale_screen owner extracts scale-free core-to-tail, signed tail, tail-to-core, delay and coefficient-error majorants once from each canonical phase. For fixed s the comparison mu_s=max(s C, mu_tail+K/s)+U_s D_s ea; delay input gains and ambient transfers are charged at that same scale. The exact rational integrated coarse comparison exponent includes the causal delayed ratio bounds, and the prefactor U_s D_s max(1,r). Rank candidate fixed scales by exponent+ceil(log2(prefactor)), a valid conservative log upper bound. No per-phase metric switching or inferred strict stability. Optional --energy-scale auto selects a candidate before original replay; candidates default to seven rational scales from 1/64 through 64; default campaign remains scale 1. Reuse phase bank and local hash-bound per-phase scalar checkpoints. Actual strict return remains the decision gate; reverse_return reports the allowed norm holding the achieved profile and errors fixed. This screening does not optimize the full nonlinear budget or prove global optimality. No original execution.

## XVII. 2026-11-30 — formal arithmetic endpoint and same-carrier audit

Reopened original master/PR Maxwell vector, finite mesh/face, replenished cap, source-edge, time-indexed, consolidation and YM ordered-product owners. Existing DASHI.Geometry.BanachFixedPoint is an ultrametric axiom interface, NOT the continuous supremum metric of this DDE. Reuse BalabanUniformResidualMajorant.OrderedProduct for explicit transport of an independently proved return-distance estimate, not an unrelated Banach axiom. New SmithFilsingerHistoryReturnBudgetExact.agda defines nonnegative rationals with positive denominators and evaluates the exact smoothing cap from c_0=1, tail profile, final power, g,e,u. StrictReturn and StrictTube require actual reducible Boolean arithmetic equalities for all indicated inequalities, not caller-selected Set tokens. Consolidation imports and exposes that arithmetic gate. Python formal export recomputes exact cap, refuses incomplete nominal/index coverage, binds generated module to endpoint JSON SHA256 (now includes every raw trace/block digest), rounds each nonnegative upper input upward and positive margins downward on a dyadic grid, and emits only strict rounded arithmetic inhabitants. Optional --formal-export <path>/SmithFilsingerHistoryLocalReceipt.agda or standalone export after acceptance; increase --formal-bits if rounded margin refuses. No physical admission, no kernel execution, and no claim that Agda checked the numeric coefficient or DDE semantic assumptions. The remaining L10 analytic leaf is an actual normed continuous history semantics plus interpretation of interval replay, interpolation, phase clock and nonlinear chart as its return-distance inequality. Arithmetic source is not that proof. Existing same-original Maxwell/port/independent source-cap owners remain independent. Corrected chained rectangular shape comparison in weighted reverse owner and avoid restricting unused matrices in phase-bank ratio readback. Full source integration and runtime acceptance remain to execute.

## XVIII. 2026-12-01 — semantic smoothing induction and known locked centre

Master prior-art re-audit: BalabanClayGate4QuantitativeImplicitFunctionCommonExact and BalabanClayGate4QuantitativeContractionBallConstructionExact supply genuine metric triangle, invariant ball and fixed-point uniqueness (not ultrametric); AbelBishopAnalyticNewtonContractionExact supplies an analogous same-map, exact-centre constructive pattern. New SmithFilsingerHistorySmoothingSemanticsExact uses these owners and proves by induction E_(j+1) <= g E_j + (e+u)c_j g on one selected carrier, comparing T^(j+1)x to A^j P T x. The first exact T acts on arbitrary compatible continuous x; only its output is interpolated. The finite power bound, triangle and monotone distributive scalar laws yield the recursive whole-return factor E_j+c_j g. Exact centre uniqueness delegates to the existing invariant-ball theorem, avoiding an unnecessary fixed-point existence assumption for an already locked orbit. Consolidation imports the source. This is a conditional analytic algebra proof, NOT a formal method-of-steps existence/uniqueness or interval-to-supremum theorem: remaining leaves are original normed continuous carrier construction, rigorous local DDE flow/defect and delayed readback, clock and interpolation estimates, recursive-to-closed arithmetic interpretation, and nonlinear chart pairwise remainder/invariance on the same map. No kernel execution.

### XVIII.a — restart and phase-storage cost audit

Canonical bank now stores the time-independent reciprocal Maxwell/material/Foster and anchor contribution once, separate from the four time-varying drive entries and cell-owned phase contributions. Static+varying centres add exactly; errors add without cancellation. The canonical per-phase cache no longer duplicates the global static operator. Original direct assembly defaults remain unchanged. Exact metric inverse solves are persistently column-partitioned (8 columns, original Whitney DomainMatrix solve), each checked against the original right hand side before caching; matrix content digest and local source/model key prevent accidental reuse on a different carrier. Completed traces return before rescanning old slab files; trusted-local SHA256 memo binds to resolved path/device/inode/size/mtime/ctime, rehashes changed files, and is explicitly NOT adversarial file attestation. Campaign uses those same digests in trace identities. Old caches are source-key-incompatible by design. Remaining runtime risks: large single exact solve, phase assembly, trace defect and full final publication; no performance measurement or 90s liveness claim until local execution. No kernel run.

## XIX. 2026-12-01 — upstream priority reset (user direction)

Controlling coarse source-access roadmap is [SolarEarthCoarseSourceAccessMaxCut20261201.md](SolarEarthCoarseSourceAccessMaxCut20261201.md). Add orbital distance/orientation, spin and relative plasma-motion EM coupling as distinct source hypotheses with mechanical energy/backreaction and null controls. First maximize/ bound the original upper-boundary-to-load fraction over full complex multiport access and polarization, then actual coupled environmental domains, finite aperture/return resources, absolute watts and net costs. The 2.21% grid result is not a steelmanned ceiling. Frequency conversion/lensing and 599D history stability remain downstream optional candidates, not prerequisites. New coarse owner reuses exact real multiport geometry and original planar solver; no execution or physical admission.
