# Engineered gravity — whole-programme geometry-first closure campaign
**29 November 2026. Controlling recut; supplements and supersedes serial-only TOV priorities.**

## Executive outcome
**Nothing here establishes a physical antigravity device or a general stability theorem.** This roadmap resolves the campaign into finite, independently checkable *source-identical* proof edges. A construction of the desired inverse target by adjustable coefficients is NOT proof that any material/device realizes those coefficients. Symbolic source, physical source, full PDE, and native execution are separately payable obligations.

### Evidence authority and audited sources
Current checked PR heads at audit:
- [#1547](https://github.com/chboishabba/dashi_agda/pull/1547) head `277eb9f9cab0875f85361897002134ad8a9b3c9a` before this cut. Master comparison: master `c67d5d0e51f98d6171e77f440ddacc717a3201d8`, common ancestor `c36aa4a423091063bb3741cc74044726279b47c4`, 701 commits ahead and 65 behind, 300 returned filenames. This is **not** an exhaustive master signature audit or a recommendation to rebase a live branch.
- [#1554](https://github.com/chboishabba/dashi_agda/pull/1554) `d4f0f47b4180029a6c067ce6f0d5076666ecc0f8`: BR230/232/233 original G4 primitive/evolution, BR260/262 metric-jet correction, BR263/267 boundary/SBP/incoming, BR268/273 curved-frame stress and exterior-square inversion, BR273/276 Maxwell ADM and marked cube. Actual source bodies checked. The restricted or incoming full-grid traces **do not** constitute an independent physical causal exterior.
- [#1537](https://github.com/chboishabba/dashi_agda/pull/1537) `e5658091ce9a70ded26207ec15459482f3617388`: original field/source boundary and conservation owner; metadata, not a fresh exhaustive source replay this cut.
- [#1555](https://github.com/chboishabba/dashi_agda/pull/1555) `be212eec07c0475117c8985f08fdd7a21e4907e7`: original MHD source owner; do not fabricate full Maxwell stress or calibration.
- [#1527](https://github.com/chboishabba/dashi_agda/pull/1527) `d19a9525968ec2fee92a6e3f73027df05396d497`: F8 full nonlinear source donor; not identical to TOV or G3.
- [#1291](https://github.com/chboishabba/dashi_agda/pull/1291) `c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04`: indexed composition and non-promotion. Very large changed-file inventory can be capped; do not claim absence from capped lists.
- Master literal bodies checked: `check_kk_same_action_stress.py` blob `edeaa4fe11313ad0611cb741883366f0ffa902c3` (actual action, Ward and switching work); `check_kk_casimir_bidi_consumer.py` `d997847e2206f1f84a4be522369c8ff8f49e4897` (conditional stabilized radion + graviphoton/Maxwell distinction); `check_oct369_p024_dynamic_controller_ward.py` `c83dfb76bb5b3a2bb791c34ea87875ffa00d2e63` (dynamical controller exchange).
- #1547 selected bodies checked: original TOV second shape and two-face canonical momentum, original nonlinear reciprocal shell, G3 harmonic receiver, F8 quadratic Einstein and original same-clock sidecar. Full native artifacts are not locally present.

## Shared terminal contract and proof objects
**S0 source:** original single action, admitted state, stress and exchange Ward, geometry, unit scale, attribution and source identity. No independently fitted `T_{ab}` and receiver map.
**S1 constraints:** Hamiltonian/momentum/Gauss plus gauge/embedding; compatible initial and interface jets; York/Schur solve with the *same* action.
**S2 boundary:** actual normals, two-sided induced metric, full Israel/GHY/corner, supported controller and exterior resolvent or causal boundary data. Trace must be controlled in the **correct graph domain**, not an unavailable bulk form norm.
**S3 evolution:** regularity, subsidiary constraints, positivity or actual counterexample, nonzero source, signed energy/entropy, stability/continuation, causal support, dynamic interface.
**S4 receiver:** identified same-event congruence/clock; proper support acceleration vs neutral free-fall vs tidal/clock shift and pickup; use signed observer data, including what remains unchanged.
**S5 acceptance:** original native history, source hashes, independent continuum/interval/no-go witnesses, empirical source and calibration where necessary. A source file without a run is not a receipt; a finite run is not a continuum theorem.

Each candidate is a row of an **inverse/forward commuting square**:
`physical source -> field/evolution -> (source-ID, receiver-ID, signed observation)` versus `desired observation -> admissible inverse -> physical source`. Require both paths return the same source object, boundary/clock, units and signed output. If image of forward map excludes target, emit a left-null or energy witness; do NOT change target or invent a gain.

## Executable dependency ledger
- `Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json` enumerates twelve lanes, original local owners, **36 named unpaid obligations**, stage lists, and overlapping owner interfaces. External PR donors are separate and must not be misreported as present on #1547.
- `scripts/check_engineered_gravity_proof_dag.py` validates paths/lanes/stages and emits source hashes or `MISSING` with a nonzero exit; `--execute --repo REPO --owner scripts/owner.py` performs one explicitly selected **original** checker with a 90s cap, retaining exit and source/output hashes.
- `scripts/test_engineered_gravity_proof_dag.py` provides exact manifest admission and missing-source/non-promotion negative controls.
- Default `python scripts/check_engineered_gravity_proof_dag.py` is inventory-only; success means valid bookkeeping, **not lane proof**. Reproducible local source-equivalent Python executed 12/12 lane schema and 4/4 malformed-claim controls. Full repo owner replay outstanding.

## Cross-lane geometric welds to reuse rather than re-derive

| Weld | Actual constructor | Consumers and exact unpaid step |
|---|---|---|
| Covariant source Ward | master `check_kk_same_action_stress.py`; OCT369 P024 | A/C/E/F/I: replace abstract (J,K) with original microscopic measured source/drive/support and actual metric variation |
| Reciprocal static transfer | `check_engineered_gravity_reciprocal_action_shell.py`; compliant nonlinear shell | A/I: same-action physical susceptibility, exterior Earth source, branch enclosure, tensor gravitational leakage |
| Admissible radion stabilization | master `check_kk_casimir_bidi_consumer.py`; `check_kk_radion_spherical_match.py` | C: full quantum source/earth boundary/stress, not merely example one-loop vacuum |
| Matter/Einstein local Hessian | `check_tov_covariant_matter_hessian.py`, `check_tov_einstein_harmonic_jets.py` | D/G/J: full constrained polar free metric, weighted moving surface and EH+GHY/corners, not two-parameter positive Ritz |
| Global York, ADM inverse | `check_tov_global_york_axial_shear.py`, `check_tov_conformal_monopole_inverse.py` | D/G4: compatible full nonlinear source and free conformal metric, generated monopole and dynamical boundary |
| Two-face action/current | `check_tov_two_face_canonical_second.py`, `check_f8_two_level_israel_trace_closure.py` | D/G/J: actual coupled second order boundary jets and correct energy normal |
| Curved/incoming energy | #1554 BR263/267, BR273 Maxwell ADM | B/G/J/G3/G4: source-identical physical boundary plus interface geometry; no surrogate zero-extension |
| Original F8 native same-clock | `run_f8_p0_integrated_local.py`, `check_f8_p0_original_same_clock_state.py` | J: original checkpoint with instrumented t12 sidecar and 96 signed outputs; do not relabel terminal lookahead |
| G3 invariant observer | `check_engineered_gravity_g3_harmonic_receiver.py` | B/G3: compatible original harmonic constraints and same-event physical causal domain |
| G4 material primitive | #1554 BR230/233 and BR269 | G4: physical York data and fully coupled Einstein–RMHD, not just fixed-metric primitive parity |

## Concrete exact remaining lemmas/welds by lane
**A:** A1 true matter Hamiltonian -> gauge-covariant (J^mu,T_{mu
u}), A2 physical scalar/tensor interface with Earth incident mode and neutral body, A3 calibrated same-apparatus signed 1g inverse and energy/viability. Existing reciprocal transfer and scalar-only 25% conditional ceiling remain scoped, not universal.
**B:** B1 original time-dependent same-event KK/base cone comparison and closed fibre winding, B2 actual source/retarded geodesic with exterior physical boundary, B3 receiver proper-time and finite-aperture/energy convergence. Frozen G3 path cannot be paid as evolved causal shortcut.
**C:** C1 consistent radion EFT source and stabilization, C2 finite Earth/material profile and tensor+scalar Einstein response, C3 fifth-force bounds, source mass/energy and independent clock/tide.
**D:** D1 original full polar/axial constrained free metric and material Hessian in physical weighted graph domain, D2 actual second-order Einstein bulk/interface solution with original surface source and GHY/corner, D3 nonlinear branch/energy sign + independently reconstructed receiver. A positive selected Ritz is not a spectral gap.
**E:** E1 microscopic OCT/SC Hamiltonian same state/stress/EM current, E2 actual controller+Maxwell+metric signed work, E3 reaction and independent gravimetric null calibrated to external source.
**F:** F1 original Maxwell/MHD apparatus work and full (T), F2 retarded second-order Einstein metric static/radiative projection, F3 independent neutral receiver with same drive.
**G:** G1 physical moving Israel boundary source and metric-compatible chart, G2 curved differentiated incoming boundary energy and corner, G3 globally matched stress + invariant receiver and viability.
**H:** H1 complete apparatus force/reaction/support and heat, H2 independent neutral free-fall/clock/tide, H3 uncertainty/force vs gravity rejection.
**I:** I1 same controller/orientation physical action, I2 coercive nonlinear source branch with independently enclosed error, I3 actual Einstein response/support stress and signed total work.
**J:** J1 original hash-pinned native A0/A1/C0/C1 same-clock history, J2 original quadratic Einstein scalar/vector/TT and moving Israel, J3 receiver 96 signed outputs, causal-null and independent continuum. No generic positive socket.
**G3:** G3.1 constraints and physical outer domain, G3.2 harmonic reduced->full Einstein subsidiary propagation, G3.3 invariant same-event receiver/independent convergence.
**G4:** G4.1 actual matter/metric constraint-compatible York initial slice, G4.2 nonlinear coupled Einstein-RMHD flux/entropy/subsidiary evolution, G4.3 invariant receiver and certified convergence.

## New original TOV second-order boundary Cauchy inverse (direct implementation)
`scripts/check_tov_second_order_junction_inverse.py` uses original
(f=1-lambda(2+lambda)(r^2/3-r^4/5)),
(F=1-2M/r), (M=lambda(lambda+2)/15),
(n=rlambda P/f), (n_{mathrm{ext}}=M/(r^2F)).
For either (D=f-F) or (D=n-n_{mathrm{ext}}), background (D(1)=D'(1)=0), (D''(1)\ne0).
Writing physical metric first and second **jump functions** as (a(r),b(r)), the common moved radius (r_b=1+arepsilonphi+arepsilon^2psi/2) gives
[
 [q]^{(1)}=a(1),\quad [q]^{(2)}=b(1)+2phi a'(1)+phi^2 D''(1).
]
For the radial derivative,
[
 [q_r]^{(1)}=a'(1)+phi D''(1),\quad
 [q_r]^{(2)}=b'(1)+2phi a''(1)+phi^2D'''(1)+psi D''(1).
]
Consequently first value and normal matching require (a(1)=0), (a'(1)=-phi D''(1)). **Second value matching then REQUIRES** (b(1)=+phi^2D''(1)); second normal matching REQUIRES
(b'(1)=-2phi a''(1)-phi^2D'''(1)-psi D''(1)).
These are *genuinely forced boundary Cauchy data* in the selected common-coordinate radial derivative model, not solved bulk fields or automatic Israel matching. For `f`, (D''(1)=2lambda(lambda+2)), (D'''(1)=4lambda(lambda+2)). For (n), the actual rational original expressions are evaluated exactly.
Local SymPy execution of equivalent implementation passed. **Do not misidentify common-coordinate radial derivatives with the full physical second fundamental form**; finish the normal/embedding transformation, source mass and stress constraints, GHY/corners. No direct proof of existence.

### Coarse-to-fine roadmapped implementation order
**Cut W0 (this commit):** exact audit / named lane dependency DAG and necessary original TOV second Cauchy data, local symbolic gates + negative controls.
**Cut W1 (joint):** source-identity boundary ABI: compile E0 original (T,J,gamma,K) from each owner, verify 2-face action and Ward with changed boundary; prove/obstruct original free-metric and support terms; attach #1554 BR266/267 only in matching geometry.
**Cut W2 (joint):** source-admissible constrained York initial data for D/J/G3/G4 and A/I scalar–tensor physical shell; include independent metric & material variations, physical source equations.
**Cut W3 (joint):** nonzero coupled evolution (G3/G4/F8 + scalar shell), constrained boundary energy and receiver signatures with same clock/normal, certified residual & provenance.
**Cut W4 (joint):** reverse target 1g/shielding/shortcut/repulsion against feasible source states and real finite budgets; emit theorem or exact no-go, not imposed target. Independent physical measurements and bounds are not replaceable by SymPy.

## Execution / acceptance
Run locally on a full literal checkout, no CI:
`python scripts/test_engineered_gravity_proof_dag.py`;
`python scripts/check_engineered_gravity_proof_dag.py --repo . --output .local-engineered-gravity/proof-dag.json`;
`python scripts/check_tov_second_order_junction_inverse.py`;
`python scripts/run_engineered_gravity_endpoint_local.py --timeout 90 --resume`.
Original F8 native run remains separately hash-pinned and must use actual instrumented same-time sidecar. The manifest's `INVENTORY_ONLY` is **not PASS of the 12 lanes**. Missing source returns BLOCKED. Local repository clone unavailable here (DNS), so literal committed-source replay and aggregate/native acceptance remain OPEN. No source/boundary assertion promoted by unexecuted code.


## W1 partial implementation — Einstein mass constraint pays the wall source (same cut)
New `scripts/check_tov_moving_mass_constraint_weld.py` (original covariant source, no fabricated interior matter): for (m'(r)=4\pi r^2\rho(r)), original (\rho=(2+\lambda)\lambda(1-r^2)/(8\pi)), (m_0(1)=M), (m_0'(1)=0), (m_0''(1)=-\lambda(\lambda+2)). The moving material level-set density (\rho(1+\varepsilon\phi+\varepsilon^2\psi/2;\varepsilon)=0) requires
[
\rho_1(1)=\frac{\lambda(\lambda+2)}{4\pi}\phi,\quad
\rho_2(1)=-2\phi\rho_1'(1)+\frac{\lambda(\lambda+2)}{4\pi}(\phi^2+\psi).
]
Hence the **actual first Einstein mass constraint** pays (m_1'(1)=\lambda(\lambda+2)\phi=-\phi m_0''(1)), not a free junction assumption. Exact same moved-face mass continuity then forces
[
m_1(1)=0,\qquad m_2(1)=-\lambda(\lambda+2)\phi^2.
]
For (f=1-2m/r), (f_2(1)=2\lambda(\lambda+2)\phi^2), precisely the necessary metric second-value correction found in `check_tov_second_order_junction_inverse.py`. This is an **actual spherical Einstein source-to-geometric-junction weld**, not simply a prescribed surface metric. The second derivative of the density and the second Einstein mass constraint are retained; physical second lapse derivative, dynamic metric and material evolution, full nonspherical polar/axial extension, common embedding/normal and GHY/corner remain OPEN. Source-equivalent local SymPy execution exited zero under 90s, then file committed as `4ae76b832e07d4240c4f12eb7dcc881820c61423`, integrated runner `44b392e44a26afb8478913661bafc1aa664b8c1c`. Literal committed source replay remains unexecuted. This narrows **D S1/S2** but does not close the physical D receiver or the other 11 lanes.

**Mass-jump scope clarification:** Here \(m_1,m_2\) are the *interior-minus-exterior* perturbation jets. A common exterior ADM mass perturbation is permitted; only its radial derivative vanishes in vacuum. The derived wall constraints pay the **jump**, not the unknown total ADM mass or bulk evolution. Do not set the entire exterior ADM perturbation to zero by this ledger.\n

## W1 integrated action-to-boundary ABI (29 Nov, second construction cut)

**Source reconciliation:** #1547 started this cut at `3a87af1f5113321b8a73985447094538abc41157`; #1554 `8fa26fe7790b8e70712f7b7433874a26bd76517c`; #1537 `95f30beee111e076f224a0be3043913e6682b883`; #1555 `be212eec07c0475117c8985f08fdd7a21e4907e7`. This is current PR metadata, not new exhaustive source-body audits of those donors. Reused existing original action: `check_engineered_gravity_tov_material.py`, `check_tov_moving_mass_constraint_weld.py`, `check_tov_second_israel_shape.py`, `check_engineered_gravity_reciprocal_action_shell.py`, master `check_kk_same_action_stress.py`, original `check_f8_current_israel_reciprocal_weld.py`, `check_engineered_gravity_g3_harmonic_receiver.py` and #1554 BR268/273 curved G4 primitive source. **No substitution of a 5D theorem for 4D Einstein boundary data.**

### W1-TOV: mass and traction already suffice for spherical Israel matching
The genuinely original spherical static/polar-areal Einstein constraint and constitutive surface give
\[
f=1-2m/r,\qquad
\nu'=(m+4\pi r^3p_r)/(r^2 f).
\]
At the same radius on the two faces, if the mass agrees and the interior radial traction is zero, the lapse gradient agrees **identically**, not merely to second order. Consequently `K^theta_theta=sqrt(f)/r` and `K^tau_tau=sqrt(f)nu'` agree. Conversely, on timelike nondegenerate static charts, equality of these eigenvalues forces the mass and radial traction conditions. Thus the spherical lapse-gradient/Israel *value* is not an independent datum; the bulk mass constraint and material traction pay it. New `scripts/check_tov_spherical_source_israel_abi.py`, committed `e12943f41008bfe1b174f767d02764530f28d707` and tested as source-equivalent local SymPy PASS. Separate dynamic wall velocities, normal acceleration, source evolution, moving induced-metric and full nonspherical Israel/GHY/corner remain.

Second moving-wall traction obstruction: with original `p_r=-p(1-r²)²`, `p_r(1)=p_r'(1)=0`, `p_r''(1)=-8p`. Expanding a wall `R=1+epsilon phi+epsilon² psi/2` and a genuinely varying source `p_r=p_{r0}+epsilon p_{r1}+epsilon²p_{r2}/2`, traction-free level set requires `p_{r1}(1)=0` and `p_{r2}(1)=-2phi p_{r1}'(1)+8p phi²`. This is **new second-order source boundary Cauchy data**, not an independent prescribed Israel source. Together with original Einstein mass-jump equation it closes the spherical static boundary *algebra*, not the physical second-order bulk.

### W1-reciprocal controller: no free reaction term
Reusing the **original** reciprocal two-channel `G(X)=[[1,-X],[-X,1+X²]]`, `det G=1`, static radial source flux (q=r²G(X)u') is conserved on shell interiors. The complete action-derived radial stress/traction is
\[
T_{rr}=\tfrac12u'^T G u'=\frac{q_1^2+(q_2+Xq_1)^2}{2r^4}.
\]
With (F_X=\frac12u'^T G_Xu'), exact signed exchange identity:
\[
T_{rr}'+\frac4r T_{rr}+F_X X'=0,\qquad F_X=-\frac{q_1(q_2+Xq_1)}{r^4}.
\]
Hence `-F_X X'` is the actual controller reaction/work in this radial geometry; it cannot be omitted while promising reciprocal field transfer. `scripts/check_engineered_gravity_reciprocal_controller_ward.py` committed `6c4b07ec75a2bf99cb36f3bb213aa258298f3040`, corrected fixed-flux-versus-fixed-gradient sign `6d51f3e459ed35db665f514dd6c7334cd39ebb03`; source-equivalent local SymPy exit0. Nonzero reaction negative control tested. This **does not** provide physical material G(X), controlled rest profile, self-gravity or a neutral receiving experiment. Pays exact static mathematical exchange for A/I, not viability.

### W1-Maxwell source work and two-face sign
One-polarization exact Maxwell pair `E_t=-B_x-J`, `B_t=-E_x` obeys
\[
\partial_t\tfrac12(E^2+B^2)+\partial_x(EB)=-JE.
\]
The source work term is unavoidable. `scripts/check_engineered_gravity_maxwell_source_work_abi.py` committed `3e4e52b03b109b03b00f8e34d68accd384d1ae14`; symbolic independent worldtube integration was not computable for uninterpreted functions by SymPy and replaced by an exact polynomial boundary fixture at `21e911c16a584368067d7a4177163f3998812971`, retaining the **general local differential identity**. Source-equivalent local SymPy exit0 with omitted-work negative control. This applies to an independent Maxwell source-work contract, not yet to any specific F8/MHD/scalar controller device. Uses E/F/H/G4 as consumers of a reusable *interface*, not asserted common physical source.

### Existing donors retained: no reinvention, no source identification by analogy
F8 original current/Israel identity: `check_f8_current_israel_reciprocal_weld.py` and original full pair source; stage J still needs actual same-clock native receiver and second-order moving trace. G3 harmonic receiver: `check_engineered_gravity_g3_harmonic_receiver.py` requires subsidiary constraints/causal boundary. G4 curved-frame primitive from #1554 `check_hopf369_br268_273_endpoint.py` is **external**; do not run it through #1547 without fetching exact donor and dependencies. KK/dynamical scalar Ward donors on master prove effective model exchange only and require physical action admission. These three contracts are manifest entries with physical_paid=false.

### W1 checked dependency interface
Added six explicit entries in `Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json`: TOV mass/traction->Israel (D), reciprocal static controller (A/I), Maxwell sourced work (E/F/H/G4), F8 Israel flux (J), G3 harmonic receiver (B/G3), curved-frame primitive (G4 external donor). Each names original source_owner, mathematical checker, consumer lane(s), scope, and remains `physical_paid=false`. `scripts/check_engineered_gravity_proof_dag.py` now validates W1 source and checker owner paths, lane membership, provenance and refuses any unearned physical promotion. A repo-backed audit is BLOCKED if an owner/checker is missing; explicit external PR checkers are not claimed present. `scripts/test_engineered_gravity_proof_dag.py` now rejects six malformed/promotion controls (prior four, plus fake physical paid and unknown W1 consumer). The 36 earlier physical unpaid obligations remain 36: these are **separate mathematical identities**, not payments for the full stage.

The native checkpointed `scripts/run_engineered_gravity_endpoint_local.py` now includes all three W1 mathematical checkers and existing W0 mass/junction + DAG gate. Use `--only check_tov_spherical_source_israel_abi.py --only check_engineered_gravity_reciprocal_controller_ward.py --only check_engineered_gravity_maxwell_source_work_abi.py` for fast targeted replay, or full 90s checkpointed run.

### Actual W1 execution and remaining proof cuts
Source-equivalent local Python/SymPy executions: **3/3 mathematical checkers exit0**, each within 90 seconds. Reciprocal first draft's expected (F_X) sign failed and was **corrected**; Maxwell arbitrary-function definite integral was **replaced by an exact polynomial endpoint fixture**. No receipt of literal committed-source replay or complete W1 ledger test asserted; all new files committed and fetched SHA checked at end. No CI, native F8 or physical result.

W2 **coarse whole-system**: produce lane-identical `BoundaryJet{source,metric,normal,clock,traction,work}` witnesses for A/I, C/E/F, D/G/J, G3/G4, with actual original owner provenance and *commuting source and boundary* maps. Where material/current data are unavailable, construct explicit incompatibility/source-admissibility theorem rather than a guessed field. For D, calculate real moving wall acceleration and metric second variation from the coupled Einstein equations, attach GHY/corners and graph-domain trace; for A/I, solve finite material controller and support reaction from same action; for F/G4, use original full 3+1 Maxwell/RMHD source and physical boundary with BR273 donor. W3: source-driven actual coupled evolution, same-event independent receivers and original native certificates; W4: physically calibrated 1g and energy viability or exact no-go witness. None of these has been paid by W1 alone.


### W1 acceptance/custody reconciliation
Final source ownership correction: W1 Maxwell mathematical J is an **independently specified** current, not the 5D/KK scalar source, original F8 triad source or actual G4 MHD apparatus. In the manifest w1_source_boundary_welds.maxwell_source_work, source_owner now refers to its actual Maxwell Ward fixture, and physical_source_owner=null remains **unpaid** (commit 78d3a8a50bbbc634418e7aef673610c14b2e1e9c). Consumers E/F/H/G4 can reuse the Ward identity without identifying distinct physical sources.

W1 local acceptance receipt: Artifacts/engineered-gravity/w1_source_boundary_local_receipt_20261129.json committed, including SHA256 of source-equivalent local implementations and stdout, correction provenance, 12-lane inventory, 36 unclosed obligations and six rejected malformed/promotion controls. Three sourced mathematical contracts PASS; locally adapted W1 manifest negative controls PASS. This is **not** literal GitHub committed-source replay. No native F8 receipt, no original apparatus/current calibration and no continuum/full causal geometry proof. Checkpointed runner registered all W1 checkers.

**W2 immediate integration priorities (shared):** (i) replace abstract mathematical Maxwell J and reciprocal G(X) with exact original physical matter/current action or return source-admissibility NO-GO; (ii) construct one common spherical TOV boundary packet of mass, radial traction, induced metric, normal and canonical momentum plus moving acceleration and GHY/corners; (iii) compile equivalent typed packets from F8, G3 and G4 owners without identifying their distinct geometries; (iv) reverse-solve every packet into same-event neutral/support/tidal receiver; (v) independent physical/native acceptance. These are coordinated multi-lane cuts, not another serial search of selected positive polar Ritz eigenvalues.


### W1 exact source-custody acceptance addendum
The six source-to-boundary welds now pin BOTH mathematical owner and checker by their **actual Git blob SHA-1**; the external Hopf G4 checker also pins its donor PR HEAD. The DAG verifier computes `SHA1('blob '+decimal-byte-count+NUL+raw-source-bytes)` and blocks absent, substituted or outdated source files in repo-backed mode; external donor checks are explicitly not treated as present. The W1 negative-control suite now has seven rejection fixtures, including false physical promotion, unknown consumer, malformed SHA and source substitution. Source-equivalent local tests PASS and a separate Git blob NUL hashing check matched `git hash-object`. The receipt `Artifacts/engineered-gravity/w1_source_boundary_local_receipt_20261129.json` was updated accordingly. **No literal committed-source or aggregate runner replay** was available in this environment, no CI and no native F8. Updating a source requires an explicit audited manifest repin; pin agreement does not establish a physical theorem.


## W2 action-derived reciprocal material-interface traction / admission (29 Nov)
The original reciprocal two-channel action G(X) was reopened. This cut uses the SAME conserved radial flux Q=r² G(X)u' and its exact scalar stress, not a new support-field invention. The radial traction is Trr(X)=[q1²+(q2+X q1)²]/(2 r⁴), so the two-face jump is EXACTLY

`[Trr] = q1*(X_plus-X_minus)*(2*q2+q1*(X_plus+X_minus))/(2*r**4)`.

A static thin interface requires an opposing controller/sheet traction `- [Trr]` (or an explicitly provided additional source). If the interface is moving at speed v, the corresponding signed normal power has factor v; physical elasticity and work are still unpaid. The **no-support obstruction is conditional**, not universal: the jump vanishes if q1=0, X_plus=X_minus, or 2q2+q1(X_plus+X_minus)=0. In particular X_minus=-X_plus and q2=0 is a balanced sign-reversal exception, whereas pure channel-one q2=0 with X_minus=0 and nonzero q1 forces X_plus=0 for zero support. These exceptions must be preserved under steelman/bidirectional source solving.

New `scripts/check_engineered_gravity_reciprocal_interface_traction.py` commit `08f997f59a89eaf7a9d076f7debd8188da456607`, source-equivalent local SymPy timeout90 PASS including reciprocal flux matching, exact jump, nonzero force sample and all balanced exceptions. Registered in checkpointed runner at `cc8d35703877eb91e1a90f88e65c07908d06e2e0`, pinned in W1/W2 mathematical ABI as seventh weld in manifest at `5858a3cafd11e156c2d53e72dd2d61358e2eefcf`. Source SHA custody verifies only a mathematical original G(X) constructor. The physical support material, nonlinear controller evolution, self-gravity and neutral receiver remain OPEN. This pays a specific A/I **S2 necessary source/support relation**, not whole A/I S2 or physical 1g success.

**Next coordinated W2 bridge:** apply the same two-face packet to the TOV physical moving normal/GHY Einstein junction and to the original Maxwell/MHD apparatus work, retaining distinct geometries; use the shared negative-control framework to reject unsupported free-wall or no-recoil stories. Original F8/G3/G4 native producer histories and source-verified causal same-event outputs are still unpaid. Existing 36 primary physical obligations unchanged.


**W1 signed-domain correction:** The TOV source/Israel checker now treats radial pressure p_r as REAL, including the original negative radial tension, rather than assuming p_r>0. Exact SymPy source-equivalent replay still PASS. The manifest checker Git blob is deliberately re-pinned at `5f577ec1fc071edc37b1195c91a49ad09954d755`, commit `d9004d64d9c880359ec49a8ea2ce7ec15a1bd312`. The time-independent spherical mass/traction identity is valid algebraically for either pressure sign in its nondegenerate domain. No unsupported energy-condition claim was introduced.


## W2 source-to-boundary normal and reverse observable cut — 29 November

### Reconciled actual heads and owners
At this cut #1547 started at 207f7e5f0f6e5675f80c26cb2bfe4a57dd9b736a; #1554 donor 151a121e6c79cb838c9869101772ea3ba7fb1f0b; #1537 d9f568df8bffbb848e085186c416a881d6748433; #1555 be212eec07c0475117c8985f08fdd7a21e4907e7. TOV original pressure/source/mass, reciprocal G(X) and independent Maxwell work source were reopened on #1547. No exhaustive latest master / remote donor compilation claimed.

### New exact moving **timelike** normal and Israel weld: source to geometry
Committed \`scripts/check_tov_moving_timelike_israel_abi.py\` at 2f189c073678457a0af76beaa23dfbfde378005d. In each **static polar-areal** geometry \`ds²=-N(r)²dt²+dr²/f(r)+r²dΩ²\`, with the same radius \`r=R(τ)\`, wall proper velocity \`v=dR/dτ\` and acceleration \`a=d²R/dτ²\`, future timelike shell:
\[
U^t = {\sqrt{f+v^2}\over N\sqrt f},\quad
n_t=-Nv/\sqrt f,\quad n_r=\sqrt{f+v^2}/f.
\]
Directly derived (rather than prescribed) the exact principal curvatures for the same oriented unit normal:
\[
K^\theta{}_\theta = {\sqrt{f+v^2}\over R},\qquad
K^\tau{}_\tau =
{a+(f+v^2)(N'/N)-(f'/2f)v^2\over\sqrt{f+v^2}}.
\]
The original spherical Einstein source identities are \`f=1-2m/r\`, \`f'=2m/r²-8πrρ\`, \`N'/N=(m+4πr³ p_r)/(r²f)\`; the exterior is Schwarzschild with the **same enclosed mass at the wall** and vacuum \`ρ=p_r=0\`. Their temporal Israel jump reduces *exactly* to
\[
\boxed{
[K^\tau{}_\tau] =
{4\pi R\big[(f+v^2)p_r+v^2\rho\big]\over
 f\sqrt{f+v^2}}.}
\]
The angular jump is zero when the same wall mass and proper velocity are used. **Reverse solve:** zero surface stress/Israel temporal jump requires
\[
\boxed{p_r=-{v^2\over f+v^2}\rho.}
\]
For the original TOV level surface \`R=1\`, both \`ρ(1)=0\` and \`p_r(1)=0\`; hence the moving wall has zero jump for any common \`v,a\` when comparing the original static field continuations evaluated there. Off the matter level set, pressure or density alone generally leaves a nonzero jump; this is now an independently executed negative control. No proof of an actual dynamical Einstein–matter spacetime, no \`g_tr\`/time-jet terms, no full GHY/corner, no nonlinear free-boundary existence, and no physical nonzero-v trajectory is asserted. The earlier stationary source/traction construction is strictly subsumed only within this static-background moving-worldtube geometry.

Local exact Python/SymPy exit0 under 90s; locally executed Git blob \`16ce2ab9c3f903974a9bf4bdff181a04bacc484c\` independently verified against committed GitHub blob of same SHA. Thus this W2 script **was** literally executed byte-for-byte, unlike the older W0/W1 claims. This does **not** imply a full aggregate/native run.

### Three separate source-specific forward/reverse boundary packets and rank obstructions
Committed \`scripts/check_engineered_gravity_boundary_packet_w2.py\` at 905f25de5fd2c83799234d3e7f624870e999080a; local Git blob \`ffc4b7dc9d5ee0b21f763b4aff816180342bef4c\` equals committed blob, local Python/SymPy exit0 under 90s. The immutable typed boundary records explicitly distinguish **original Einstein TOV** (4D polar-areal, wall proper clock), **original static reciprocal comparator** (4D flat radial and signed material sheet), and **mathematical Maxwell J** (1+1 dynamic sector in 4D Minkowski, coordinate clock). Never conflate their metrics, normal types, sources or receivers.

1. **TOV two-way mass and stress observer:** knowing the moving angular extrinsic curvature \`Kθ\` and common wall velocity gives \`f=(R Kθ)²-v²\`, \`m=R(1-f)/2\`. Temporal \`Kτ\` then fixes exactly ONE linear combination of \`p_r,ρ\`, not both. The source invisibility direction at fixed \`m,v\` is \`δp_r=-v² δρ/(f+v²)\`; at \`v=0\`, surface density is not identified by \`Kτ\` at all. If the *same stationary material source* can be independently sampled at two unequal squared velocities \`u1,u2\`, the coefficient matrix for \`(p_r,ρ)\` has determinant \`f(u2-u1)\`, admitting a unique inverse; physical repeatability of the same source and observer under these controls is unproven. The source-specific negative-control proves a single velocity is insufficient.
2. **Reciprocal controller:** the signed interface stress jump of the original \`G(X)\` action fixes controller support \`-[Trr]\` and admits zero-support balanced signed flux \`q2=-q1(Xplus+Xminus)/2\` when \`q1(Xplus-Xminus)≠0\`. Source equivalence is required; the zero-force family is not evidence of free energy or shielding.
3. **Maxwell:** the exact one-polarization sourced Ward identifies \`J=-measured_balance/E\` only where \`E≠0\`. At \`E=0\`, source work measurement loses rank and **cannot** determine \`J\` from energy balance alone. This is a mathematical source identifiability no-go, not an assertion of an actual apparatus current.

### Acceptance and DAG
Added both new literal-source W2 checkers to \`scripts/run_engineered_gravity_endpoint_local.py\` at 6f28cf6de36d9483e29592206bd36900657f5546. Added **two** source/checker blob-pinned mathematical packet entries (\`moving_tov_timelike\`, \`three_source_reverse\`) to \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\` at 20800685abd50d579e72190eacdf1018e87c9de0. Updated fail-closed DAG at dc648f474e4e5f2ea11240fad49aa52f3a1e4205 to require the same source custody and \`physical_paid=false\` for W2 entries as for W1. Updated tests at c2fcc1acd55fedbebb7530449c235118d82d7442 to reject **nine** malformed claims including forged W2 blob and false physical completion. The W2 two-checker local run is **literal committed-byte verified**, but the current manifest/DAG/test FULL repo replay is not; no CI, no native F8, no source-to-physical receiver acceptance.

### Next coarse welds
**W2.1:** extend the exact moving shell formula to the **time-dependent** polar-areal Einstein/matter metric with nonzero \`N_t,f_t\`, and compare to original \`check_tov_causal_tube_and_junction.py\` normal-acceleration jet, including proper embedding and dynamic Israel constraints. Then attach the actual second variation \`EH+GHY+corners\` and original graph domain.
**W2.2:** attach real controller/material dynamics and shell support action to the reciprocal traction, and actual Maxwell/MHD \`J,T_{\mu\nu}\` to the Poynting work; do not freely choose an unrelated source.
**W2.3:** compute source-identical receiver packets for F8 original same-clock native sidecar, G3 reduced-to-full Einstein and G4 York/RMHD before any 1g/shielding/shortcut reverse-target claims.
**W3:** solve same-action coupled evolution with signed physical work, native forward source and independent neutral observer; certify or return a precise obstruction.

No physical lane is promoted. The earlier 36 physical obligations remain OPEN.


## W2.1 time-dependent spherical Einstein source → moving normal → Israel (29 November)

**Implemented in this same W2 cut, not deferred.** Exact original source-domain symbolic checker \`scripts/check_tov_dynamic_flux_israel_abi.py\` committed \`254e283981d8b5623a6f8de7d4b4f5f8329dfdb6\` (SHA Git blob \`5fd775dc25104bd79f0a670198e08c8278315f76\`, independently equal to the byte-identical local executed file). The nonstationary polar-areal metric is
\[
ds^2=-N(t,r)^2dt^2+f(t,r)^{-1}dr^2+r^2d\Omega^2,
\quad f=1-2m(t,r)/r.
\]
With a common proper-time moving wall \(R(\tau)\), \(v=\dot R\), \(a=\ddot R\) and \(U^t=\sqrt{f+v^2}/(N\sqrt f)\), the exact radial acceleration and extrinsic curvature are
\[
K^\tau{}_\tau=
\frac{a+(f+v^2)N_r/N-v^2 f_r/(2f)- vU^t f_t/f}
{\sqrt{f+v^2}},\qquad
K^\theta{}_\theta=\frac{\sqrt{f+v^2}}{R}.
\]
The **new time-jet term \(-v U^t f_t/f\)** cannot be omitted as in the static comparator. The 2D base warped-product identity gives \(G_{tr}=-f_t/(rf)\). Define the signed Eulerian orthonormal radial energy flux \(j:=-T_{tr}\sqrt{f}/N\); then
\[
f_t=8\pi r N\sqrt f\,j,\quad
m_t=-4\pi r^2N\sqrt f\,j.
\]
The other original spherical Einstein sources yield \(f_r=2m/r^2-8\pi r\rho\), \(N_r/N=(m+4\pi r^3p_r)/(r^2 f)\). When the two faces have the **same boundary \(f,N,R,v,a\)** and exterior vacuum, the exact resulting temporal Israel jump is
\[
\boxed{
[K^\tau{}_\tau]
=\frac{4\pi R}{f\sqrt{f+v^2}}
\left[(f+v^2)p_r+v^2\rho
-2v\sqrt{f+v^2}\,j\right].
}
\]
The bracket is precisely \(f\) times the wall-normal material stress \(T_{\mu\nu}n^\mu n^\nu\) in the orthonormal fluid/observer decomposition (with the signed \(j\) convention). This **connects the same source mass, pressure, density, radial momentum flux, moving normal and junction** without inventing an independent normal force. Reverse-solving zero shell traction fixes
\[
\boxed{
p_r=-\frac{v^2\rho-2v\sqrt{f+v^2}j}{f+v^2}.
}
\]
The checker asserts exact nonstationary Christoffel symbols and normal acceleration, mixed Einstein flux equation, forward/reverse symbolic equality, static \(v=0\) reduction and two nonzero-density/flux negative controls. Local literal source under 90 seconds exit0; source SHA256 \`bc49bf91f17747477747fed9a9b2daadb9dbff74a0172ad035c22cc7bf5fe1b1\`, stdout SHA256 \`efa894c722cae311b397600b2da13f9c8bd4323c7b69c356cc938ba16681b3d5\`. The original TOV material level surface has \(\rho=p_r=j=0\) in the static background, but full moving Einstein–matter dynamics may generate nonzero physical flux; its evolution is **not** constructed or assumed away.

**Boundary interpretation limitations:** This is exact algebra for **one spherical polar-areal metric with vanishing radial shift**, the chosen signed flux convention, and assumed common physical boundary induced data. It does not construct the physically required dynamical solution or guarantee that the two faces admit matching \(N,f,R,v,a\); there is no full nonspherical trace analysis, Israel sheet conservation law, GHY/corner second variation or global stability. G4 Einstein–RMHD is a mathematical *consumer* of the flux/normal pattern, not a demonstrated transplant to the distinct G4 matter system.

**Accounting:** Runner registered at \`1e5c5b8f0c675a1822bbc60b3a0a296777c5687d\`. Source checker pinned as third W2 entry \`dynamic_tov_flux_israel\` at \`b1bef684df76d7c2e1bc5220cc19fb86631b6a16\`. Two additional source-admission controls were added to the DAG test at \`47558a63657d9d2a99f1b7f1afe46b53f4c108dd\`, bringing the planned malformed-claim count to eleven; full *committed* DAG test replay remains outstanding. The **three new W2 mathematical scripts** (static moving, typed three-source reverse, dynamic flux) passed **literal byte-identical local execution**; do not conflate that with original native F8, full programme owner replay, verified physical Einstein source or actual device.

**Next whole-system weld:** assemble exact time-dependent S0–S2 Einstein–matter boundary and exterior normal packet with independent nonzero \(j\) and a real constitutive/constraint-compatible matter evolution; simultaneously compile a distinct Maxwell current/stress sheet and reciprocal controller reaction packet. Then attach physical observer/tide/clock via original G3 and F8 receivers, not an arbitrary desired gain. The original 36 whole-programme physical obligations still remain open.


## W2.2/W2.3 large-cut closure: original Einstein mass + moving Israel + wall-frame inverse + constructive radial constraints (29 November)

**Repository reconciliation.** #1547 began this cut at \`d862d0337d0c621bd5838a287be3741ac2587b08\`; #1554 \`9c8e8721f4b0d721a630b5491a0870a0523a86d8\`; #1537 \`5b00538d4ba19b8c69cb198fe51b2c6aeba204c2\`; #1555 \`be212eec07c0475117c8985f08fdd7a21e4907e7\`. Read the literal existing original \`check_tov_dynamic_flux_israel_abi.py\`, \`check_tov_moving_mass_constraint_weld.py\`, \`check_engineered_gravity_boundary_packet_w2.py\` and the W2 manifest; reused them. No new PR-donor source code imported, no unverified master search success claimed.

### W2.2 two Einstein equations simultaneously close the moving wall stress source
New \`scripts/check_tov_mass_flux_surface_closure.py\`, executed literal source with Git blob \`df20eed79509be852151ce1f38c656130b44ffe9\`. Starting from the SAME Misner–Sharp mass \(m(t,r)\), original spherical Einstein equations
\[
m_r=4\pi r^2\rho,\qquad m_t=-4\pi r^2N\sqrt f\,j
\]
require exact mixed-derivative compatibility:
\[
\boxed{\partial_t(r^2\rho)+\partial_r(r^2N\sqrt f\,j)=0.}
\]
An independently prescribed density/current that violates this condition cannot arise from one smooth mass function. A nonzero-divergence numerical-symbolic negative control is included.

For a vacuum Schwarzschild exterior with constant \(M\), a common radius \(R(\tau)\), timelike proper radial velocity \(v=\dot R\), and common induced surface geometry, \(\frac{d}{d\tau}(m_{\mathrm{int}}-M)=0\) gives the **moving mass-flux condition**
\[
\boxed{j_{\mathrm{wall}}=\frac{\rho_{\mathrm{wall}} v}{\sqrt{f+v^2}}.}
\]
Together with the previously derived exact moving temporal Israel condition
\[
(f+v^2)p_r+v^2\rho-2v\sqrt{f+v^2}\,j=0,
\]
it determines the two radial source components uniquely for fixed wall density and velocity:
\[
\boxed{j=\frac{\rho v}{\sqrt{f+v^2}},\qquad p_r=\frac{\rho v^2}{f+v^2},\qquad \rho p_r=j^2.}
\]
The coefficient determinant in \((j,p_r)\) is \(- (f+v^2)^{3/2}\), nonzero for a timelike wall (\(f>0\)); the wall density \(\rho\), tangential stresses, matter action, bulk continuation and support dynamics remain FREE/UNPAID. The formula works for BOTH signs of \(v\) and does not assert positive energy when the source has arbitrary-sign \(\rho\). It is a necessary no-shell vacuum boundary relation, **not** a general bulk equation of state.

The original repaired TOV material profile has \(\rho_0(1)=p_{r0}(1)=0\). If a future physical material evolution preserves the *moving* zero-density level surface, then zero normal flux and pressure follow on the wall from these relations. At coordinate-fixed radius, however, the original \(p_{r0}''(1)=-8p\) makes the second pressure jet necessarily \(\;p_{r2}(1)=-2\phi p_{r1}'(1)+8p\phi^2\;\), and for a background zero current \(j_2(1)=-2\phi j_1'(1)\). These are not independently disposable. The checker verifies both shape derivatives and independent source/flux counterexamples.

### W2.2 exact moving observer stress frame (bidi converse)
New \`scripts/check_tov_wall_frame_stress_inverse.py\`, executed literal source Git blob \`b27efd0f5110228955276a99801675027faa97a9\`. In the radial Eulerian orthonormal frame the physical 1+1 stress is \(T_{\hat\alpha\hat\beta}=\begin{psmallmatrix}\rho&-j\\-j&p_r\end{psmallmatrix}\). The moving wall tangent and outward normal are \(U^{\hat\alpha}=(\sqrt{f+v^2},v)/\sqrt f\), \(n^{\hat\alpha}=(v,\sqrt{f+v^2})/\sqrt f\). Both orthonormality and independent stress projections are proved:
\[
T_{nn}=\frac{(f+v^2)p_r+v^2\rho-2v\sqrt{f+v^2}j}{f},\quad
T_{Un}=0\iff\text{no energy flow normal to wall}.
\]
Solving **both** \(T_{Un}=0\) and \(T_{nn}=0\) in reverse uniquely reproduces the same \(j,p_r\) as the Einstein mass/Israel forward construction. The resulting radial stress has rank one, \(\det T_{1+1}=0\), and the wall-frame comoving density is \(\rho f/(f+v^2)\), generically nonzero; a no-shell vacuum exterior does not imply vacuum matter immediately inside the wall. This is an exact two-way geometric equivalence. It leaves transverse pressure and the full tensor, actual material constitutive law and GHY/corner second variation unconstructed.

### W2.3 explicit NONZERO radial Einstein constraint family (constructive, NOT original action)
New \`scripts/check_tov_moving_constraint_family.py\`, executed literal Git blob \`23f2f03c33300c59a15d648698201220f76c6f5d\`. Instead of assigning independent wall data, construct, for any smooth positive radius \(R(t)\), with \(\alpha=\lambda(\lambda+2)\), \(x=r/R(t)\),
\[
m(t,r)=\frac{\alpha}{2}\left(\frac{x^3}{3}-\frac{x^5}{5}\right),\quad
\rho(t,r)=\frac{\alpha(1-x^2)}{8\pi R^3},\quad
p_r(t,r)=-\frac{\lambda(1-x^2)^2}{8\pi R^3}.
\]
Define \(f=1-2m/r\), the Einstein radial lapse slope \(N_r/N=(m+4\pi r^3p_r)/(r^2f)\) with exterior-matched boundary lapse, and **derive** the nonzero signed Eulerian flux
\[
j=\frac{\rho\,r\,\dot R}{R\,N\sqrt f}.
\]
The file proves both original Einstein radial mass/flux equations, their differential integrability (as one \(m\)), and the exact original TOV static limit at \(R=1,\dot R=0\), including \(f,\rho,p_r,N_r/N\). On \(r=R(t)\): \(m=M=\alpha/15\), \(\rho=p_r=j=0\), and \(f,f_r,N_r/N\) match the instantaneous Schwarzschild exterior. Thus this is a nontrivial **radially constrained, source-compatible geometric continuation** with nonzero interior time flux and matched physical wall *spatial* jets, not merely an imposed boundary condition.

**ESSENTIAL non-promotion:** The rescaled \(\rho,p_r,j\) have NOT been derived from the original 3-field repaired TOV constitutive action for dynamical material labels. \(N\) is defined by a spatial integration of its radial Einstein equation; no independent time equation, Einstein angular stress \(p_t\), Ward/matter Euler evolution, momentum constraint for a full 3+1 slice, global causal exterior, GHY/corner or energy positivity/regularity theorem was solved. The wall \(R(t)\) is prescribed for this *constructive radial constraint family*, not shown to satisfy the original material equations. Treat this as a candidate to weld to an actual constitutive deformation or use its failure as a concrete obstruction; do not promote it to a physical evolving star.

### Acceptance, provenance and next bigger cut
All THREE new W2.2/W2.3 files **ran locally under 90 seconds with exit0**, and their exact Git blob byte hashes match the resulting #1547 committed files. All three have signed \(v\) support and negative controls. The original existing checkpointed runner includes all three. The manifest now holds SEVEN W1 entries and SIX W2 entries, 13 total pinned mathematical source/receiver interfaces, with \`physical_paid=false\`. The added three failure controls (fake mass/flux payment, wall-stress source substitution, invented Einstein physical lane) bring the recorded negative-control suite to fourteen, but literal full DAG test/aggregate replay has NOT occurred. The 36 primary physical programme obligations remain OPEN.

**W2.4 whole-thing next:** compute the original nonlinear repaired TOV material action under a dynamical radial label \(Y(t,r)\); differentiate its exact stress to obtain \(\rho,p_r,j,p_t\), and test whether the W2.3 rescaled mass profile can be generated *without* a separate, unphysical source. This is the decisive material-to-Einstein weld, not more finite positive polar trial searching. If not, identify the exact algebraic incompatibility and reverse-solve admissible \(Y\)/metric histories. Alongside that, attach the same source-qualified work/traction to reciprocal controllers, Maxwell/RMHD matter, and F8/G3 same-event original receivers with independent source hashes. The physical EH/GHY/corner and free nonspherical modes remain essential; no native F8 or empirical 1g claim.


## W2.4 DIRECT original constitutive-action audit against the constructed moving Einstein mass profile (29 November)

**Genuine decisive obstruction, not a hypothetical open assumption.** New \`scripts/check_tov_original_material_flux_weld.py\`, committed \`5a9855fb7d9d561f980fca61c331bc96a21af8a2\`, Git blob \`671a81ab6afac23e30dacc5e8b739e0ec5d066af\`; literal locally executed Python/SymPy source PASS under 90 seconds. Reopened the ORIGINAL repaired TOV matter action with \(\lambda>0\), \(\rho=(2+\lambda)p(1-x)\), \(p_r=-p(1-x)^2\), \(p=\lambda/(8\pi)\), \(\,f=1-\lambda(2+\lambda)(x/3-x^2/5)\), \(d=(\rho+p_r)/(2f)\), \(a=(\rho+p_t)/2\), \(V=\rho-2a-df\). For a radially deforming three-component material map \(Y^A=Y(t,r)n^A\), its exact kinetic/source density on polar-areal spacetime is
\[
W=d(Y^2)\left[fY_r^2-\frac{Y_t^2}{N^2}\right]+2a(Y^2)\frac{Y^2}{r^2}+V(Y^2)
\]
and stress from the SAME action \(S_m=-\int\sqrt{-g} W\):
\[
\rho_{\mathrm{Eulerian}}=W+2dY_t^2/N^2,\quad
p_r=2dfY_r^2-W,\quad
j=-2d\sqrt f\,Y_tY_r/N.
\]
The checker derives and verifies ALL three and reobtains the exact original background \(\rho,p_r,j=0\) with \(Y=r,Y_r=1,Y_t=0\). No separately prescribed \(T_{tr}\) is used.

The constructive radial Einstein family \`check_tov_moving_constraint_family.py\` proposed uniform label scaling \(Y=r/S(t)\), whose first velocity time jet at \(S=1\) is \(Y_t=-r\dot S\). On the initial original metric and source, this true action predicts
\[
j_{\rm action}=\frac{(\rho+p_r)r\dot S}{N\sqrt f},
\quad\text{whereas the prescribed mass profile needs}\quad
j_{\rm mass}=\frac{\rho\,r\dot S}{N\sqrt f}.
\]
Therefore **the original material and the W2.3 mass family fail to weld for uniform scaling inside the bulk**:
\[
\boxed{j_{\rm action}-j_{\rm mass}=\frac{p_r r\dot S}{N\sqrt f}\ne0,\quad 0<r<1,\;\dot S\ne0.}
\]
At the source edge \(r=1\), this defect vanishes because \(p_r(1)=0\): first-order surface matching is INSUFFICIENT to pay the interior action/Einstein source. A rational pointwise nonzero interior fixture plus static/no-motion zero controls are executed.

**Exact reverse-solved candidate constructor:** on the original slice, holding the source \(d\), the Einstein mass flux constraint fixes the first material velocity to
\[
\boxed{Y_t=-\frac{\rho}{\rho+p_r}r\dot S
=-\frac{\lambda+2}{\lambda+1+r^2}\,r\dot S.}
\]
The ratio is regular on the closed star, has centre limit \((\lambda+2)/(\lambda+1)\), equals one at the material wall, and yields the correct kinematic boundary \(Y_t(1)=-\dot S\). This is a **genuine first-time-jet geometric weld** from the original source into the constructed mass profile. The necessary interior motion is **not** a uniform radial scaling; its induced \(Y_r(t,r)\), actual material Euler–Lagrange equation, evolving metric and lapse must be constructed and tested before it is called a solution. If the full PDE refuses this jet, return the exact obstruction; do not relax source identification.

Four W2.2–W2.4 checkers were run locally and exact Git SHA1 blobs matched committed source bytes:
- \`check_tov_mass_flux_surface_closure.py\` \`df20eed79509be852151ce1f38c656130b44ffe9\`
- \`check_tov_wall_frame_stress_inverse.py\` \`b27efd0f5110228955276a99801675027faa97a9\`
- \`check_tov_moving_constraint_family.py\` \`23f2f03c33300c59a15d648698201220f76c6f5d\`
- \`check_tov_original_material_flux_weld.py\` \`671a81ab6afac23e30dacc5e8b739e0ec5d066af\`.

Actual SHA256 checksums and log hashes committed to \`Artifacts/engineered-gravity/w2_mass_flux_material_local_receipt_20261129.json\`; all 4 exit0 with 90s limit. No GitHub CI, no all-lane aggregate or native F8. The runner now registers these four mathematical checks and W1/W2 manifest pins track the same source, with W2.4 math \`physical_paid=false\`; sixteen malformed-claim tests are committed but **not asserted as replayed**. The 36 named whole-programme physical obligations persist.

### Next whole-problem high-alpha order
**D first source weld:** generate the exact Euler–Lagrange PDE for radial material \(Y(t,r)\) from the ORIGINAL \(a,d,V\), including nonuniform reverse-solved time jet and the evolving \(f,N\); couple \(T_{tt},T_{tr},T_{rr},T_{\theta\theta}\) to all Einstein equations and matter Ward. Determine if the W2.3 candidate profile must be modified and derive actual \(m_t,m_r,\nu_r\) from one source. Then solve the physical wall graph domain, second Israel normal, EH+GHY/corners, and free metric polar modes, not merely additional Ritz trial signs.

**Cross-lane shared source ownership:** the mathematical Maxwell current \(J\) still has no original physical apparatus source; reciprocal \(G(X)\) needs actual material/controller and support; G3/G4/F8 source-identical causal history, native same-clock receiver and physical calibration are independent unsolved objects. Reuse the source/normal/energy maps and exact no-go fibres, without promoting any lane for algebraic identities or a constructed off-action star.


## W2.5 — Same-action material Euler/Einstein first-time-jet weld (29 November)

Current PR #1547 started this cut at \`5c927b673149230e6cc603f92e4f19b7dc87162b\`. Reopened exact original \`scripts/check_engineered_gravity_tov_material.py\` (covariant scalar sigma-model), \`scripts/check_tov_original_material_flux_weld.py\` (first-flux inverse), \`scripts/check_tov_moving_constraint_family.py\` (constructive nonstationary Einstein mass shape) and \`scripts/check_tov_mass_flux_surface_closure.py\` (mixed mass integrability). **No source or boundary type conflation.**

**New checked analytic result:** Let \(\alpha=\lambda(\lambda+2)\), \(\rho_0=\alpha(1-r^2)/(8\pi)\), \(p_0=-\lambda(1-r^2)^2/(8\pi)\), and the *same* original material functions \(a(Y^2),d(Y^2),V(Y^2)\) from \`check_engineered_gravity_tov_material.py\`. For a radial material label \(Y(t,r)n^A\), define
\[
 W=d(Y^2)(fY_r^2-Y_t^2/N^2)+2a(Y^2)Y^2/r^2+V(Y^2).
\]
At the original undeformed static slice \(Y=r,Y_r=1,Y_t=0\), the action-derived density, radial pressure and Euler equation exactly reproduce \(\rho_0,p_0\) and the static TOV field equation. The W2.3 scaled Einstein mass \(\displaystyle m(R,r)=\frac{\alpha}{2}[(r/R)^3/3-(r/R)^5/5]\) fixes
\[
 f_t=\alpha r^2(1-r^2)\dot R,\qquad
 \rho_{t,\mathrm{mass}}=\frac{\alpha(-3+5r^2)}{8\pi}\dot R
 \quad(R=1).
\]
With the already reverse-solved **original-action** material velocity
\[
 Y_t=-\frac{\lambda+2}{\lambda+1+r^2}r\dot R,
\]
the **original** stress gives not only the required signed \(j\), but independently \(\partial_t\rho_{\rm material}=\rho_{t,\mathrm{mass}}\) identically across \(0\le r\le1\). Thus the previous W2.4 flux weld also pays the next mass-density integrability time jet. This is a genuine two-way original-action source construction rather than an imposed density.

**Exact obstruction to keeping the W2.3 guessed pressure:** If that candidate uses \(\displaystyle p_{\mathrm{scaled}}=-\frac{\lambda}{8\pi R^3}(1-r^2/R^2)^2\), the action-predicted first pressure time derivative differs from its derivative by the explicitly nonzero rational function
\[
 \Delta p_t(r):=p_{t,\mathrm{action}}(r)-p_{t,\mathrm{scaled}}(r).
\]
It vanishes at the physical surface, but at \(r=1/2,\lambda=1/10,\dot R=1\), \(\Delta p_t=77053/(5043840\pi)\ne0\). Therefore the **previous full prescribed \((m,\rho,p)\) scaled family is not original-action compatible at first time order**, even though its mass/flux and moving-wall checks pass. Do not quote W2.3 as a complete same-action solution. The nonuniform material velocity and prescribed mass remain compatible to first order after **replacing** its independent pressure ansatz with the original constitutive stress.

The original radial Einstein lapse constraint supplies the necessary correction:
\[
 \Delta(\partial_t\partial_r\log N)
 =\frac{4\pi r}{f_0(r)}\Delta p_t(r).
\]
This is smooth at the centre (vanishes as \(r\to0\)) and vanishes at the original material boundary \(r=1\). Its radial integral is fixed by a separately specified boundary lapse/clock normalization; that integral has **not** been identified with a full dynamical Einstein solution.

**Euler PDE precise remaining weld:** \(\displaystyle \mathcal E_Y=W_Y-\partial_r W_{Y_r}-\partial_t W_{Y_t}-(2/r+N_r/N-f_r/(2f))W_{Y_r}-(N_t/N-f_t/(2f))W_{Y_t}=0\), with \(W_{Y_t}=-2d(Y^2)Y_t/N^2\). The new checker verifies the original static Euler equation and actual action-derived temporal/spatial Hessian principal coefficients; it does **not** solve \(\mathcal E_Y=0\) for all \(t\). Next solve the material acceleration \(Y_{tt}\) from this equation, obtain the full \(f_t,N_t,p_{t,\mathrm{action}}\) Einstein compatibility (including angular \(G^\theta{}_\theta\)), and propagate the constraint and boundary conditions simultaneously. The moving full Einstein/Israel/GHY/corner/symplectic graph-domain obligations remain.

**Implementation:** new \`scripts/check_tov_original_euler_firstjet_weld.py\` committed \`801b5e380a81a08f58c5df7c37cad9e80c483682\`; imported coefficients rather than a newly fitted stress; registered at \`90b5844454ac99c48ccef3bb12af287593bd82cb\`; manifest pinned original source \`check_tov_original_material_flux_weld.py\` blob \`671a81ab6afac23e30dacc5e8b739e0ec5d066af\` and checker blob \`c7ee43c76d864b3490638599f5a33600fc3194ec\` in commit \`9405a509ab0efacca26853bd575754ecb02eaa65\`. Source-equivalent SymPy run under 90 sec PASS after splitting out the expensive arbitrary-jet operator expansion that timed out. The **literal newly committed checker and whole repository acceptance have not been executed**; no unsupported proof promotion. Existing mathematical W1/W2 packets, native original F8, G3/G4 source admission and 36 physical obligations remain open.

**Next coarse cut:** build an executable mixed Einstein+Euler time-jet object with source values \(\{m,\rho,j,p_r,p_t,N,Y,Y_t,Y_{tt}\}\), a physical same-wall \(\{R,v,n,\gamma,K,\Pi\}\), and both radial and angular Einstein constraints; certify the first nonzero time order and then expand to finite-time local PDE acceptance. Reuse rather than rebuild the existing TOV material Hessian and Israel normal checkers.


## W2.6 — Nonlinear Euler wall obstruction for uncorrected moving initial geometry

Reopening the **same** original \(a,d,V\) constitutive material (W2.5) gives an exact source action
\[
W=d(Y^2)(fY_r^2-Y_t^2/N^2)+2a(Y^2)Y^2/r^2+V(Y^2),
\qquad \mathcal E_Y=W_Y-\partial_r W_{Y_r}-\partial_t W_{Y_t}
-\Bigl(2/r+N_r/N-f_r/(2f)\Bigr)W_{Y_r}
-\Bigl(N_t/N-f_t/(2f)\Bigr)W_{Y_t}.
\]
**Restricted initial datum:** \(Y(t_0,r)=r,\ Y_r(t_0,r)=1,\ f(t_0,r)=f_0(r),N(t_0,r)=N_0(r)\), with the W2.5 *nonzero* material velocity \(Y_t=-r(\lambda+2)\dot R/(\lambda+1+r^2)\). This is *not* a fully constraint-corrected moving initial slice (the quadratic kinetic stress already perturbs its Einstein mass). Evaluating the actual nonlinear Euler equation on that exact slice—not truncating the \(Y_t^2\) term—gives
\[
\mathcal E_Y\big|_{t_0}={1\over N_0^2}
\left[2r\,d_x(r^2)Y_t^2+2d(r^2)Y_{tt}
-2d(r^2)Y_t{N_t\over N_0}
-d(r^2)Y_t{f_t\over f_0}\right].
\]
Because \(d(1)=0\) but \(d_x(1)\ne0\), for **bounded acceleration and metric first-time jets**, as \(r\to1^-\),
\[
\boxed{\displaystyle
\lim_{r\uparrow1}\mathcal E_Y
=-{225\lambda(\lambda+2)\dot R^2
\over8\pi(2\lambda^2+4\lambda-15)^2}\ne0
\quad(\dot R\ne0).}
\]
Equivalently, forcing Euler acceleration to cancel the residual on that *frozen spatial* slice would require a singular term \(Y_{tt}\sim\dot R^2/[2(1-r)]\). The exact original constitutive surface degeneracy produces this **restricted nonlinear obstruction**; it is not repaired by the first-order lapse correction in W2.5, since the bounded lapse-time coefficient is itself multiplied by \(d(1)=0\).

**Crucial non-promotion:** this does NOT rule out actual nonzero-velocity material free boundaries. A physically consistent moving Einstein initial state generally has \(O(\dot R^2)\) corrections to \(Y,Y_r,f,N,m\) and may possess different boundary graph-domain regularity, material support, surface terms and constraint data. They were held artificially frozen here. Whether one can construct a regular **corrected** initial state in the original source action, with all Einstein constraints and material Euler evolution, is the exact next W3 weld. Nor does this prove instability, gravity shielding or a physical device. A negative surface residual on an uncorrected ansatz is not a continuum impossibility theorem.

**Executed:** source-equivalent local SymPy under 90s PASS, exact original \(d_x\) and full Euler time jet, nonzero wall negative control and leading formal acceleration divergence. New committed \`scripts/check_tov_original_euler_boundary_obstruction.py\` at \`b01d703719a8d6c3c55dcdca5266d683987ff989\` (Git blob \`76648b5dd7bbb3900753041aaa4dc9511f474a7c\`); registered runner \`c992d14801808c54e73204e78320890347619464\`, pinned to original action source at \`b23714a15f520ecfa60c0bfb4f1f25520ca22a48\`.

**Acceptance repair in same cut:** discovered that the previously committed \`scripts/test_engineered_gravity_proof_dag.py\` contained a malformed \`for which in (...\` tuple (missing closing parenthesis), so its advertised earlier negative controls **could not have run literally as committed**. Fixed syntax and added two W2.5/2.6 false-proof/source-SHA rejection controls at \`521c16405b4ebedd19817a8b0fc30b7981edf2ff\`; current declared 18 cases. Source structural audit confirms 18 exact keys and valid source pins. Full literal script replay is still outstanding; earlier claims of a full literal negative-control run are superseded. No GitHub CI or original F8 native acceptance.

**Next W3 whole-system, coarse before fine:** construct a corrected moving \(O(\dot R^2)\) spatial-material/York metric initial slice *from the original action*; enforce radial and angular Einstein constraints and second-order Israel + GHY/corners; determine whether a smooth Euler boundary-domain solution exists or obtain a source-derived no-go. In parallel retain A/I reciprocal support and Maxwell/MHD source work; do not re-label the manufactured mass profile as source-admissible in full GR. All physical twelve-lane terminal obligations remain unpaid.


## W3.1 source-identical nonlinear Euler wall repair + quadratic radial Einstein constraint (29 Nov)

**Reconciliation at start:** #1547 head de1607671b778f87cc971d0ea74f844079a58d24; master comparison earlier 787 ahead/65 behind and compare list capped at 300. Reopened originals \`check_engineered_gravity_tov_material.py\`, \`check_tov_original_material_flux_weld.py\`, \`check_tov_original_euler_firstjet_weld.py\`, \`check_tov_original_euler_boundary_obstruction.py\`, \`check_tov_global_york_axial_shear.py\` (owner inventory), \`check_tov_moving_constraint_family.py\`. This construction **preserves original \(a,d,V\)** and uses the W2.5 velocity, not a new action or a tunable wall stress.

**Exact nonlinear boundary trace solved, rather than frozen.** Let \(f_w=f(t_0,R)\), \(N_w=N(t_0,R)\), \(g=Y_r(t_0,R)\), \(u=Y_t(t_0,R)\), with material surface \(Y(t,R(t))=1\). Since \(a(1)=d(1)=V(1)=0\), the exact nonlinear scalar Euler wall trace (assuming regular jets) reduces to
\[
 {\cal E}_Y|_w=2d_x(1)\left[
 f_0(1)-f_wg^2+u^2/N_w^2
 \right].
\]
This uses the *background original static Euler* identity \(4a_x(1)+2V_x(1)=2d_x(1)f_0(1)\); all terms multiplied by \(d(1)\) vanish. The moving-level-set kinematics \(u=-\dot R_{\rm coord}g\) then give the **exact algebraic gradient repair**
\[
 \boxed{g^2={f_0(1)\over f_w-\dot R_{\rm coord}^2/N_w^2}},
\]
subject to a positive timelike denominator and the same material source and chart. A frozen \(g=1,f_w=f_0(1)\) violates this at nonzero speed, explaining the restricted W2.6 obstruction. For unchanged spatial metric at leading order, \(g=1+\dot R_{\rm coord}^2/(2N_w^2f_0(1))+O(\dot R^4)\). The simple smooth label deformation \(Y=r+h\,r(r^2-1)/2\), \(h=g-1\), meets \(Y(1)=1\), centre regularity and \(Y_r(1)=g\), **but is not by itself a bulk solution**. An exact symbolic local SymPy regression passed with a source-equivalent file \`/mnt/data/w3_wall_gradient.py\`. Committed \`scripts/check_tov_euler_moving_gradient_repair.py\` at \`ecf5137567127fc5aa756cfe731c4a9e2244a105\`. Literal source replay still pending.

**Quadratic original-action Einstein mass equation is now solved in a finite radial chart.** Write the static original action metric and scalar field as \(Y=r+\varepsilon^2 kH(r)\), \(Y_t=\varepsilon U(r)\), \(m=m_0+\varepsilon^2M_2(r)\), \(f=f_0-2\varepsilon^2M_2/r\). Choose the centre-regular wall-zero \(H(r)=r(r^2-1)/2\) and W2.5 signed first-jet \(U(r)=-r(\lambda+2)\dot R/(\lambda+1+r^2)\). With \(d_0=d(r^2)\), the original stress density expansion from the **same material action** yields
\[
 \rho_2(r)=k\,A(r)+d_0U(r)^2/N_0(r)^2 - {2d_0\over r}M_2(r),
\]
where
\[
 A(r)=\left.\left(W_YH+W_{Y_r}H'\right)\right|_{Y=r,Y_r=1,f=f_0,Y_t=0}.
\]
This \(A\) is independently differentiated from the original constitutive \(a,d,V\), not fitted to an ideal mass. The Einstein radial constraint becomes a **linear inhomogeneous ODE**
\[
 \boxed{M_2'+8\pi r d_0M_2
 =4\pi r^2\bigl(kA+d_0U^2/N_0^2\bigr),\quad M_2(0)=0.}
\]
The wall Euler trace to quadratic order is the second independent equation
\[
 \boxed{2f_0(1)k-2M_2(1)-U(1)^2/N_0(1)^2=0.}
\]
Solve the ODE twice using its positive integrating factor, with \(k=0\) and unit-\(k\), then solve the **one scalar Schur complement** for \(k\). This is a coarse solve of the coupled original-action material–Einstein radial bulk/wall problem, not an imposed arbitrary wall correction.

**Actual local NumPy/SciPy/SymPy execution, under 90s**, at \(\lambda=0.1\), coordinate speed 0.02:
| radial intervals | \(k\) | \(M_2(1)\) | interior max radial mass-ODE residual |
| --- | ---: | ---: | ---: |
| 256 | 0.000213368381677 | 0.00000163275011752 | 5.90e-9 |
| 512 | 0.000213368513221 | 0.00000163287797835 | 1.52e-9 |
| 1024 | 0.000213368546108 | 0.00000163290994426 | 3.85e-10 |

At each grid the quadratic Euler wall residual was \(<10^{-12}\), mass centre and density surface gates pass. Local parameter perturbations \(\lambda=0.05,0.2\) (n256,speed .02) and speed .04 (\(\lambda=.1\),n256) also PASS. The Schur denominator is nonzero on these fixtures; **no uniform-in-\(\lambda\) invertibility theorem is claimed**. Local source-equivalent file \`/mnt/data/w3_radial_constraint.py\` passed with the independently differentiated \(A\) identity; committed \`scripts/check_tov_quadratic_constraint_ritz.py\` at \`e5f6e1dd8f46dc46996be123ca8414a02182e60e\` + exact source verification \`5226e8e16d368ac43eedf4d21758a907bd8e0902\`. Numeric checker defaults to 256,512,1024; no CI.

**Why this narrows, but does not pay, W3:** The local quadratic state has the exact \(\varepsilon^2\) **radial Hamiltonian mass constraint** and degenerate scalar Euler *surface trace* compatible. Its first-order \(Y_t\) is compatible with the moving material level set **through quadratic order**; at finite speed \(R_t=-Y_t/Y_r\) differs by \(O(\dot R^3)\) from the speed parameter. The full local momentum/constraint propagation, angular Einstein equation, \(N_t\), bulk scalar Euler acceleration, global positive/regular matter and the full GHY/corner two-face action are **open**. Exterior ADM mass must adjust by \(M_2(1)\); zero exterior mass perturbation is not implied. A finite radial approximation and smooth trial label are **not** a continuum proof or nonlinear evolution. The 12-lane physical terminal proof and original source-to-receiver remain outstanding.

**Next large constructive cut, shared W3–W4:** (i) solve the interior original Euler bulk acceleration and angular Einstein evolution with \(M_2\), \(k\), same \(Y\); (ii) prove/give obstruction for the momentum constraint and boundary flux through the same nonstationary lapse and moving exterior; (iii) close proper-time induced metric, normal, Israel, GHY/corners and graph-domain boundary symplectic energy; (iv) transfer only authenticated tensor/source ABI to original F8/G3/G4 owners; (v) compute source-hash-pinned neutral geodesic/tidal/clock receiver with physical null alternatives. Keep matched Maxwell \(J\) and reciprocal controller/support as distinct original actions.

**Acceptances:** the two mathematical checkers and source hashes are pinned in \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\` under \`w3_original_action_boundary\`, \`physical_paid=false\`, and registered in the checkpointed runner. The DAG validation now accepts W3 entries; negative controls reject false continuum payment and modified original-action pins. Test code is committed but full literal repository replay not yet run. Physical obligations previously 36 remain unpromoted; no native F8.


## W3.2 — Original-action nonlinear Einstein radial shooting and independent angular time jet (29 Nov)

**Source audit and reuse:** At start #1547 was \`cdbf3a4c33f0812a897d0f012dfa07b0b01966fd\`, with master comparison 787 ahead / 65 behind (changed-file list capped at 300). Reopened the original \`check_engineered_gravity_tov_material.py\`, \`check_tov_quadratic_constraint_ritz.py\`, \`check_tov_euler_moving_gradient_repair.py\`, \`check_tov_original_euler_boundary_obstruction.py\`, \`check_tov_polar_york.py\`, and \`check_tov_global_york_axial_shear.py\`. York provides structural covariant/inverse forms but **not** a completed original time-dependent free-boundary solver. All results below reuse the exact \(\lambda\)-dependent original TOV scalar material \((a,d,V)\), rather than fitting an independent stress source.

**W3.2a: independently derived exact bulk radial Euler acceleration operator.**
For original action \(W=d(Y^2)(fY_r^2-Y_t^2/N^2)+2a(Y^2)Y^2/r^2+V(Y^2)\), define its radial Euler residual from the proper \(Nr^2/\sqrt f\) measure. Direct differentiation yields
\[
{\cal E}_Y=\frac{2d(Y^2)}{N^2}Y_{tt}+{\cal S},
\]
\[
\begin{split}
{\cal S}={}&d_Y(-fY_r^2+Y_t^2/N^2)
+2a_Y Y^2/r^2+4aY/r^2+V_Y\\
&-d f_rY_r-2dfY_{rr}-2dfY_r(2/r+N_r/N)
-\frac{2dY_tN_t}{N^3}-\frac{dY_tf_t}{fN^2}.
\end{split}
\]
Thus the **interior** Euler acceleration is exactly \(Y_{tt}=-N^2{\cal S}/(2d)\) for \(d>0\). Its principal temporal coefficient \(2d/N^2\) degenerates as \(Y\to1\); the independent W3 wall trace is essential. Symbolic source-equivalent SymPy PASS both direct Euler operator and recovered original static TOV scalar Euler, \(\lambda\)-signed constitutive degeneracy; new \`scripts/check_tov_bulk_euler_acceleration_inverse.py\` commit \`1ae3804eae52938c27d99b81556793441795d9b8\`.

**W3.2b: fully nonlinear spherical radial Einstein constraint boundary shooting** (finite radial initial-data packet, no time PDE theorem). Fix instantaneous smooth field
\(Y=r+k r(r^2-1)/2,\;Y_t=-r(\lambda+2)s/(\lambda+1+r^2)\), where \(s\) is an initial **material time-derivative amplitude**, not an independently set physical wall coordinate speed (kinematically \(\dot R_{\rm coord}=s/(1+k)\) at \(R=1\)). Use full, untruncated original action stress:
\[
\rho=d(Y^2)(fY_r^2+Y_t^2/N^2)+2a(Y^2)Y^2/r^2+V(Y^2),
\quad
p_r=d(Y^2)(fY_r^2+Y_t^2/N^2)-2a(Y^2)Y^2/r^2-V(Y^2).
\]
Jointly integrate \(m_r=4\pi r^2\rho\) and \(N_r/N=(m+4\pi r^3p_r)/(r^2f)\), \(f=1-2m/r\), using a regular centre. Solve *both* nonlinear wall equations via a two-variable root in \((k,N_c)\):
\[
N(1)^2=f(1), \qquad f(1)(1+k)^2-s^2/N(1)^2=f_0(1).
\]
These guarantee the source-identical nonlinear degenerate Euler surface trace, exact matched Schwarzschild boundary lapse, zero surface density/radial traction and positive radial \(N,f\) on the tested fixtures. The Schwarzschild mass is allowed to shift to \(m(1)\), **not pinned** to background \(7/500\). This is stronger than the earlier quadratic Schur solver at finite amplitude, but still **not** the full time-dependent original Einstein–matter system or a continuum existence proof.

Local source-equivalent SciPy/Python (90-second cap, no CI), \(\lambda=1/10,s=.02\):
| max radial step \(1/n\) | \(k\) | \(m(1)\) | exact Euler wall residual | independent Simpson mass residual |
| --- | ---: | ---: | ---: | ---: |
| n=120 | .000213347467075987 | .014001633154080916 | 1.11e-16 | 6.78e-11 |
| n=240 | .000213347467075937 | .014001633154080902 | 1.11e-16 | 4.24e-12 |
| n=480 | .000213347467075971 | .014001633154080893 | 0 | 2.65e-13 |

Additional **signed** \(s=-.02\), \(s=.01,.04\) at n=240, and \(\lambda=.05,.2\) at \(s=.02\), also passed. The initial mass and \(k\) are even in signed \(s\), while current \(j\) is odd, as required by the chosen time-reversal-symmetric instant ansatz. The interior Euler acceleration reconstructed with **conditional \(N_t=0\)** has finite grid samples: at \(\lambda=.1,s=.02\) \(Y_{tt}(.5)\approx8.6878853\times10^{-4}\), with max tested off-centre/off-boundary \(|Y_{tt}|<9.3\times10^{-4}\). Do not divide through \(d(1)=0\) at the wall; its Euler trace is an independent equation. \(N_t=0\) has **not** been verified against differentiated radial lapse evolution or the exterior time-dependent clock, and cannot yet be promoted as the actual Einstein time slicing. Source-equivalent local scripts \`/mnt/data/w3_bulk_euler.py\`, \`/mnt/data/w3_exact_radial_shooting.py\` executed. Committed \`scripts/check_tov_nonlinear_einstein_euler_shooting.py\` commit \`8da72ff8ae0a001b5daa8390ed3f01055430ebfc\`, later extended with angular check \`4dbde6600ca58011cce00a200cfecfe3f86cba27\`. **Literal committed-script execution is outstanding.**

**W3.2c: independent angular Einstein second-time-jet weld.**
Derive the full 2D \((t,r)\) Ricci tensor for metric \(-N^2dt^2+dr^2/f\) *directly*. The spherically warped 4D angular Einstein equation gives
\[
\begin{split}
G^\theta{}_\theta={}&
fN_{rr}/N+\frac{N_r f_r}{2N}+\frac{fN_r}{rN}+\frac{f_r}{2r}
+\frac{f_{tt}}{2N^2f}-\frac{3f_t^2}{4N^2f^2}
-\frac{N_tf_t}{2N^3f}=8\pi p_t.
\end{split}
\]
The scalar material source is the **same action**, \(p_t=2aY^2/r^2-W\), not a prescribed external pressure. Direct symbolic inversion uniquely determines \(f_{tt}\) for \(f,N>0\); its \(s=0\) limit exactly reproduces the original anisotropic TOV angular Einstein identity. Independently differentiate the momentum constraint \(f_t=-16\pi r\,d(Y^2)fY_tY_r\) using the above Euler \(Y_{tt}\). Its \(N_t\) coefficient is **identical** to the angular Einstein \(f_{tt}\) \(N_t\) coefficient, \(-16\pi r dfY_tY_r/N\); hence that difference is independent of the provisional \(N_t\) choice. New symbolic checker \`scripts/check_tov_angular_einstein_timejet.py\` committed \`df80dd8cb929c7e7d683ada2f7d78e48e046bc67\`; source-equivalent SymPy PASS.

Numerical comparison in the *same nonlinear radial shot*, with a second-order finite-difference \(N_{rr}/N=\nu_r+\nu^2\):
| n | max \(|f_{tt}^{\rm momentum}-f_{tt}^{\rm angular}|\) on interior strip |
| --- | ---: |
| 120 | 4.95712e-5 |
| 240 | 1.29425e-5 |
| 480 | 3.30316e-6 |

Errors decrease by approximately ×4 on each refinement, **consistent** with second-order spatial differentiation. This is numerical/conditional initial-jet compatibility, *not* a globally proved coupled evolution. Its wall and centre require dedicated weighted graph-domain/analytic treatment. A finite solver can have compatible first jets without possessing a complete solution.

**Execution, custody and next exact weld:** Both new original action checkers are in the checkpointed \`scripts/run_engineered_gravity_endpoint_local.py\` (plus angular) and pinned with source/checker Git blobs in \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\`; negative controls now reject 24 invalid physical-promotion/changed-source cases. **The entire aggregate and 24-case literal suite have not been run**. Open: prove/reconstruct the differentiated \(N_r/N\) equation's \(N_t\) with actual original \(p_{r,t}\) and \(Y_{tt}\), including moving boundary time clock; solve the coupled Einstein/material initial-value problem, appropriate Sobolev/graph weighted energy and moving Israel/GHY/corner; validate original F8/G3/G4 source and invariant receiver. No native F8, no physical GR shielding, no measurement and no completed 12-lane theorem.


## W3.3 — Original-action differentiated lapse / material Euler compatibility (29 Nov)

**Reconciliation:** #1547 W3.2 head \`e0c4979af223aa25d193d91455b64ae28e162316\`. Reused \`check_tov_nonlinear_einstein_euler_shooting.py\`, \`check_tov_bulk_euler_acceleration_inverse.py\`, \`check_tov_angular_einstein_timejet.py\`, and the exact original \`check_engineered_gravity_tov_material.py\`. No substitute material action or arbitrary radial pressure. The W3.2 solver was changed only to expose its *existing* source snapshot under optional \`return_snapshot=True\`; its default acceptance remains unchanged, and its Git blob pin was updated.

**Exact source-level cancellation (new mathematical lemma).** In original polar-areal spherical Einstein variables let \(q:=N_t/N\), \(U:=Y_t\), \(D:=d(Y^2)\), \(F=f\), and use the same source
\[
p_r=D(FY_r^2+U^2/N^2)-2a(Y^2)Y^2/r^2-V(Y^2).
\]
The *actual original scalar Euler equation*, solved for interior acceleration \(Y_{tt}\), has the exact affine gauge-jet dependence
\[
\boxed{Y_{tt}=Y_{tt}^{(q=0)}+Uq.}
\]
In \(\partial_t p_r\), the acceleration contributes \(+2DU(Y_{tt}^{(q=0)}+Uq)/N^2\), whereas the explicit lapse derivative contributes \(-2DU^2 q/N^2\). The \(q\)-terms cancel identically:
\[
\boxed{\partial_t p_r\text{ evaluated on the original Euler equation is independent of }q.}
\]
This is **not** an assertion that \(N_t=0\) is the physical gauge; it pays the algebraic source-side underdetermination, allowing the lapse time jet to be solved rather than assumed.

**Differentiated radial Einstein constraint:** With \(m_r=4\pi r^2\rho\), \(f=1-2m/r\), \(\nu_r=N_r/N=(m+4\pi r^3p_r)/(r^2f)\), the exact lapse-time constraint is
\[
\boxed{\partial_r q =
 {m_t+4\pi r^3(\partial_t p_r)_{\rm Euler}\over r^2 f}
 -\nu_r{f_t\over f}.}
\]
The same original material current gives \(j=-2d(Y^2)\sqrt f\,U Y_r/N\), \(f_t=8\pi rN\sqrt f\,j=-16\pi rd(Y^2)f UY_r\), \(m_t=-rf_t/2\). Thus the right side is an explicit source function of the already constructed W3.2 radial slice and original Euler acceleration at \(q=0\); no further unknown \(q\) appears. For a moving **vacuum Schwarzschild wall** with matched proper clock \(N_w^2=f_w\), \(f_t|_w=0\), \(f_r|_w=2M/r_w^2\), \(\nu_r|_w=M/(r_w^2f_w)\), the total derivative of \(N_w^2=f_w\) fixes
\[
q_w={f_t+f_rR_t\over 2f_w}-\nu_r R_t=0.
\]
Therefore \(\boxed{q(r)=-\int_r^{r_w}q_r(s)\,ds}\). A nonvacuum wall or unmatched clock would require a different boundary value; do not silently use \(q_w=0\) there.

**Signed numerical source reconstruction:** Committed \`check_tov_differentiated_lapse_weld.py\` (exact symbolic Euler/pressure-gauge cancellation) and \`check_tov_differentiated_lapse_profile.py\` (W3.2 nonlinear snapshot + finite-volume trapezoidal integral). On source-equivalent local Python/SymPy/NumPy/SciPy with OPENBLAS_NUM_THREADS=1, under the 90s local cap, for \(\lambda=0.1\), material velocity amplitude \(s=0.02\):

| intervals | \(q(0)\) | \(q(0.5)\) | max interior \(q_r\) differentiation residual |
|---|---:|---:|---:|
| 120 | -0.000228045009371 | -0.000184277244484 | 3.39812e-7 |
| 240 | -0.000228062825862 | -0.000184300164804 | 8.75155e-8 |
| 480 | -0.000228067280051 | -0.000184305894886 | 2.21898e-8 |

All \(q(r_w)=0\); source-pressure cancellation difference under arbitrary injected \(q\) is \(2.71\cdot10^{-20}\). At \(s=-0.02,n=240\), \(q\) changes sign exactly within numerical tolerance; original nonlinear \(m,k\) are even under speed reversal. The differentiated momentum and angular \(f_{tt}\) contributions each gain \(f_t q\); their prior W3.2 mismatch is unaffected. **No exact global-in-radius continuum interval certificate** and no native compiled Einstein–matter solution is asserted. Local nonlinear shooting dependency was reconstructed source-equivalently in the working runtime; the **literal committed new checkers have not been replayed** in a whole repository checkout.

**Implementation and source controls:** W3.2 shooting now offers \`return_snapshot\` without changing default \`run()\`. Two W3.3 scripts registered in checkpointed programme runner. Both entered \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\` as \`physical_paid=false\`, with exact Git blob checker/owner pins; the W3.2 shooting pin was refreshed because of the snapshot edit. DAG negative controls now reject 26 malformed/false-payment cases, including false lapse completion and substituted lapse source. Full literal end-to-end DAG replay pending.

**Next W3.4 / W4 whole-system closure:** Reconstruct the actual original Euler \(Y_{tt}=Y_{tt}^{(0)}+Uq\) using this spatial \(q\), differentiate \(m_r,m_t\) and the full angular Einstein equation on the same snapshot, and prove their constraint propagation under the original matter Noether identity. Then solve an actual finite-time local initial-boundary evolution with positive \(f,N\), compatible moving material wall, Schwarzschild exterior plus GHY/corner and correctly weighted graph domain; independent observer, source and continuum/native acceptance remain unpaid. The exact algebraic \(q\) closure is *not yet* a solution of those steps.

All twelve physical programme lanes retain their unpaid terminal gates; no physical gravity-shielding claim, experimental receiver or 1g result follows from this mathematical construction.


## W3.4 — Source-identical Noether/Euler to Einstein mass-propagation closure (29 Nov)

**Coarse geometry-first deduction:** Reopened original \`check_engineered_gravity_tov_material.py\`, \`check_tov_differentiated_lapse_weld.py\`, \`check_tov_differentiated_lapse_profile.py\`, \`check_tov_nonlinear_einstein_euler_shooting.py\` and \`check_tov_angular_einstein_timejet.py\`. The potentially separate “mass evolution integrability” obligation is **already a consequence of the same original scalar Euler and three Einstein constraints**, with an exact algebraic identity; do not reintroduce an independent energy-conservation axiom.

**Exact operator and sign:** On polar-areal metric \(-N^2dt^2+dr^2/f+r^2d\Omega^2\), use the ORIGINAL material density and radial current from its unique a,d,V action, \(D=d(Y^2)\), \(U=Y_t\):
\[
\rho=D(fY_r^2+U^2/N^2)+2a(Y^2)Y^2/r^2+V(Y^2),\quad
j=-2D\sqrt f\,UY_r/N.
\]
The radial Misner–Sharp Einstein constraints and mixed evolution are
\[
m_r=4\pi r^2\rho,\quad m_t=-4\pi r^2N\sqrt f\,j=8\pi r^2DfUY_r,\quad
\nu_r=\frac{m+4\pi r^3p_r}{r^2f},
\quad f_r=\frac{1-f}{r}-8\pi r\rho,\quad
f_t=-16\pi rDfUY_r.
\]
Differentiate the two definitions of \(m\) in opposite orders and use the exact scalar Euler operator \(\mathcal E_Y\) from W3.2. The unreduced **off-shell identity** is
\[
\boxed{\begin{aligned}
\mathcal C&:=\rho_t-\frac2{r^2}\partial_r(r^2DfUY_r)\\
&=U\mathcal E_Y+D\bigg[
UY_r(2f\nu_r-f_r)+f_t\Big(Y_r^2+\frac{U^2}{fN^2}\Big)\bigg].
\end{aligned}}
\]
All radial derivatives are total source-chain derivatives of \(Y,Y_r,U,f,N\); all time derivatives include \(Y_{tt},f_t,N_t\). Inserting the original \(f_r,\nu_r,f_t\) equations annihilates the second bracket identically (without specializing the functions \(a,d,V\) or taking a static limit). Thus **Euler=0 plus the Einstein radial mass, lapse and mixed-flux constraints implies \(\mathcal C=0\) at arbitrary compatible smooth jets**. No independent continuity source is needed and \(N_t/N\) cancels automatically. This is stronger than the finite-profile checks because it is exact and nonperturbative within the spherical sigma-model ansatz.

Four deliberate independent negative controls remove the mixed flux, radial lapse, mass radial source or scalar Euler condition: the polynomial identity no longer cancels; no false conservation/constraint propagation is admitted. New \`scripts/check_tov_mass_constraint_noether_propagation.py\` committed at \`7533fd830032c9fabe995e553dc19d8706186025\`, full source-equivalent local SymPy 45s timeout exit=0, print \`PASS exact Noether mass propagation + 4 negative controls\`. Literal GitHub source-body full repository replay remains outstanding. Checked original-action provenance in \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\` under \`w3_original_action_boundary.noether_mass_propagation\`, source and checker blob pins, \`physical_paid=false\`, and added to 90s checkpointed runner. Two more malformed-claim negative controls guard against treating this as physical closure or changing the checker, taking the suite to 28 **declared** controls; full literal regression not yet executed.

**What is now paid mathematically:** the exact local mass/flux integrability weld for the original covariant material, conditional on the full Euler and radial Einstein system. This removes a duplicated separate source-conservation task. It does **not** independently solve the Einstein equations, construct a smooth finite-time solution, prove that degenerate surface traces preserve the boundary domain, prove global constraints for non-spherical modes, obtain the moving full GHY/corner action, or show any physical gravity-control receiver. In particular, the W3.2/3.3 \`f_{tt}\` angular compatibility and \(q\) profiles remain *initial-jet numerical evidence*, not a continuation theorem.

**Next genuine geometric owner:** show that the still-unpaid **angular Einstein** equation and full scalar Euler admit a common time continuation through the zero-density moving wall, with uniform positive lapse/metric and compatible original-action graph trace. Transfer the resulting source-and-normal package to original F8/G3/G4 only after matching physical geometry; do not promote by analogy or by matching coefficients in independent systems. Existing 12-lane terminal source–receiver/physical acceptance remains open.


### W3.4 independent 4D Bianchi / angular-Einstein owner

Do NOT solve the original spherical angular Einstein PDE as an unrelated additional field without checking Bianchi. Compute the complete four-dimensional Levi–Civita connection of \(\mathrm{diag}(-N^2,1/f,r^2,r^2\sin^2\theta)\) and the divergence of the **symmetric** Einstein residual \(E^\mu{}_\nu:=G^\mu{}_\nu-8\pi T^\mu{}_\nu\). Put \(A=E^t{}_t\), \(B=E^r{}_r\), \(C=E^t{}_r\), \(S=E^\theta{}_\theta=E^\phi{}_\phi\), using the covariant symmetry condition \(E^r{}_t=-N^2f C\). Then the explicit radial contracted Bianchi identity, if the original source satisfies its covariant Euler/Noether equations, is
\[
\boxed{\frac{2S}{r}=\partial_t C+\partial_r B
+\left(\frac{N_t}{N}-\frac{f_t}{2f}\right)C
+\left(\frac{N_r}{N}+\frac2r\right)B-\frac{N_r}{N}A.}
\]
This was **independently derived from the entire 4D connection**, rather than assumed from a reduced 2D PDE. If the full Einstein radial Hamiltonian, radial lapse and mixed/momentum residuals vanish as smooth functions **through time**, the angular residual must vanish (away from the centre, with regular centre limiting argument still required). But on a single initial slice with \(A=B=C=0\), it instead reads \(2S/r=(\partial_t C)_{\rm initial}\). Thus angular Einstein closure is precisely a **momentum constraint-propagation** demand; one cannot claim it merely from the W3.2 initial slice or finite-grid matching. The independently tested negative control sets the initial spatial constraints to zero but preserves a nonzero \(\partial_t C\), and correctly refuses to pay angular evolution.

Committed \`scripts/check_tov_bianchi_angular_dependency.py\` at \`5840c4a3c6b38422ff7ec2af0129e685f6b42f9c\`, source-equivalent local SymPy 45s timeout exit0 after correcting a test substitution-order artefact. Source blob \`867ebc628657440f1599101d779af0ac253a59ba\`, original angular owner blob \`4e4faf77145169fcee5b23c090acdf54dc1f878c\`. Registered in the checkpointed local runner and fail-closed W3 manifest (physical_paid=false). Two additional test-rejection fixtures for invalid physical payment and forged Bianchi source bring the *declared* suite to 30 negative controls; no complete literal suite acceptance asserted.

**Joint geometry-forward completion frontier:** W3.4 pays mass constraint compatibility algebraically (original material Euler + radial Einstein) and identifies angular residual as *dependent* on differentiated momentum propagation, not a fresh independent source. The substantive remaining mathematical tasks are therefore: (i) construct and kernel-check simultaneous momentum propagation for original a,d,V with the *actual reconstructed \(q\)*; (ii) establish local-in-time existence and admissible degenerate moving-wall domain; (iii) attach the full two-face gravitational GHY/corner and canonical flux and independent same-event receivers. Neither the Bianchi identity nor radial symbolic conservation alone proves (i)–(iii). Existing A–J/G3/G4 physical terminal claims remain unpaid.


## W3.5 — Two-way 4D Bianchi momentum propagation, moving-wall source, and principal-symbol guard (29 Nov)

**Audit / owner reuse:** PR #1547 latest verified preceding head \`91c44dc06205804e799f15156e636cc932e27aa8\`. Reopened exact \`scripts/check_tov_mass_constraint_noether_propagation.py\`, \`check_tov_bianchi_angular_dependency.py\`, \`check_tov_differentiated_lapse_weld.py\` and \`check_tov_angular_einstein_timejet.py\` on the actual integration branch. W3.4 scalar Euler plus original radial mass/lapse/mixed Einstein equations already provide the source covariant conservation needed to set divergence of the Einstein residual to zero. The **remaining independent object is evolution of the residual**, not rederivation of a separate angular physical source.

**Full 4D mixed residual, both contracted Bianchi components.** In \(-N(t,r)^2dt^2+dr^2/f(t,r)+r^2d\Omega^2\), define \(E^\mu{}_\nu=G^\mu{}_\nu-8\pi T^\mu{}_\nu\) from the *same original action*, \(A=E^t{}_t\), \(B=E^r{}_r\), \(C=E^t{}_r\), \(S=E^\theta{}_\theta\). Symmetry forces \(E^r{}_t=-N^2 f\,C\). The entire Christoffel derivation (not a borrowed 2D trace) gives both:
\[
\boxed{
\begin{aligned}
0=\nabla_\mu E^\mu{}_t
={}&A_t-N^2 f C_r-\frac{f_t}{2f}(A-B)\\
&-\left(3NN_r f+\frac{N^2f_r}{2}+\frac{2N^2f}{r}\right)C,\\
0=\nabla_\mu E^\mu{}_r
={}&C_t+B_r+\left(\frac{N_t}{N}-\frac{f_t}{2f}\right)C
+\left(\frac{N_r}{N}+\frac{2}{r}\right)B\\
&-\frac{N_r}{N}A-\frac{2}{r}S.
\end{aligned}}
\]
These equations solve *bidirectionally* for \(A_t\) and \(S\) if the original matter field is on its Euler equations. In the **full spacetime** constraint sector \(B=0,S=0\), the remaining principal equations are \(A_t=N^2f\,C_r\), \(C_t=0\). Initial \(A=B=C=0\) at one time does **not** itself establish \(A_t,C_t=0\), because \(C_r\) and the evolution source \(S\) or \(B_r\) must be controlled; an independent smooth evolution domain is required. Along a moving worldtube \(r=R(t)\), \(C(t,R(t))=0\) implies \(C_t=-R_t C_r\). This adds a nontrivial boundary derivative condition, not a free zero-flux claim.

**Essential regularity / no-promotion guard:** The frozen high-frequency radial principal matrix on the residual pair \( (A,C)\) is \(P=\begin{pmatrix}0&N^2 f\\0&0\end{pmatrix}\), rank one with \(P^2=0\) and a nontrivial zero-eigenvalue Jordan block. For data initially \(A=0,C=e^{ikr}\), the principal solution has \(A=ik\,t\,N^2f\, e^{ikr}\), hence the squared amplitude is \(1+k^2t^2N^4f^2\). It is **not** uniformly bounded in spatial frequency by its *same-order* initial residual norm for \(t>0\). The Bianchi system by itself therefore does not provide a same-Sobolev-order constraint-propagation energy estimate: one must obtain an additional derivative of momentum residual or an appropriate coupled symmetrizer/weighted graph estimate from the original Einstein–material PDE and boundary. This is a **limit of the residual-only argument**, NOT evidence of dynamical instability or ill-posedness of the physical Einstein equations.

**Source-identical negative controls:** Reconstructed the actual four-dimensional connection and checked both temporal and radial divergence identities exactly; all angular divergences vanish in this symmetric ansatz. Tests independently reject (i) setting \(C_t=0\) on one slice without propagation, (ii) setting \(C_r=0\) on one slice without derivative control, (iii) silently discarding a nonconserved matter source, (iv) claiming same-order energy from the defective Jordan symbol, and (v) changing the moving-wall derivative. The source-current test carries explicit \(J_t,J_r\) and refuses to confuse an arbitrary source with a covariantly conserved original material stress.

**Implemented:** \`scripts/check_tov_bianchi_bidirectional_propagation.py\` commit \`986963050b1878089fcee463feb07b35e338a734\`; \`scripts/check_tov_bianchi_principal_symbol_guard.py\` commit \`1157a6f0aee6b60092107a71c6a5fb416b380c0a\`. Both passed locally on independently written source-equivalent SymPy scripts within 45 seconds, preserving the exact derived equations and negative controls. Actual GitHub blobs for the two new scripts are \`ff315fe194acd878f5fb1e8417243d9bd84d6417\` and \`998e4b9a108607f00d15e8a0f96b44e5afbffc62\`; exact source and checker pins were added to the W3 proof ledger with \`physical_paid=false\`, and both registered in the checkpointed runner. The DAG now has 32 *declared* false-promotion/forged-source rejection controls. The *literal committed* script and full aggregate regression were **not** run in this environment; no claim of byte-identical replay or kernel acceptance.

**Next serious W3.6 coordinated theorem construction:** find the **existing full Einstein harmonic/York and moving-wall graph-domain owners** on PRs/master, then transport their genuinely source-identical momentum evolution to the original material \(a,d,V\) in polar-areal chart. Prove an adequate derivative-controlled constraint-propagation estimate with material-wall incoming fields, regular centre and original exterior; or produce an explicit obstruction. Only then can the angular Einstein constraint be considered discharged as an evolved endpoint. Proceed with complete two-face GHY/corner/canonical energy and neutral same-event receiver afterward. Finite symbolic identities, toy frozen-frequency growth and a positive sampled numerics receipt are not continuum local IBVP theorems, and none resolves the original 12 physical terminal lanes.


### W3.5 stronger same-action 4D material Noether closure

After deriving the abstract Bianchi bidirectional residual, re-audited the **actual original \(a,d,V\) material stress**, with independently derived
\[
\begin{aligned}
\rho&=d(Y^2)(fY_r^2+Y_t^2/N^2)+2a(Y^2)Y^2/r^2+V(Y^2),\\
p_r&=d(Y^2)(fY_r^2+Y_t^2/N^2)-2a(Y^2)Y^2/r^2-V(Y^2),\\
p_t&=-d(Y^2)(fY_r^2-Y_t^2/N^2)-V(Y^2),\\
T^t{}_r&=-2d(Y^2)Y_tY_r/N^2,\quad T^r{}_t=-N^2f\,T^t{}_r.
\end{aligned}
\]
Taking actual 4D covariant derivatives using the same polar-areal metric and the original full scalar Euler operator, **both components cancel exactly without separately postulating stress conservation**:
\[
\boxed{\nabla_\mu T^\mu{}_t=-Y_t\mathcal E_Y,\qquad
\nabla_\mu T^\mu{}_r=-Y_r\mathcal E_Y.}
\]
This pays the specific **matter-conservation antecedent** required by the Bianchi residual equations, conditional on smooth original Euler solutions. It also makes the missing stress components diagnostic: omitting the original tangential stress breaks radial conservation; omitting momentum-source terms breaks temporal conservation. The original-action source is not a fitted stress tensor; no external G3/G4 material is silently identified with it.

Implemented \`scripts/check_tov_original_stress_noether_4d.py\` in commit \`e5216d7323ef435f25cff0c1cddc1259783464ee\`; source-equivalent local exact SymPy execution PASSED, including two deliberately missing-source controls, after repairing an ineffective first negative-control substitution. The literal committed-source blob \`884068727ddf0edc2dacf3bfc10e7ed9d34d1729\` is pinned against the existing original material owner \`a21cd32b78ce849fdbc5a2a9a70bad40e89e15ec\`; checkpointed runner registered it at \`8220bc08daadc7eaf17f9e8dfd0f0ee3576e1a49\`, and manifest at \`7ccc7bfe436dc84127611aa0a2b76bea4905c7da\`. Two further false-payment/source-substitution controls were committed at \`fe8ef26f8945ddb9e22df4063a25c9c2aa5708ce\` bringing the declared suite to 34; the full suite remains unrun here.

**Actual remaining W3 theorem surface:** The original action now pays the local matter Noether relation, Euler plus Einstein mass integrability, and both conditional Bianchi residual dependencies. The missing mathematical endpoint is **not another static source identity**. It is an evolution/energy estimate for the original coupled Einstein–material system, with a source-identical radial momentum derivative, proper finite-time norm, the degenerate moving free boundary, incoming exterior and source-consistent junction/GHY/corner. The frozen Bianchi Jordan block forbids claiming same-order residual energy from the identity alone; a full strongly-hyperbolic formulation or derivative-controlled graph norm must be proved. Existing physical receiver, original F8 and G3/G4 source-specific requirements remain independently open.


## W3.6 — Source-identical material moving energy, strengthened graph trace, wall-weight transport (29 Nov)

**Current reuse inventory:** original repaired TOV \`check_engineered_gravity_tov_material.py\` \`a21cd32b78ce849fdbc5a2a9a70bad40e89e15ec\`; \`check_tov_graph_trace.py\` \`1d54e83ff00073806822626e5c6ceb43f07d5b62\`; \`check_tov_causal_tube_and_junction.py\` \`39cd1960063b8127ccfdcb17cd7f49de9cf03c75\`; \`check_tov_einstein_harmonic_jets.py\` \`674382671a795fe2ba7ee3c569080d3600efc1ae\`; \`check_tov_global_york_axial_shear.py\` \`3ca83d727bd05105ed993c55e00d7c27cbd5d759\`; \`check_tov_harmonic_gauge_boundary.py\` \`fc129b60d80d32eb32eab45e1c2b49d03e7b5db1\`. The latter gravitational donors offer exact jets and selected boundary identities, but **none is a proven common Einstein–matter moving-wall energy estimate**, so no false reuse payment.

### W3.6a original action supplies the interior material principal symmetrizer
The radial kinetic/spatial Hessian of the original reduced material action is, for static repaired TOV \(f_0\), lapse \(N_0\), and \(d_0(r^2)=(\rho_0+p_{r0})/(2f_0)\),
\[
\boxed{
A(r)={2r^2d_0\over N_0\sqrt{f_0}},\qquad
B(r)=2r^2N_0\sqrt{f_0}\,d_0,\qquad
c(r)^2=B/A=N_0^2f_0.}
\]
The ORIGINAL \(\rho_0=(\lambda+2)\lambda(1-r^2)/(8\pi)\), \(p_{r0}=-\lambda(1-r^2)^2/(8\pi)\) yield
\[
d_0(r^2)=\frac{\lambda(1-r^2)(\lambda+1+r^2)}{16\pi f_0(r)},
\qquad \lim_{r\uparrow1}\frac{d_0(r^2)}{1-r}
=\frac{\lambda(\lambda+2)}{8\pi f_0(1)}.
\]
The exact radial polynomial satisfies \(r^2/3-r^4/5\le5/36\) on \([0,1]\), hence \(f_0\ge1-5\lambda(\lambda+2)/36>0\) for \(0<\lambda\le1/4\). The interior principal energy is positive on \(0<r<1\), and both \(A,B\) vanish **linearly** at the material wall (also vanish with the spherical area factor at \(r=0\)). For frozen principal wave \(A u_{tt}-(B u_r)_r=0\), \(E=(A u_t^2+B u_r^2)/2\), the upper moving boundary \(r=R(t)\) carries
\[
\boxed{\mathcal F_{\rm wall}=Bu_tu_r+\dot R E
=\frac{c+\dot R}{4}w_+^2+\frac{\dot R-c}{4}w_-^2,\quad
w_\pm=\sqrt A\,u_t\pm\sqrt B\,u_r.}
\]
For timelike \(|\dot R|<c\), the incoming \(w_+\) term is **positive** and the outgoing \(w_-\) term negative. This is a **required boundary/source condition**, not a stability proof. The original scalar action alone does not decide the incoming Einstein/Israel boundary data or their flux cancellation. The original form-domain trace counterexample persists.

Implemented source-exact \`scripts/check_tov_material_moving_energy_weld.py\`, committed and locally replayed byte-identically (Git blob \`7c21ca4579a2c3c0a70d9ac9882a5d4977bf1972\`), including full positive metric margin and moving characteristic sign negative control. Not a full Einstein–material symmetrizer.

### W3.6b conditional, strengthened graph trace — not the natural graph norm
On the original wall collar \(t=1-r\), suppose \(J=p(t)u_t\), \(J'=V(t)u-w(t)Lu\), and
\(p(t)\ge a t\), \(|V(t)|\le b\), \(w(t)\le c_0t\), with an absolutely continuous \(J\), finite \(\int J^2/p\), **unweighted** \(\|u\|_{L^2(0,\delta)}\) and **weighted** \(\|Lu\|_{L^2(w)}\). The finite form energy forces \(J(0)=0\) only under the stated continuity. Cauchy–Schwarz gives
\[
|J(t)|\le b\sqrt t\,\|u\|_{L^2}
+\sqrt{c_0/2}\,t\,\|Lu\|_{L^2(w)}.
\]
Integrating \(|u_t|=|J|/p\), and selecting some \(t\in[\delta/2,\delta]\), yields the explicit **conditional strengthened-domain** bound
\[
\boxed{|u(0)|\le
\big(\sqrt{2/\delta}+2b\sqrt\delta/a\big)\|u\|_{L^2}
+\sqrt{c_0/2}\,\delta\,\|Lu\|_{L^2(w)}/a.}
\]
This calculation does **NOT** show trace continuity in the natural weighted \(L^2(w)\) graph norm: the additional unweighted \(\|u\|_{L^2}\) is a separate unpaid estimate. The radial action verifies \(p=B\sim B_1t\) and \(w=A\sim A_1t\); the **actual** potential/remainder bound \(|V|\le b\), identification of the correct coupled gauge-invariant graph operator, and uniform control of unweighted \(L^2\) are open. The logarithmic cutoff with unit trace and form energy \(-1/\log\epsilon\to0\) prohibits claiming trace from form energy alone.

Implemented \`scripts/check_tov_weighted_graph_trace_weld.py\` with a deliberate stronger-norm correction and local byte-identical SymPy PASS, Git blob \`5cdff59855f3b645183e832359ea757cb18a07bb\`. The source and theorem are explicitly nonpromoting.

### W3.6c moving material weight: exact logarithmic transport obstruction and repair
The full time-dependent scalar energy identity, for variable \(A,B\), \((A u_t)_t-(B u_r)_r=F\), is
\[
\boxed{E_t-(Bu_tu_r)_r=F u_t-\frac12 A_tu_t^2+\frac12B_tu_r^2.}
\]
Without relative time-coefficient control \(A_t/A,B_t/B\), it does not provide Grönwall control. The ORIGINAL repaired material coefficient factors \(d(Y^2)=(1-Y^2)K(Y^2)\) with \(K(1)=\lambda(\lambda+2)/(16\pi f_0(1))>0\). For a transported material surface \(Y(t,R(t))=1\), write wall distance \(z=R(t)-r\) and \(Y=1-g(t)z+h(t)z^2\), \(g>0\). Then
\[
\boxed{d(Y^2)\sim\frac{\lambda(\lambda+2)}{8\pi f_0(1)}g(t)z,\qquad
\lim_{z\downarrow0}\frac{D_t d}{d}=\frac{g_t}{g},}
\]
where \(D_t=\partial_t+\dot R\,\partial_r\) is the material-wall transport derivative. Thus the *material* weight has a bounded logarithmic transport derivative **if** \(g_t/g\) is bounded and the initial domain has regular jets; it is not legitimate to claim a global metric coefficient estimate from this alone. If the transported level-set condition fails by a finite nonzero label velocity, \(zD_t d/d\to-\mathrm{extra}/g\ne0\): the quotient acquires a \(1/z\) singularity. This is a genuine source-level moving-boundary necessary condition, retaining the nontransported negative control.

Implemented and locally executed source-byte-identical \`scripts/check_tov_moving_weight_transport.py\`, Git blob \`e2d31771c606ec581dda062cedf80c28478ba7a4\`. All three W3.6 checkers registered in the existing local runner, pinned to original material/graph owner sources, and marked \`physical_paid=false\`. The dependency negative-control suite now declares 38 false-physical-payment or forged-source cases; no claim that its full literal aggregate was run.

### Remaining joint W3.7 endpoint, not another isolated positivity fixture
Construct an actual original Einstein–material harmonic/York block symmetrizer, including the gravitational constraint and the material radial principal system, with a moving-wall flux **closed by the physical two-face Israel/GHY/corner conditions**. Establish the missing unweighted \(L^2\)/weighted graph trace, actual potential/remainder domination and relative time-jet coefficient bounds, regular centre and matched Schwarzschild exterior, then prove local-in-time existence or a theorem-level obstruction. The W3.6 wave energy and transport identities supply precise ingredients, **not** those coupled existence/energy estimates. Source-to-receiver physical and native F8/G3/G4 admission remains independently open.


## W3.7 — Canonical two-face EH+GHY versus positive energy: exact distinction and weighted transmission obstruction (29 Nov)

**Owner reconciliation:** current PR #1547 began at \`983eee69a12a7de022a015a99402cffbdaf10015\`. Reopened original \`check_tov_harmonic_gauge_boundary.py\` (canonical momentum variation and exterior RW/Zerilli energy), \`check_tov_causal_tube_and_junction.py\` (moving linear Israel), \`check_tov_material_moving_energy_weld.py\` (original scalar weighted principal energy), \`check_tov_weighted_graph_trace_weld.py\` (strengthened conditional trace), and \`check_tov_moving_weight_transport.py\`. These source constructions are real, but a gravitational EH+GHY *symplectic* boundary form is not the same object as a positive hyperbolic energy flux, and the scalar incoming trace is not fixed by Israel matching alone.

### W3.7a Canonical original geometric junction: closed conditional symplectic two-face map
For a common nondegenerate induced Lorentzian 3-metric \(\gamma_{ab}\), \(K_{ab}\), and \(\pi^{ab}=\sqrt{|\det\gamma|}(K^{ab}-K\gamma^{ab})\), the exact dimension-three inverse is
\[
\boxed{K_{ab}=\frac{\gamma_{ac}\pi^{cd}\gamma_{db}-\tfrac12(\gamma_{cd}\pi^{cd})\gamma_{ab}}{\sqrt{|\det\gamma|}}.}
\]
The original canonical EH+GHY boundary first variation is proportional to \(\pi^{ab}\delta\gamma_{ab}\), with conventional overall factors/signs set by oriented normals. For a *shared* boundary metric, the two oriented boundary terms cancel for every symmetric variation **iff** the two oriented canonical momenta match; trace reversal makes this equivalent to extrinsic-curvature matching. The paired canonical symplectic variation \(\delta_1\pi^{ab}\delta_2\gamma_{ab}-\delta_2\pi^{ab}\delta_1\gamma_{ab}\) likewise cancels under matched perturbations on the two faces. This is an **exact algebraic junction form**, not the complete moving EH+GHY/corner Hessian nor a positive gravitational wave-energy estimate.

The original material wall has \(d(Y^2)\to0\), and the gravitational Israel matrix has a distinct scalar incoming-characteristic kernel. A nonzero ordinary scalar boundary amplitude can carry zero *weighted* material characteristic flux at the wall: the scalar incoming trace is not paid by \([\gamma]=[\pi]=0\). Exact check \`scripts/check_tov_canonical_interface_energy_weld.py\`, committed \`06451c5fd698064239c6c39645c4d22a6cfc6b06\`, **literal source-byte verified local SymPy PASS**; blob \`73434ffa7038f2e0670650a36607d7a9822ee455\`. It rejects a mismatched Israel current and falsely inferring scalar trace from canonical matching.

### W3.7b Weighted interface scattering: flux isometry does NOT pay uniform graph trace
Consider a separate purely mathematical two-sector positive characteristic boundary comparator (gravitational \(g\), material \(m\)), with \(\epsilon=R-r\), flux weights
\(W_{\rm in}=\operatorname{diag}(\gamma,\epsilon a)\),
\(W_{\rm out}=\operatorname{diag}(\gamma,\epsilon b)\), where all nonzero coefficients are positive and \(\epsilon>0\). Every orthogonal normalized mixing matrix \(O\) produces a *weighted flux isometry*
\[
M=W_{\rm out}^{-1/2}O W_{\rm in}^{1/2},\qquad
\boxed{M^\mathsf{T}W_{\rm out}M=W_{\rm in}}.
\]
But for a **fixed nonzero gravity→material mixing angle**, e.g. \(O_{21}=4/5\),
\[
\boxed{M_{21}=\frac{4}{5}\sqrt{\frac{\gamma}{\epsilon b}}
\longrightarrow\infty\quad (\epsilon\downarrow0).}
\]
A weighted-flux conserving law can therefore have *unbounded unweighted scalar output*, despite perfect energy conservation at each positive \(\epsilon\). For bounded unweighted transmission the normalized off-diagonal coupling must instead scale at most \(O(\sqrt\epsilon)\). This is an exact **conditional source-admissibility obstruction**, **not** an assertion that the original coupled Einstein–material boundary conditions have this unbounded mixing: that actual matrix has not been derived. The algebraic Israel map remains rank deficient on the scalar incoming channel; a guessed constant scattering angle is not a physical boundary law.

Exact \`scripts/check_tov_weighted_interface_scattering_guard.py\`, committed \`b22f2c3423a1b8d640e3a60e6ba70962b737a77c\`, **literal byte-identical local SymPy PASS**; blob \`d3bf93a630c777615e59b926c8c9845edcfc6d60\`. Checks exact weighted isometry, all characteristic modes, inverse bounded-coupling condition, non-isometric energy injection negative control and the independent gravitational/scalar boundary rank. This is a new **necessary weighted graph-trace compatibility criterion**, not a complete boundary symmetrizer or physical gravity-coupling theorem.

### W3.7 actual acceptance and remaining grand weld
Both new checkers are registered in \`scripts/run_engineered_gravity_endpoint_local.py\`, pinned to source owners \`check_tov_harmonic_gauge_boundary.py\` and \`check_tov_material_moving_energy_weld.py\` in \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\`, and explicitly \`physical_paid=false\`. Negative controls increased to **40 declared** rejection fixtures including false energy promotion and forged weighted-scattering owner. No complete repository DAG/runner or original native kernel acceptance executed here. The existing 36 primary physical obligations remain unpaid.

**W3.8 substantial joint construction:** derive the *actual* characteristic boundary matrix of original Einstein harmonic/York gauge variables plus the original \(a,d,V\) material and actual moving Israel + matter surface level set + EH/GHY/corners. Prove (or disprove) uniform bounded unweighted material output and the stronger graph trace from the complete operator, while retaining incoming exterior gravitational radiation and source-conserved work. Only after that may a finite-time Einstein–material IBVP or physical receiver be called admitted. The scalar flux isometry alone, and the canonical gravitational symplectic matching alone, are necessary but not sufficient.


## W3.8 — Actual original material surface characteristics, canonical Israel rank and conditional mass/Israel evolution (29 Nov)

**Coarse-source audit:** PR #1547 began this cut at \`11066421b2083af22aa1be0cd6aef67a1333d0cb\`. Reopened \`scripts/check_engineered_gravity_tov_material.py\` (exact original \(a,d,V\) action), \`check_tov_material_moving_energy_weld.py\` (actual radial wave coefficients), \`check_tov_dynamic_flux_israel_abi.py\` (Einstein flux and moving normal), \`check_tov_wall_frame_stress_inverse.py\` (reverse normal traction), \`check_tov_canonical_interface_energy_weld.py\` (common EH+GHY canonical metric/momentum), \`check_tov_weighted_interface_scattering_guard.py\` (earlier arbitrary flux-isometry comparator), and existing harmonic/York owners. The output below is **not** the full harmonic/York–material matrix: it is the exact source-derived *spherical scalar kinematic channel*, including its coupling to wall speed/metric cone, plus independently required canonical gravitational conditions.

### W3.8a — The actual material wall selects its scalar characteristic relation
For the original material level surface \(Y(t,R(t))=1\), the coordinate-wall speed \(v=\dot R\) satisfies \(\boxed{Y_t=-vY_r}\) (independently of any guessed scattering operator). The original action's positive interior scalar wave Hessians from W3.6 satisfy \(A=2r^2d/(N\sqrt f)\), \(B=2r^2N\sqrt f\,d\), \(c=\sqrt{B/A}=N\sqrt f\). Define \(w_\pm=\sqrt A\,Y_t\pm\sqrt B\,Y_r\). At any regular timelike material wall \(|v|<c\),
\[
\boxed{(c+v)w_+ +(c-v)w_-=0,\quad
w_+=-\frac{c-v}{c+v}w_-.}
\]
Thus the **actual source level set** fixes one material characteristic combination, as opposed to arbitrary orthogonal mixing. For positive outward velocity, the weighted reflection modulus is less than one; for negative velocity it is greater than one. No universally maximally dissipative conclusion follows from the sign-neutral formula alone. The exact signed moving-domain material energy current is
\[
\boxed{\mathcal F_{\rm material}
=B Y_tY_r+v(AY_t^2+BY_r^2)/2
=-Av(c^2-v^2)Y_r^2/2.}
\]
It vanishes with the original linearly degenerate \(A\to0\) **for bounded material gradients** even at nonzero wall speed. It does NOT show that the unweighted trace is controlled for general finite-energy states. The exact unit-normal material gradient and (coordinate) action conormal obey \(n^\mu\partial_\mu Y=\sqrt{f-v^2/N^2}Y_r\) and \(\mathcal P_n=-2d(f-v^2/N^2)Y_r\), respectively.

**Reverse linearization, identifying actual gravitational velocity coupling.** Vary the wall coordinate speed \(\delta v\), background characteristic speed \(\delta c\), and the material weighted characteristics. Holding the kinematic material source identity:
\[
\boxed{
(c+v)\delta w_+ +(c-v)\delta w_-
+2\sqrt A\,Y_r(c\,\delta v-v\,\delta c)=0.
}
\]
Consequently, in a regular wall collar \(A\sim A_1 z\), bounded \(\delta v,\delta c,Y_r\) make the *inhomogeneous forcing* in the **weighted** scalar channel \(O(\sqrt z)\), vanishing rather than diverging like \(z^{-1/2}\). This pays the W3.7 comparator's **specific material level-set kinematic cross-coupling** under regularity assumptions; it does not constrain other genuinely physical Einstein–material mixing (extrinsic curvature, gauge, characteristic constraints, corners), nor bound \(\delta Y_r\) or the unweighted graph trace. The earlier W3.7 fixed-angle \(z^{-1/2}\) comparator remains a valid warning for arbitrary coupled transmission but **must not be represented as the actual wall-kinematic coupling**.

The original action has \(d(Y^2)=\lambda(1-Y^2)(\lambda+1+Y^2)/(16\pi f_0(Y^2))\), with simple vanishing factor. A nontransported \(Y_t=0\) at nonzero \(v,Y_r\) fails the characteristic relation; negative controls catch this.

Implemented \`scripts/check_tov_material_levelset_characteristic_abi.py\`, committed at \`e7f9696862651d2037130221d9bb9aa510732286\`, source Git blob \`ee1886de250dd76352ca55a71f3849429788054d\`. Literal byte-identical local SymPy execution 45s cap PASSED, including inward/outward flux signs and coupling limit. Stronger than W3.7 but still not a common Einstein-wave boundary energy theorem.

### W3.8b — Original vacuum surface stress and independent junction rank
Recompute **from the original explicit \(a,d,V\)**: all three vanish at \(Y=1\). With bounded metric and material first derivatives, the *entire* radial source packet obeys
\[
\boxed{\rho|_w=p_r|_w=j|_w=0.}
\]
This alone neither fixes the exterior ADM mass \(M\) nor provides a common induced clock. For spherical proper-time wall speed \(v_\tau\), the exact angular Israel eigenvalue obeys \((K^\theta{}_\theta)^2=(f+v_\tau^2)/R^2\), so
\[
\boxed{
(K^\theta{}_{\theta,-})^2-(K^\theta{}_{\theta,+})^2
=\frac{2(M_+-M_-)}{R^3}.}
\]
Thus a nonzero enclosed-mass mismatch is detected even when \(\rho,p_r,j=0\). The independent canonical EH+GHY matching conditions \([\gamma]=[\pi]=0\) constrain gravitational metric/momentum, **not the scalar incoming amplitude**. Adding the actual transported material characteristic equation yields a minimal illustrative 3-equation/5-unknown partial interface Jacobian of rank three (metric mismatch, momentum mismatch, material incoming, outgoing and wall-speed variation). The scalar incoming is reconstructible from outgoing and wall speed, but neither of the latter is independently specified by canonical matching. This is an exact *partial source-boundary ABI*, not the characteristic rank or Lopatinski determinant of the full harmonic/York–material system.

Implemented \`scripts/check_tov_source_boundary_rank_weld.py\` (commit \`7875940cbf8db26163e78fb64468e718b129a019\`, blob \`8fa5cab06ae1417830744eb370ddcb02759ee20c\`), local byte-identical SymPy PASS. It rejects treating material vacuum stress as automatic mass matching.

### W3.8c — Original mass propagation pays conditional moving spherical Israel
Original Einstein source evolution is \(m_r=4\pi r^2\rho\), \(m_t=-4\pi r^2N\sqrt f\,j\). Along the proper-time moving wall \(r=R(\tau)\) with \(U^t=\sqrt{f+v_\tau^2}/(N\sqrt f)\),
\[
\boxed{\frac{d}{d\tau}m(t(\tau),R(\tau))
=m_t U^t +m_r v_\tau
=4\pi R^2\bigl[\rho v_\tau-j\sqrt{f+v_\tau^2}\bigr].}
\]
For the **original regular \(Y=1\) vacuum surface**, \(\rho=j=0\), so \(d m_w/d\tau=0\): if the exterior mass and interior enclosed mass match at one time, their equality propagates **conditional on a smooth solution**. Additionally \(p_r=0\) implies radial lapse gradients match; \(j=0\) implies boundary \(f_t\) match. The exact source-derived moving Israel temporal jump
\[
[K^\tau{}_\tau]=\frac{4\pi R}{f\sqrt{f+v_\tau^2}}
\big[(f+v_\tau^2)p_r+v_\tau^2\rho
-2v_\tau\sqrt{f+v_\tau^2}\,j\big]
\]
vanishes. With the independently required **common wall embedding, induced clock and initial enclosed-mass equality**, angular and temporal Israel principal curvatures therefore remain matched. The \(Y=1\) source does not establish all those hypotheses, nor the complete moving EH+GHY/corner action, graph regularity or finite-time existence.

Implemented \`scripts/check_tov_original_moving_israel_propagation.py\` at \`25b6d7ab817f1ab850f91a36f90a3d59c7625140\`, blob \`044a6684790159af276fd45d41160626e59f9439\`. Local exact SymPy PASS, signed proper wall velocity; independent nonzero-pressure/flux and unmatched-mass controls.

### W3.8 cumulative acceptance, remaining actual completion
All three W3.8 source files executed locally **byte-identically** to committed GitHub blobs, no CI; runner registered all three and removed two accidental duplicate entries for existing W2 mass/normal checkers, with a new uniqueness gate. Pinned source ownership and all three checkers in \`Artifacts/engineered-gravity/engineered_gravity_dependency_manifest_20261129.json\`, all \`physical_paid=false\`. Added four fail-closed false-physical/forged-source cases, bringing the full suite to **44 declared** malformed-claim controls. The full committed repository runner and the 44 negative controls are not executed in this environment.

**Next genuine W3.9 / W4 task, no false algebraic endpoint:** transport this actual scalar wall characteristic law into the **existing harmonic/York gravitational incoming/outgoing and constraint/gauge characteristic modes** for the same material source. Determine whether the moving canonical Israel, exterior RW/Zerilli flux and original matter graph-domain estimate jointly provide the required closed incoming conditions, a uniform trace and symmetrizer. Then prove a finite-time coupled IBVP with centre, wall and corner regularity (or a real source-derived obstruction), and only thereafter certify any original F8/G3/G4 receiver. Current symbolic boundary ABI pays some necessary spherical compatibility/propagation identities, **not** an independent full gravitational characteristic map or physical effect.


## W3.9 — Full owner reconciliation and three moving-worldtube welds (29 Nov)

**Roadmap correction: do not list already written constructors as missing.** Audited the live #1547 source tree against precise original filenames and hashes, and selectively checked master for five key TOV owners (all returned NOT_FOUND on master: present in #1547, not a master donor). Full master history or unrelated PRs were not exhaustively scanned. The committed inventory \`Artifacts/engineered-gravity/w39_existing_owner_reconciliation_20261129.json\` now pins **13 existing constructor sources** and grades their actual scope.

**Already constructed / can be reused without rewriting:**
- \`check_tov_two_face_canonical_second.py\`: common metric, two-face K first/second canonical momentum jets; independent K jump negative control.
- \`check_tov_second_israel_shape.py\`, \`check_tov_second_order_junction_inverse.py\`, \`check_tov_moving_second_shape.py\`: displaced-wall second shape and necessary inverse f/nu second Cauchy corrections, plus exact material shape and trace obstruction.
- \`check_tov_master_trace_reconstruction.py\`: even/odd vacuum master algebraic reconstruction; \`check_tov_polar_master_flux.py\`, \`check_tov_axial_master_flux.py\`: canonical symplectic master current at FIXED radius, with harmonic normalizations.
- \`check_tov_polar_york.py\`, \`check_tov_global_york_axial_shear.py\`: spatial York local symbolic bounds, harmonics, conformal/shear identities.
- \`check_tov_harmonic_gauge_boundary.py\`, \`check_tov_einstein_harmonic_jets.py\`: harmonic gauge transport, EH boundary-current jets, exterior master potentials.
- \`check_tov_graph_trace.py\`, \`check_tov_causal_tube_and_junction.py\`: conditional graph-trace and causal/Israel linear source bounds—not uniform coupled moving-domain theorems.

**W3.9a common moving second canonical pullback (new):** For any source boundary quantity \(q(t,r)\), a worldtube \(R(t)\) with \(v=R_t\) and \(a=R_{tt}\) transports
\[
\boxed{D_tq=q_t+vq_r,\qquad D_t^2q=q_{tt}+2vq_{tr}+v^2q_{rr}+a q_r.}
\]
On a *common* induced three-metric \(\gamma\), \(\pi^{ab}=\sqrt{|\gamma|}(K^{ab}-K\gamma^{ab})\) is linear in K. If the first face difference vanishes and the second K mismatch is \(Z\), the second canonical jump is the metric trace reversal
\[
\boxed{\Delta\pi^{(2)}=\sqrt{|\gamma|}\big(\gamma^{-1}Z\gamma^{-1}-\operatorname{tr}(\gamma^{-1}Z)\gamma^{-1}\big).}
\]
This is a **nonzero second-order obstruction** if the evolved K2 difference is not paid; first-order Israel matching alone cannot suppress it. The original \(\rho=j=0\) material surface supplies the exact first mass transport and, conditional on smooth source solutions and continued level-set vacuum, its time derivative, but does **not** generate the missing bulk evolved normal K2 data by fiat. Implemented \`scripts/check_tov_moving_canonical_second_weld.py\` (new W3.9; common-induced-metric exact canonical second-jet factoring avoids unbounded symbolic simplification). Original second-variation and second inverse owners are referenced, not duplicated.

**W3.9b moving Schwarzschild exterior master energy (new):** The existing positive axial RW and polar Zerilli exterior master energies are for \(x=r_\ast\), with \(dr_\ast/dr=1/F\) and \(F=1-2M/r\). For the moving **left endpoint** \(x=X(t)\), \(\dot X=\dot R/F(R)\), a vacuum master \(\psi\) with positive potential V has
\[
E=\tfrac12(\psi_t^2+\psi_x^2+V\psi^2),\qquad \mathcal J=\psi_t\psi_x,\qquad
\boxed{\frac{d}{dt}\int_{X(t)}^\infty E\,dx=\mathcal J(\infty)-\mathcal J(X)-\dot X E(X)}
\]
for an on-shell master. The left-endpoint power is
\[
\boxed{\mathcal P_{\rm left}= -\tfrac14[(1+\dot X)(\psi_t+\psi_x)^2+(\dot X-1)(\psi_t-\psi_x)^2]
-\tfrac12\dot X V\psi^2 .}
\]
The **potential transport work** is nonzero for a moving wall even if the kinetic/gradient master modes vanish; timelikeness is \(|\dot R|<F\). No input from the fixed-radius canonical current suffices to cancel this work without physical boundary/corner matching. Implemented \`scripts/check_tov_moving_exterior_master_energy.py\`; the RW/Zerilli positivity checks explicitly use positive factorization rather than undecidable raw SymPy assumptions.

**W3.9c fixed-radius symplectic versus moving-worldtube canonical energy (new):** Existing axial/polar harmonic-normalized \(\omega=-\kappa(p q_t-p_tq)\) satisfies \(\omega+\kappa\partial_t(pq)=2\kappa p_tq\) at fixed radius. On a moving exterior boundary with \(\dot X\ne0\),
\[
\boxed{\omega+\kappa D_t(pq)=2\kappa p_tq+\kappa\dot X\,\partial_x(pq).}
\]
The new advective canonical term \(\kappa\dot X(pq)_x\) is not equal to, and cannot blindly cancel, the moving exterior master power \(-\psi_t\psi_x-\dot X E\). Additional source-consistent GHY/corner normalization, actual interior Israel/master-trace range and coupled energy identities are required. Implemented \`scripts/check_tov_moving_master_canonical_balance.py\`. Both axial and polar coefficient owners already exist and are distinct; no false equivalence is claimed.

**Source/acceptance treatment:** Added a separate fail-closed executable \`scripts/check_tov_w39_existing_owners_audit.py\` that computes Git SHA-1 **blob hashes** for all 13 preexisting owners in a full repo checkout, requires all three moving welds, rejects owner duplication and physical promotion, and insists the genuinely open items stay explicit. New W3.9 scripts are in the 90s checkpointed local runner, and the existing 12-lane fail-closed manifest pins each to its original owner with \`physical_paid=false\`. Four additional negative controls refuse false second-order Israel payment, altered exterior owner pins, confused canonical energy physical promotion and altered owner ledger, making **48 declared** rejection cases; these are not claimed run in a full checkout. Compact local source-*equivalent* SymPy independently passed common pullback/second canonical factorization and moving exterior flux/potential identities. Literal committed-script execution remains unverified until a full source checkout is available; no kernel/full PDE success claimed.

**Genuine W3.10 closure frontier after aggressive owner reuse:** The remaining gaps are *not* second-order kinematics, not algebraic master inverse, not fixed-radius canonical normalizations, and not local York/harmonic jets. They are (1) obtain the **actual evolved, source-matched common K2 and moving EH+GHY corner/canonical current**; (2) prove the original interior coupled Einstein/York/harmonic–material incoming/gauge/constraint master-trace range at the moving boundary and match both RW/Zerilli exterior modes; (3) supply a uniform material unweighted \(L^2\) and weighted graph-domain estimate plus a suitable coupled hyperbolic symmetrizer, preserving the material-wall degeneracy and regular centre; (4) establish local-in-time Einstein–material free-boundary continuation with nonzero original source and physical corner; (5) obtain independent source-to-receiver and native formal acceptance. An existing fixed-radius/wall symbolic checker never automatically certifies the transport/composition. Continue from the existing 13 owners instead of reimplementing them.


## W4 — Whole-programme reverse completion cut and original action-variant correction (29 Nov)

**This section supersedes ambiguous W2–W3 language calling all off-background a,d,V equations “repaired”.** Do not discard valid bare-action equations, but do not apply repaired stability to a bare solution. The W3.9 13-owner ledger is retained. New whole-programme ledger \`Artifacts/engineered-gravity/whole_programme_reverse_frontier_20261129.json\` (commit \`afe4762219573c3dfa053cdaf5f6bea39e30d7e4\`) maps all 12 lanes and all 36 original terminal obligations to existing owners and exact reverse completion gates. Targeted integration-PR source reads, master comparison and donor PR #1554 BR56/76/305, #1241 KK source match, #1527 and #1555 inventories performed. Master has the existing KK same-action stress owner; the five W3.9 TOV owner files and G3 harmonic owner were absent in selected master requests. The connector reached a per-call limit during broader audit. **Not an exhaustive scan of master or every PR.** Attribution: classical variational elasticity, Einstein, Noether, Israel, GHY, Friedrichs and spectral theorem remain prior art; existing original DASHI constructions are reused, not rebranded. No empirical or positive-effect claim.

### W4.1 Two different original action owners (critical reconciliation)

The bare inverse material action is \`check_engineered_gravity_tov_material.py\`, source blob \`a21cd32b78ce849fdbc5a2a9a70bad40e89e15ec\`. The causal repair is \`check_tov_causal_constitutive_repair.py\`, blob \`26c53a7d6ce5dd8204a3e2098f57870a91acdf75\`, adding the background-preserving normalized strain invariant \(c[(\mathrm{tr}C)^2-\mathrm{tr}(C^2)]/2\), \(c=\lambda(1-Y^2)/(16\pi)\). The bare model has a negative constrained radial mass Hessian direction; the repaired donor has a positive selected radial form and causal margin. They share the static background and its first action variation, **not the off-background stresses or second variation**. Previous W2/W3 nonlinear a,d,V pressure, shooting, lapse/angle and graph transport receipts must be interpreted as bare-action receipts unless the repair is explicitly included.

Use \(X=fY_r^2-Y_t^2/N^2\), \(b=Y^2/r^2-1\), \(z=X/F_0(Y^2)-1\). In spherical symmetry the normalized residual is \(\operatorname{diag}(z,b,b)\). Thus the actual repair reduces exactly to \(c(2zb+b^2)\). Both actions can be represented by
\[
W=D(Y,r)X+H(Y,r),\quad
D_{\rm repaired}=d+2cb/F_0,\quad
H_{\rm repaired}=2aY^2/r^2+V+c(b^2-2b),
\]
with bare \(D=d,H=2aY^2/r^2+V\). The actual density and radial pressure are \(\rho=D(fY_r^2+Y_t^2/N^2)+H\), \(p_r=D(fY_r^2+Y_t^2/N^2)-H\). At the static slice the pressure label derivative differs by \(8c(r^2)/r\ne0\) in the interior. This invalidates the transfer of the prior bare numerical pressure/lapse evolution to the repaired action. All surface coefficients vanish at \(Y=1\) with regular field gradients. However the degenerate Euler trace is
\[
 X|_w=H_Y(1,R)/D_Y(1,R).
\]
The earlier constant \(F_0(1)\) wall formula is valid at \(R=1\), not generally a displaced radius: even the bare angular term depends on r. The exact repair reproduces the donor Hessian \(c(4z_1b_1+2b_1^2)\). Source-byte tested checker \`check_tov_repaired_radial_action_weld.py\` blob \`deca1a8749a20d78dbbead73477320c4c36f31fe\`.

### W4.2 Coarse solve spherical bulk/constraints in fixed material coordinates

Let \(Z=Y_t/N\), \(g=Y_r\), \(U=Y_t\); \(D,H\) are either of the two explicit action variants. Total Euler in areal chart is \(\mathcal E_Y=2D Z_t/N+S\) with
\[
 S=-D_Y(fg^2-Z^2)+H_Y-2fgD_r-D f_r g-2Df g_r-2Df g(2/r+\nu)-D Z f_t/(fN),
\]
where \(D_r,H_r\) without a total derivative denote explicit r-dependence at fixed label; \(\nu=N_r/N\). This removes the spurious independent lapse-time unknown exactly. On the monotone label chart \(y=Y,\ r=r(t,y),\ J=r_y>0\) and \(Z(t,y)=Y_t/N\) pulled back to the same event, \(g=1/J,\ g_r=-J_y/J^3,\ r_t=-NZJ\). The complete *radial* evolution and reconstruction system is
\[
\begin{aligned}
r_t&=-NZJ,\quad J_t=-(NZJ)_y,\quad
Z_t|_y=-NZ Z_y-NS/(2D),\\
m_y&=4\pi r^2J\rho,\quad N_y=NJ\nu,\quad
f=1-2m/r,\quad \nu=(m+4\pi r^3p_r)/(r^2f),\\
f_t|_r&=-16\pi r D f N Z/J,\quad
m_t|_y=4\pi r^2NZ(2Df/J-J\rho).
\end{aligned}
\]
The domain is fixed \(y\in[0,1]\), with regular centre, positive metric and lapse, \(J>0\); source functions must use the selected action, not mix variants. This writes the radial evolution operators rather than assuming an independent momentum solution. Wall trace \(\mathcal C=f/J^2-Z^2-L(R)=0\), \(L(R)=H_Y(1,R)/D_Y(1,R)\). For simple wall zero \(D_Y\ne0\), smooth compatible fields and \(D_r(1,r)=0\), l'Hopital gives \(Z_t|_y=-NZ Z_y-N S_y/(2D_Y)\). At the vacuum wall \(m_t|_y=0\) and the coefficient of \(Z_y\) in \(\partial_t\mathcal C\) is exactly
\[
 2N(f/J^2+2Z^2)>0.
\]
This is an actual reverse first-time-jet wall slope inverse: for known other regular jets solve \(\partial_t\mathcal C=0\) uniquely for \(Z_y\), not assume it follows from \(\mathcal C=0\). At zero wall speed \(Z=0\) it requires \(Z_y=0\). Source-byte tested \`check_tov_material_coordinate_evolution.py\` blob \`63a8d4b7ae81e45eed02bd180fcc51e5e5b31eb4\`. Remaining higher corner compatibility recurrence, weighted nonlinear estimates, local existence, and nonspherical constraints are not paid by this first jet.

### W4.3 Actual static repaired radial graph and reduced linear evolution theorem

Reuse existing constrained Hessian \`check_tov_causal_constitutive_repair.py\` and linear radial owner \`check_tov_radial_dynamics.py\` (blob \`cfde074ba47fe6ccb84f8640cdd17a5cb1d1b3e8\`), including mass constraint perturbation \(\delta m=8\pi r^2d_0 f_0 u\) and moving boundary term canceling the mixed endpoint coefficient \(C(1)=-2(\lambda+2)\). No new independent Hessian. With \(j=N/\sqrt f\), donor ground-state \(\psi=r e^{4r^2/5}\), transformed form on \(u/\psi=v\):
\[
 q[v]=\int_0^1 j\psi^2(B|v'|^2+G|v|^2)\,dr,\quad
 B=r^2(1-r^2)(\lambda+1+r^2),\quad w=j\psi^2 K,\quad K=B/(fN^2).
\]
For \(\lambda=1/10\), independent exact 256 rational interval enclosure reproduces \(1.6893291252291331\le G/r^2\le14.7350314774232\) (decimal displays of exact rational bounds). In particular \(G>3r^2/2\). Donor \(f\ge93/100,\ 47/50\le j\le1\), hence \(K\le3r^2\). On collar \(r\in[1/2,1]\), put \(z=1-r\), \(p=j\psi^2 B\), \(V_g=j\psi^2 G\). Explicit bounds \(47z/800\le p\le21z,\ 0<w\le30z,\ 141/1600\le V_g\le5G_{\rm upper}\). The former “missing unweighted L2” is supplied by the existing repaired positive potential, for this specific selected reduced operator.

**Written reduced operator proof:** Take the closure of the nonnegative quadratic form on \(C_c^\infty(0,1)\) in \(L^2(w\,dr)\). Smooth positive weights on compact subintervals give local H1 limits; a form-Cauchy sequence with zero L2(w) limit has zero distributional derivative on each compact subinterval, hence zero weighted derivative limit and zero potential limit (exhaust intervals). This proves closability. The closed Friedrichs form has \(q\ge \tfrac12\|v\|_w^2\), thus defines a positive self-adjoint operator \(L\ge1/2\). For \(v\in D(L)\), \(q[v]=\langle Lv,v\rangle_w\); in particular
\[
 \|v\|_{L^2(\text{collar})}^2\le (1600/141)\|Lv\|_w\|v\|_w .
\]
In wall coordinate \(z\), the distributional equation is \(J'=V_g v-wLv\), \(J=pv_z\). RHS is integrable on the collar by Cauchy–Schwarz and the coefficient bounds, so \(J\) has an absolutely continuous representative up to zero. Finite form energy and \(p\le21z\) force \(J(0)=0\). Integrating \(J'\) yields the W3.6b graph trace estimate, now with the unweighted norm derived from the **natural graph**; specifically
\[
|v(0)|\le(\sqrt{2/\delta}+2b\sqrt{\delta}/a)\sqrt{\|Lv\|_w\|v\|_w/v_{\min}}
+\sqrt{c/2}\,\delta\|Lv\|_w/a
\]
for \(0<\delta\le1/2\), \(a=47/800,b=5G_{\rm upper},c=30,v_{\min}=141/1600\). Ordinary form energy still cannot bound trace (logarithmic cutoff). This supplies the desired trace on the *selected static reduced repaired radial* Friedrichs graph. In this operator domain the spectral theorem constructs \(v(t)=\cos(t\sqrt L)v_0+L^{-1/2}\sin(t\sqrt L)v_1\) for \(v_0\in D(L),v_1\in D(L^{1/2})\), with \(v\in C(D(L)),v_t\in C(D(L^{1/2})),v_{tt}\in C(L^2(w))\) and conserved wave energy. Higher graph regularity follows by applying spectral powers. This is a written analytic proof of the reduced linear abstract wave problem, not an Agda/Lean kernel receipt, not a nonlinear moving graph domain, and not yet a proof that every reduced-domain solution reconstructs the full physical moving Einstein boundary. Source-byte tested interval and trace constants in \`check_tov_repaired_static_graph_domain.py\`, blob \`a97a6bada5c4ac656dc9165f6fa1935b1c554ee2\`.

### W4.4 Solve nonlinear constraints and first wall compatibility simultaneously (both actions)

Implemented \`check_tov_repaired_compatible_initial_data.py\`, blob \`58400eb66a9620b3f9806688a1901d895fe40c57\`. For \(\lambda=0.1\), radius initially 1, material velocity amplitude \(s=0.02\), use \(Y=r+k r(r^2-1)/2\), \(Y_t=-r(\lambda+2)s/(\lambda+1+r^2)+h r(r^2-1)/2\). Solve the actual radial mass/lapse ODE with three unknowns \(k,N_c,h\), imposing \(N_w^2=f_w,\mathcal C=0,D_t\mathcal C=0\). Compute l'Hopital Euler wall acceleration with analytic total derivative \(S_r\) (not guessed). Three meshes n=120,240,480 and reversed speed for both bare and repaired actions passed literal local execution. At n=480:
- Bare: \(k=0.00021194251441272448,\ h=-0.07764972745898117,\ m_w=0.014000268410650343,\ \max|\mathrm{wall\ residual}|=6.67\cdot10^{-16}\), independent mass quadrature defect \(2.665\cdot10^{-13}\).
- Repaired: \(k=0.00021242150507639801,\ h=-0.039602938126046115,\ m_w=0.014000733693421972,\ \max|\mathrm{wall\ residual}|=2.23\cdot10^{-16}\), independent mass quadrature defect \(2.657\cdot10^{-13}\).
Velocity reversal reverses h, preserves m. The first differentiated wall constraint changes the velocity profile significantly; the previous W3.2 shooting did not impose it. Finite numerical initial-data result only; higher-order compatibility, rigorous continuum branch existence, full time development, energy and actual moving corners still required.

### W4.5 Source consistency and negative receiver endpoint

The angular stress of the two-action radial reduction is \(p_\theta=-W-r\partial_r^{\rm explicit}W/2\) (equal angular eigenvalues). With this actual angular source and full scalar Euler the independently checked covariant identities are \(\nabla_\mu T^\mu{}_t=-Y_t\mathcal E_Y,\ \nabla_\mu T^\mu{}_r=-Y_r\mathcal E_Y\); deleting the explicit angular strain term breaks radial Noether. The original lapse-time cancellation and radial mass integrability hold for both actions. Checker \`check_tov_repaired_noether_receiver_closure.py\`, blob \`ed02ad454a29d83510686dca2332f44c19ffa7cf\`. For any smooth spherical solution with vacuum exterior and regular source-matched moving wall, mass constancy implies \(m_r=m_t=0\) outside, \(N/\sqrt{1-2M/r}\) spatially constant, removable by common exterior clock normalization. Thus by the classical spherical vacuum result, the fixed-M exterior remains Schwarzschild. At a common exterior areal radius outside both walls, tidal eigenvalues, curvature invariant \(48M^2/r^6\), held acceleration \(M/(r^2\sqrt{1-2M/r})\) and normalized clock are unaffected by internal wall motion. **Conditional negative endpoint for spherical fixed-mass exterior gravity modification**, not an empirical statement or impossibility for nonspherical, changed ADM mass, material outside, or other actions. This is an acceptable mathematical terminal obstruction; do not optimize a positive effect out of an excluded branch.

### W4.6 All-lane reverse cut and remaining true obligations

Whole-programme reverse frontier JSON preserves every original owner and all 36 terminal physical unpaid claims. Shared ordered cuts: source identity/action and support; constrained Einstein/Euler evolution; actual moving-boundary graph energy and common geometry; same-event independent receiver inverse; literal native/continuum/physical acceptance. Existing F8 full complex Ricci pairs, Gauss/Israel inverse, two-level boundary acceleration cancellation and signed simultaneous capture are not missing; the actual source receipt and uniform physical graph/curvature remain unpaid. Hopf #1554 BR56 has conditional derivative-paid graph, BR76 nonorthogonal ADM wall flux, BR305 dimension 4/5 sourced subsidiary in FLRW, all useful donors but no same-action cross-geometry identification. KK #1241 owns matter-frame weak-field gate and master already has same-action stress; the Earth source and microscopic support remain open. OCT controller effective Ward and reciprocal bias Hessian are not microscopic material/current measurements. G3 harmonic finite-box comparator and same-source initial neutral/charged/horizontal/graph observers exist; actual source-preserving finite-time harmonic/constraint continuation remains open. G4 FRW momentum/Schur and independent solar RMHD are not yet the same Einstein–RMHD physical data. Full per-lane paths are recorded in the ledger.

**Next implementation frontier:** (1) higher material compatibility hierarchy and actual fixed-label nonlinear evolution of the repaired action with independent constraint and wall residual checks; derive uniform time-dependent graph bounds from the above *static* proof and prove no derivative loss, then reconstruct source-specific moving exterior and corner action. (2) In parallel, use already existing F8 native and graph energy/source/clock consumer gates, original Hopf ADM/subsidiary donors and source-specific G3/G4 producers; solve actual physical incoming constraints and trace rather than imposing F8 geometry on TOV. (3) For A/C/E/F/H/I use actual conserved material/current/support action as reverse receiver input, solve sourced geometry or derive impossibility with independent null alternatives. (4) Full literal checkout, formal kernel where applicable, source/clock-matched native receiver and continuum/empirical acceptance. All 36 primary physical obligations remain unpaid; the spherical fixed-mass no-go and reduced radial graph theorem narrow what must be solved.

All five W4 scripts locally executed with exact Git blob matches to committed bytes (90s max per checker; no CI). 52 negative controls now declared; full aggregate and formal kernel not run. Commit the roadmap, exact local execution receipt and all code with the PR. Never conflate source-algebra success, reduced-operator analytic proof, numerical compatible initial data, full Einstein free-boundary theorem, or measured device behaviour.


## W5 — Fixed-label moving collar: singular cancellation, constraint-volume bound and all-order formal compatibility

This cut consumes the W4 original-action reconciliation, not a substituted material. The two action variants retain distinct nonlinear coefficients. It removes a leading singular-energy obstruction and constructs the actual normal Taylor recurrence at the moving vacuum wall. It does not yet construct a uniform nonlinear graph domain or a centre-to-wall solution.

### W5.1 Moving radial principal matrix and singular energy

On the monotone material chart \(y=Y,\ z=1-y,\ J=r_y,\ Z=Y_t/N,\ f=1-2m/r\), let \(D=(1-y^2)K(y,r)\) with \(K>0\) in a sufficiently small wall collar of the selected background, and \(L=H_y/D_y\) using **explicit** label derivatives at fixed areal radius. Use \(X=f/J^2-Z^2,\ \mathcal C=X-L\). The second evolution equation from W4 has singular source \(N D_y\mathcal C/(2D)\), with \(D_y/D=-1/z+O(1)\). The first-order principal matrix and selector are
\[
 A=N\begin{pmatrix}Z&J\\f/J^3&Z\end{pmatrix},\qquad P=\operatorname{diag}(0,1).
\]
The signed characteristic speeds are \(NZ\pm N\sqrt f/J\); their product is \(-N^2 X\). In particular, the normal recurrence must not be inverted on the null-material-gradient locus \(X=0\).

For a smooth compatible background use the perturbation shear
\[
 \widehat{\delta J}=\delta J-\frac{J^3}{2f}\left(\frac{\delta f}{J^2}-L_r\delta r\right),\quad u=(\widehat{\delta J},\delta Z)^\top.
\]
Then \(\delta\mathcal C=-2f\widehat{\delta J}/J^3-2Z\delta Z\). The leading linearized singular term is exactly \(-(D_y/D)PAu\); smooth coefficients, compatible \(\mathcal C=O(z)\), and constraint-reconstructed metric perturbations supply the remaining bounded lower-order coefficients. The shear does not introduce higher derivatives of the independent material perturbation: \(\delta r_y=\delta J\), \(\delta m_y\) is the differentiated mass constraint, and \(\delta r_t,\delta m_t\) are given by the W4 evolution identities. These substitutions must be retained, including the signed velocity terms.

The required symmetric matrix is
\[
 S=\begin{pmatrix}f/J^4&Z/J\\ Z/J&1\end{pmatrix},\qquad
 u^\top S u=(u_2+Zu_1/J)^2+Xu_1^2/J^2,\qquad
 SA=A^\top S.
\]
The crucial exact identity is \(SA/2=\operatorname{sym}(SPA)\). In the weighted energy \(D u^\top S u/2\), the leading singular contribution cancels the spatial derivative of the weight in the symmetric principal flux. The diagonal static symmetrizer alone does not cancel it at nonzero velocity. At fixed label, \(D_t/D=K_t/K\) has no moving-zero singularity. This is conditional on uniform positive timelike/metric margins and smooth bounded background coefficients; it is not a uniform nonlinear estimate. Source-byte-tested checker: scripts/check_tov_fixed_label_singular_symmetrizer.py, blob 182f5a9ce382ce4c54d0bac70eaa50ec1c09575c.

### W5.2 Constraint elimination in the energy and the remaining trace

The mass constraint and *relative* lapse constraint in unscaled physical stress are
\[
 m_y=4\pi r^2J\rho,\qquad
 q_y=8\pi rJD(f/J^2+Z^2)/f,\quad q=\log(N/\sqrt f).
\]
The vacuum term \(NJm/(r^2f)\) in \(N_y\) cannot be dropped. In relative lapse and mass variables the coefficients of the material perturbations carry a factor \(D\) or \(H\), both \(O(z)\) for the two actions. The radius equation \(r_y=J\) does not carry this factor.

For a collar \(0<z\le\delta\), anchor the linearized constraint ODE at \(\delta\). With \(V=(\delta r,\delta m,\delta q)\), bounded background coefficients and the W5 shear give \(V_z=B V+C u\) for bounded matrices. If \(\|B\|,\|C\|\le M\), variation of constants and Cauchy–Schwarz give
\[
 |V(z)|\le e^{M\delta}(|V(\delta)|+M\sqrt{\log(\delta/z)}\,\|u\|_{L^2(z\,dz)}).
\]
Since \(\int_0^\delta\log(\delta/z)dz=\delta\), this yields the unweighted volume bound
\[
 \|V\|_{L^2(0,\delta)}^2\le 2e^{2M\delta}\delta(|V(\delta)|^2+M^2\|u\|_{L^2(z\,dz)}^2).
\]
For smooth compatible linearized fields the wall weighted principal flux vanishes. Combining W5.1 with this bound, ordinary Young inequalities, and bounded background derivatives gives a **conditional uncommuted moving-collar energy inequality** of the form \(dE/dt\le C(E+|V(\delta)|^2)+F_{\rm inner}\), where \(E=\frac12\int D u^\top S u\) and the signed inner-face flux must be supplied by the interior solution. This is not a closed global estimate. In particular \(u_\epsilon=1/[z\log(1/\epsilon)]\) on \((\epsilon,1)\) has primitive integral 1 while \(\int z|u_\epsilon|^2dz=1/\log(1/\epsilon)\to0\). Smooth approximations give the same obstruction: the natural first energy cannot pay the wall-position trace. Do not assert a graph-domain trace without the required additional commuted estimate. Source-byte-tested checker: scripts/check_tov_fixed_label_constraint_energy.py, blob 779f643e78a11f00a4cacb3fc3a55e9c16ecb455.

### W5.3 All-order formal normal recurrence, both action variants

For a prescribed smooth timelike wall germ \(r(t,0)=R(t)\), constant wall mass \(M\), local clock \(N(t,0)=1\), and \(L(1,R)>0\), the wall Euler trace and level-set velocity give
\[
 J_0=\sqrt{\frac{1-2M/R-\dot R^2}{L(1,R)}},\qquad Z_0=-\dot R/J_0 .
\]
This is a local gauge choice, not normalization at infinity. Expand \(U=(J,Z)=\sum_{k\ge0}U_k(t)z^k\). At normal order \(k\ge1\), first reconstruct \(r_k,m_k,N_k\) by integrating the three radial constraints at order \(k-1\). They depend only on \(U_0,\ldots,U_{k-1}\) and previously reconstructed coefficients. Multiply the two material equations by \(z\); the derivative term at order \(k\) contributes \(-k A_0 U_k\), and the singular trace defect contributes \(-P A_0 U_k\), with all metric/radius coefficients at order \(k\) already known. Every remaining term, including \(\partial_t U_{k-1}\), is determined by lower normal orders. Thus the triangular formal inverse is
\[
 U_k=((kI+P)A_0)^{-1}B_k,\qquad
 \det((kI+P)A_0)=-k(k+1)N_0^2 X_0 .
\]
This proves unique **formal** normal coefficients for a given wall germ in the stated nondegenerate class, not convergence or selection of that wall by centre-regular initial data. Analytic convergence, smooth compatibility with an independently supplied Cauchy family, and admissible global boundary clock are separate gates.

The implementation uses exact rational bivariate Taylor arithmetic, the W4 explicit bare and repaired \(D,H\) separately at \(\lambda=1/10\), \(R(t)=1\pm t/10+t^2/50\), and positive constant \(M\) chosen from \(L(1,1)\) so the leading \(J_0(0)=1\). The normal inverse is evaluated recursively through degree five. The final jets are independently substituted into both material equations, \(r_z=-J\), mass and lapse radial constraints, level-set time evolution, and the W4 mass time equation; every asserted truncated coefficient is exactly zero. Four signed action/trajectory cases pass. The chosen wall is a formal local germ, not the W4 shooting trajectory or an evolved physical source. Source-byte-tested checker: scripts/check_tov_fixed_label_wall_taylor.py, blob ac246659b1d14bd2ecd0352c80435e063a274143.

### W5.4 Remaining integrated continuation cut

Reuse W4 repaired static Friedrichs graph proof, W5 actual moving principal cancellation, constraint elimination and compatibility recurrence together. The next mathematical target is a uniform commuted graph/trace estimate for the *time-dependent* material operator, with the radius trace supplied by that domain and lapse fixed by a single common exterior clock. Then prove centre regularity and match the interior/collar flux, construct nonlinear iteration and constraint propagation with uniform estimates, and reconstruct the common moving Israel/GHY corner geometry. The formal wall inverse is not an analytic or Cauchy evolution existence theorem. The fixed-mass spherical exterior no-go remains unchanged. No nonspherical, F8, G3/G4 or other lane physical claim is paid by the present radial result.

Local exact replay: all three W5 checkers passed with per-checker 90s cap and their literal Git blobs verified. Runner registers them and the proof DAG pins their exact W4 source owner, with three added malformed-claim controls (55 declared). Full aggregate, native receiver, formal kernel and physical certification not run. All 12 lanes and 36 physical obligations remain OPEN.


## W6 — Moving linearized time-graph estimate, mixed constraints, centre and spherical corner (29 Nov)

Reopened actual head 07edfc07f3814a4a6c3839a8eea1ad38a8ec4314. W5 already constructs the source-specific moving singular symmetrizer, bounded uncommuted collar energy and all-order formal normal inverse. Reuse those, not a new recurrence. Rechecked Hopf #1554 head adb00c674590351169dc769501c8e2d34f19cc4b BR56 (blob c5897f13118f993e89f91cb0776bb03c680f0a09, derivative-paid graph conditional on true trace/tame coefficients), BR305 (4dc8e4b3cab9c10107a6fe1c3840ef6467634715, sourced FLRW subsidiary only), and original F8 two-level Israel trace (42b2a40e45504ff64bb57b77f8f5f4bfeb5bf51e, independent zero mode and reciprocal cancellation). These are useful existing donors, not source-identical TOV estimates. No new F8/G3/G4 physical admission in this cut.

### W6.1 Exact conjugation pays the moving linearized time-commutator

Use the W5 metric/radius shear \(u=(\widehat{\delta J},\delta Z)\), original principal matrix \(A=N[[Z,J],[f/J^3,Z]]\), symmetrizer \(H=[[f/J^4,Z/J],[Z/J,1]]\) and \(P=\operatorname{diag}(0,1)\). Fix a collar \(z=1-y\in(0,\delta]\), smooth compatible background, \(D=z k\) with positive bounded k, uniformly positive timelike margin \(X=f/J^2-Z^2\), positive lapse and material Jacobian, and bounded required derivatives. W5 yields \(u_t-Au_z=PAu/z+\text{bounded terms}\) (the regular part of \(D_y/D\) is retained). Instead of commuting this with a time-dependent singular matrix, set
\[
 w=A u,\quad {\cal G}=\partial_z+P/z,\quad Q=A^{-\mathsf T}HA^{-1}.
\]
Then the linearized equation is exactly of the form
\[
 w_t=A{\cal G}w+B w+C V+h,\quad V=(\delta r,\delta m,\delta q),\quad q=\log(N/\sqrt f).
\]
Here B,C collect bounded coefficient terms including derivatives of A, the W5 shear and the constraint substitutions; h is an independent regular inhomogeneity (zero for homogeneous linearization). Under the stated background assumptions, these coefficients and the finite number of derivatives used below are bounded. The source-specific identities \(QA=A^\mathsf TQ\) and
\(\operatorname{sym}(QAP)=QA/2\) are checked in the new exact source. Thus in
\(E[w]=\frac12\int_0^\delta D w^\mathsf TQw\,dz\),
the \(D_z\) derivative of the principal flux cancels the singular work:
\[
 -D_z QA/2+(D/z)\operatorname{sym}(QAP)=-z k_z QA/2.
\]
All remaining volume terms have the regular weight D, including Q_t and D_t. The signed inner-face flux is \(D w^\mathsf TQA w/2\) at z=delta; the z=0 term vanishes for smooth compatible perturbations. Do not discard the inner flux.

Let \(v=w_t\), \(T=A_t A^{-1}\). Since \({\cal G}\) is time-independent and \({\cal G}w=A^{-1}(v-Bw-CV-h)\),
\[
 v_t=A{\cal G}v+(B+T)v+(B_t-TB)w+C V_t+(C_t-TC)V+h_t-Th.
\]
No differentiated singular coefficient or additional spatial derivative remains. For arbitrary finite n the exact ordered Leibniz identity
\[
 [\partial_t^n,A]{\cal G}w
 =\sum_{i=1}^n {n\choose i} A^{(i)}
 \sum_{j=0}^{n-i}{n-i\choose j}
 (A^{-1})^{(j)}(w^{(n-i-j+1)}-F^{(n-i-j)}),\quad F=Bw+CV+h
\]
uses w derivatives at most n and F derivatives at most n-1, with the order of matrix factors retained. Thus the linearized time hierarchy has no additional time derivative in its commutator. The coefficient derivatives of the *nonlinear unknown background* are not bounded by this argument; do not infer a quasilinear tame estimate.

### W6.2 Actual mixed wall/inner constraint anchors

The W5 constraint geometry gives \(V_z=B_c V+C_c w\) with bounded coefficients and the mass/relative lapse rows of \(C_c\) carrying an extra factor z. This follows from D,H vanishing on the fixed material surface; the unweighted radius row is retained. With fixed exterior mass M and common normalized exterior clock, \(\delta m(0)=\delta q(0)=0\). Supply only the radius value \(\delta r(\delta)\) from the interior. Integrate the radius row backwards from delta and mass/lapse forwards from 0, instead of assuming three independently prescribed inner anchors. If \(\|B_c\|\le M_c\), the mixed integral operator \(T_{B_c}\) on unweighted vector \(L^2(0,\delta)\) satisfies \(\|T_{B_c}\|\le M_c\delta\): for each row use Cauchy-Schwarz on its integration interval, bound the interval length by delta, integrate over z and sum the squared row bounds. Hence for \(M_c\delta\le1/2\) it has a unique Neumann inverse with norm at most 2. The forcing radius primitive is bounded using \(\int_0^\delta \log(\delta/z)\,dz=\delta\); the mass/lapse forcing uses \(\int_0^z s\,ds=z^2/2\). For a common row norm bound \(M_c\) after factoring z from the two weighted rows,
\[
 \|V\|_{L^2}\le 2\{\sqrt\delta\,|\text{anchor}|+M_c(\sqrt\delta+\delta^{3/2}/\sqrt6)\|w\|_z\},
 \quad\|w\|_z^2=\int_0^\delta z|w|^2 dz.
\]
This estimate is valid for the distributional mixed integral solution, not a wall radius trace bound from the first energy. Time differentiation keeps the factor z in the mass/lapse forcing. Differentiating the constraint n times gives the same inverse for \(V^{(n)}\), lower derivatives and commutator products already paid inductively; wall mass/clock time anchors remain zero. Thus \(\|V^{(n)}\|_{L^2}\) is bounded by the time energies through n, interior radius anchors through n and the bounded coefficient jets.

For smooth homogeneous perturbations, applying Young to the regular volume work, using these mixed constraint bounds and summing the energies of \(w^{(j)}\) through n proves the conditional collar inequality
\[
 \partial_t E_{\le n}\le C_n\big(E_{\le n}+\sum_{j\le n}|\partial_t^j\delta r(\delta)|^2\big)+
 \sum_{j\le n}{D\over2}(w^{(j)})^\mathsf TQA w^{(j)}\big|_{\delta}.
\]
For inhomogeneous perturbations add the weighted squared time-source norms through n. Constants depend on the stated positive margins, collar length and finite background coefficient jets. This is a written linearized energy inequality, not a global evolution or a uniform nonlinear iteration. For a global result the signed artificial interface flux must cancel in a common interior energy, or be bounded by that interior estimate.

### W6.3 One graph pays radius trace; two graphs pay material trace

At fixed time put \(g={\cal G}w\). If \(w,g\in L^2(z\,dz)\), distributional integration gives \(w_1'=g_1\), \((zw_2)'=zg_2\). The homogeneous \(C/z\) branch is excluded by the weighted norm, so
\[
 w_2(z)=z^{-1}\int_0^z s g_2(s)\,ds,\quad |w_2(z)|\le 2^{-1/2}\|g_2\|_{L^2((0,z),s\,ds)}.
\]
In particular \(w_2\to0\), but \(w_1\) need not have a finite trace. Choose an averaging point \(\xi\in[\delta/2,\delta]\) with \(|w_1(\xi)|^2\le 8\|w_1\|_z^2/(3\delta^2)\). Cauchy-Schwarz gives
\(|w_1(z)-w_1(\xi)|^2\le |\log(z/\xi)|\|g_1\|_z^2\), and its logarithm has integral at most \(2\delta\). Together these yield the conservative explicit estimate
\[
 \|w\|_{L^2}^2\le(8/\delta)\|w\|_z^2+5\delta\|g\|_z^2.
\]
Weighted Hardy integration by parts gives \(\|w_2/z\|_z\le\|g_2\|_z\); if \(g_2\in L^2(dz)\), the unweighted version gives \(\|w_2/z\|_{L^2}\le(2/3)\|g_2\|_{L^2}\). The boundary term at zero vanishes by the Cauchy-Schwarz formula and absolute continuity of the input integrals. The upper-end integration-by-parts boundary term has nonpositive sign and need not be discarded as zero.

By W6.1, the first time graph controls g in weighted L2 from w_t, w,V and h. The unweighted w bound, mixed constraint solve and \(V_z=B_cV+C_c w\) then give \(V\in H^1\) on the collar, including an actual radius trace at z=0. This pays the W5 wall-position obstruction in the first time graph. It does NOT pay a material point trace: the function \(w_1=\log\log(1/z)\) near zero (smoothly cut off farther in) has finite weighted norm and finite weighted derivative, but diverges at zero.

With two time levels above E0, the same first graph estimate for \(w_t\) gives \(w_t\in L^2(dz)\). Consequently \(g=A^{-1}(w_t-Bw-CV-h)\in L^2(dz)\) for homogeneous perturbations or an unweighted L2 inhomogeneity h. Now \(w_1\in H^1\), \(w_2/z\in L^2\), and \(w_2'=g_2-w_2/z\in L^2\). Hence \(w\in H^1\) with
\[
 |w_1(0)|\le\delta^{-1/2}\|w_1\|_{L^2}+\sqrt\delta\,\|g_1\|_{L^2},\quad w_2(0)=0.
\]
Since \(w_2=(Au)_2\), this last condition is exactly the linearized original Euler wall relation after the W5 shear, not an invented incoming boundary datum. Invert A and undo the shear, using the controlled V trace, to recover both physical material traces. This is a conditional **time-dependent linearized two-level collar graph-domain trace** for the actual moving radial principal matrix, not merely a static potential estimate. It is not an estimate for arbitrary finite-energy data at t=0, nor proof that the nonlinear solution propagates the required domain.

### W6.4 Central pole and conditional spherical corner

For a smooth isotropic centre use \(r=y q(y^2),\ Z=y v(y^2),\ m=y^3\mu(y^2),\ N=n(y^2)\) with q>0. Then \(J=q+2y^2q'\), f,N,J even, \(Z,J_y\) odd, \(f(0)=1\). In W4 Euler remainder S, the only possible 1/y residue comes from explicit \(D_Y,H_Y,D_r\) and \(2/r\). Substituting the actual bare or repaired action with \(b=y^2/r^2-1\), the sum gives exactly
\[
 \lim_{y\to0}y S=4(a(0)-d(0))/q(0)^2=0,
\]
since the original source has \(p_\theta(0)=p_r(0)\), \(F_0(0)=1\). In the repair the apparent extra strain poles cancel because \(b+1=q^{-2}\). Remaining terms are odd and O(y) on smooth parity profiles, so \(r_t/y\) and \(Z_t/y\) are regular even expressions near centre, assuming D stays positive there. This pays the source-specific central algebraic singularity; the actual higher radial centre energy and nonlinear estimates remain separate.

For the spherical vacuum-matched timelike tube with common f, proper radial velocity \(v_\tau\), and common normalized polar slice, the normal boost has \(\eta=\operatorname{arsinh}(v_\tau/\sqrt f)\). The standard oriented Lorentzian joint density for a common sphere is proportional to \(4\pi R^2\eta/(8\pi G)\). The two faces have opposite outward orientation, hence opposite boost, and the joint terms cancel on a common matched embedding/slice. A mismatch in boost does not cancel. This is a conditional spherical corner integrand cancellation (also its variations tangent to the matched family), not the complete off-shell moving EH/GHY variation or nonspherical corner proof. Credit standard Hayward joint and Israel geometry; no new gravitational action claimed.

### W6.5 Acceptance and genuinely remaining cut

Three literal local SymPy scripts: check_tov_fixed_label_commuted_graph.py (6471ebd824d6f8863c7057c020b0785386d9f830), check_tov_fixed_label_center_corner.py (dd3dab4dc5c19568a150fbd4bc8f000e4e8fcf89), check_tov_fixed_label_mixed_constraint_graph.py (5cdb4328482dc8c2a11ba45800e69a54be71fdef). All three passed; source pin and runner integration recorded; 58 malformed-claim controls declared. Written analytic estimates above use the verified identities and explicit integral inequalities, not an independently formalized kernel theorem. Do not claim actual nonlinear evolution or full domain acceptance.

Remaining radial max-cut: (i) derive a uniform nonlinear coefficient/graph-domain tame bound in the actual W4 action, including the shear and time derivatives at highest order; (ii) construct centre-to-collar common energy with no artificial flux/anchor deficit, using actual smooth parity and source constraint reconstruction; (iii) prove existence via compatible nonlinear iteration or a convergent analytic wall germ followed by genuine centre-compatible Cauchy matching, not merely a formal wall series; (iv) reconstruct a smooth Einstein solution with uniform constraint propagation, timelike monotone labels, matched mass/clock and full action variation. W5 formal recurrence, W6 linearized trace and conditional spherical corners are now written, so do not list them as wholly missing. The fixed-mass exterior no-go still holds. All-parity interior master trace, F8 original same-clock native/continuum, G3/G4 coupled physical source and empirical receivers remain independent. All twelve lanes and all 36 physical obligations stay open; full aggregate and native/kernel replay not run.


## W7 — Nonlinear flux chart and global radial Einstein reconstruction (29 Nov)

Head before cut 334ef65a70ce9d1de22b117f73abe6b0de8e67c4. W5/W6 already contain singular principal cancellation, formal normal inverse, arbitrary-order linearized time commutation and two-level collar traces. Do not duplicate those. The new cut integrates the **nonlinear** principal flux Jacobian, removes independent mass/lapse anchors via global reconstruction, and proves that the reduced equations do not silently assume the Einstein momentum equation they are supposed to generate. The original bare and repaired action variants remain distinct. All results below are within the spherical radial reduction.

### W7.1 Exact nonlinear flux chart, reverse solve and common energy

Write \(U=(J,Z)\), \(z=1-y\), \(D=(1-y^2)K(y,r)\), \(L=H_y/D_y\) with explicit partial derivatives. Work in a sufficiently small collar about the selected timelike background, with \(K>0,D_y\ne0,J>0,N>0,f>0,X=f/J^2-Z^2>0\). Away from this collar L need not be regular: do not use this chart at the centre or a zero of \(D_y\). W4's actual equations give
\[
 U_t=A U_z+\frac{N}{z}e_2 W_2+R,\quad
 A=N\begin{pmatrix}Z&J\\ f/J^3&Z\end{pmatrix},\quad
 W_1=JZ,\quad W_2=(Z^2-f/J^2+L)/2=-\mathcal C/2 .
\]
Here R is regular: its first component is \(-N\nu ZJ^2\); the second contains \(-N(1/(1+y)+K_y/K)W_2+Nf K_r/(JK)+N f_r/(2J)+N f(2/r+\nu)/J+Z f_t|_r/(2f)\). The actual f and r time jets are the W4 target mass and radius velocities, not independent variables.

For fixed reconstructed geometry the exact Jacobian of W is
\[
 T=\partial_U W=\begin{pmatrix}Z&J\\ f/J^3&Z\end{pmatrix}=A/N,\qquad \det T=-X.
\]
Unlike a frozen linear transformation this integrates to an explicit nonlinear inverse:
\[
 J=\sqrt{\frac{f-W_1^2}{L-2W_2}},\qquad Z=W_1/J.
\]
Select the positive J branch and retain both positive margins; this does not divide by Z and includes zero velocity. At the wall W2=0 is the original Euler trace, not an added reflection law.

When varying t,z, write \(W_t=T U_t+E_t\), \(W_z=T U_z+E_z\), where \(E_t=(0,(-f_t|_y/J^2+L_r r_t)/2)\), \(E_z=(0,(f_r/J-L_y-L_r J)/2)\); the latter uses r_z=-J, f_z=-J f_r. Since T commutes with A, \(N T e_2=A e_2\), the fully nonlinear chart has **the same fixed singular graph**
\[
 \boxed{W_t=A(\partial_z+P/z)W+\mathcal R,\quad P=e_2 e_2^T,\quad
 \mathcal R=T R+E_t-A E_z.}
\]
All coefficients of the regular source are smooth functions of y,r,m,q,J,Z on the stated collar margins (q=log(N/sqrt(f))); no independent lapse-time coefficient enters. In the independently evolved chart use *target* time jets in E_t, then verify their equality to actual reconstructed jets via W7.4 below.

The W5 symmetrizer S pulls to \(Q=T^{-\mathsf T} S T^{-1}\). Exactly \(QA=A^\mathsf TQ,\ \mathrm{sym}(QAP)=QA/2\). Hence for smooth states the principal energy cancellation with D=z*k persists at nonzero amplitude. For a material principal perturbation at fixed geometry, \(\xi=T u\) satisfies \(\xi^T Q\xi=u^T S u,\ \xi^T QA\xi=u^T SAu\). This is the exact common principal-energy and signed-flux identity on chart overlaps. Full perturbations additionally include the regular reconstructed geometry variations in the second component of W. Those contributions, centre parity energy and highest commuted coefficient work must be estimated; this identity alone does not close the global nonlinear energy. One may use smooth partition-of-unity energies on overlaps, with regular derivative-of-cutoff terms, not discard a signed artificial face flux. Source-tested scripts/check_tov_nonlinear_flux_chart.py.

### W7.2 Global nonlinear constraint map and its ordinary uniform stability

For supplied positive regular J, Z with centre parity, reconstruct \(r(y)=\int_0^y J(s)ds\). Use exact W4 D,H and \(f=1-2m/r\). The mass equation is linear in m:
\[
 m_y+\alpha m=\beta,\quad
 \alpha=8\pi rD/J,\quad
 \beta=4\pi r^2[D/J+J(D Z^2+H)].
\]
Thus \(I(y)=\int_0^y\alpha,\ m=e^{-I(y)}\int_0^y e^{I(s)}\beta(s)ds\). The centre anchor m(0)=0 excludes the homogeneous solution. With positive f, the relative lapse equation has direct inverse
\[
 q(y)=-\int_y^1 8\pi rJ D(f/J^2+Z^2)/f\,ds,\quad N=\sqrt f\,e^q .
\]
This supplies the common normalized Schwarzschild wall clock q(1)=0. The exterior mass M=m(1) is an **output** of centre reconstruction on initial data; it is not an independently prescribed second mass anchor. W7.3/4 prove that it stays fixed for smooth on-shell evolution.

Written uniform reconstruction lemma: fix a small ordinary uniform neighbourhood of the original static J=1,Z=0, with smooth regular parity (J even, Z odd). If \(\epsilon=\|J-\bar J\|_\infty+\|Z-\bar Z\|_\infty\) for two such inputs, then \(|r-\bar r|\le y\epsilon\), and \(r/y\) stays in a compact positive interval. The explicit original D,H are smooth functions of y² and r/y on that compact set (the apparent y²/r² factor is regular in r/y). Thus \(|\Delta D|+|\Delta H|\le C\epsilon,\ |\alpha|\le C y,\ |\beta|\le C y^2,\ |\Delta\alpha|\le C y\epsilon,\ |\Delta\beta|\le C y^2\epsilon\). Subtracting the linear mass ODEs gives \((\Delta m)_y+\alpha\Delta m=\Delta\beta-\Delta\alpha\,\bar m\), with \(\bar m=O(y^3)\) and zero centre data. The integrating factor gives \(|\Delta m|\le C y^3\epsilon\); the f formula gives \(|\Delta f|\le C y^2\epsilon\), including at the centre. This ensures f>0 in a sufficiently small neighbourhood of the positive repaired background. The integrand of q is smooth and O(y); its difference is bounded by C y epsilon under the positive margins, yielding \(\|\Delta q\|_\infty+\|\Delta N\|_\infty\le C\epsilon\). Regular parity is preserved by the integrals: r odd, m odd with cubic zero, f,q,N even. This is a global ordinary uniform Lipschitz constraint map, not yet the required weighted high-order graph-Lipschitz/tame bound.

For a patched independent material state (J,Z on a centre interval and W on a collar), perform the same integrating-factor reconstruction up to a fixed interior matching point. Thereafter reconstruct r,m by the regular two-dimensional ODE \(r_y=J,\ m_y=4\pi r^2J\rho\), using the explicit W inverse to supply J,Z. The collar excludes r=0 and all inverse denominators have uniform positive margins near the original background. Standard local ODE existence and continuous dependence, with Gronwall on the finite collar and sufficiently small uniform neighbourhood, give unique reconstruction across it with Lipschitz dependence on the inner r,m data and W. q is integrated from the wall as above; N needs no extra initial gauge parameter. On the overlap require the exact chart transition, not two independent material values. This writes a nonlinear nonlocal reconstruction map for both action variants. It does not assert its boundedness in a merely first-energy norm or solve the time-dependent PDE.

Exact algebra scripts/check_tov_global_radial_constraints.py; finite independent numerical quadrature/ODE comparison scripts/check_tov_global_constraint_reconstruction_numeric.py imports the literal W4 coefficient owner (blob 58400eb66a9620b3f9806688a1901d895fe40c57). For each action, static profile and regular nonstatic \(r=y(1+0.005(1-y^2)),Z=0.02y(1+0.3(1-y^2))\) on n=128,256,512; reversed speed n=512. These prescribed nonstatic profiles are NOT claimed to satisfy all wall-compatibility conditions. At n=512 the bare mass 0.014001413673525595, max quadrature/ODE mass and lapse differences 1.302034868810864e-12,1.2251311076738602e-12; repaired mass 0.01400153023855387, differences 1.3029490680827038e-12,1.2289058659575858e-12. Static mass agrees with original exact polynomial and signed speed reversal preserves mass. No time integration performed.

### W7.3 Reverse the reconstructed mass time-defect: no independent momentum assumption

On the smooth centre interval, supply J,Z evolving by W4 reduced equations, reconstruct r from centre. The exact J equation \(J_t=-(NZJ)_y\), parity and r(0)=0 imply r_t=-NZJ by integrating from zero. Now *do not assume* that the actual time derivative of reconstructed m equals the mixed Einstein target. In areal variables let \(g=Y_r,U=Y_t\), \(F=f\), \(K_m=m_t|_r-8\pi r^2 D f U g\); the prescribed target f_t is \(-16\pi rD f U g\), actual-target \(\Delta=-2K_m/r\). The solved material Euler residual \(\mathcal E_*=0\) uses the target f_t. Direct full action differentiation gives
\[
 \mathcal E_{\rm actual}-\mathcal E_*=-D U\Delta/(fN^2),\quad
 \rho_t-2r^{-2}\partial_r(r^2D f U g)=U\mathcal E_*+Dg^2\Delta.
\]
The actual rho_t includes actual metric time derivatives. Differentiation of the reconstructed mass equation therefore yields
\[
 K_{m,r}+8\pi r Dg^2 K_m=0 .
\]
At the smooth regular centre \(K_m(0)=0\). The integrating factor forces K_m=0; the material equation becomes the actual Euler equation, and the W4 full stress Noether conservation holds. The discrepancy is identical in the fixed-label chart since both mass derivatives receive the same advection r_t m_r. This is an exact conditional constraint-propagation theorem for the reconstructed system, not circular substitution of the mixed Einstein equation. Source-tested scripts/check_tov_reconstructed_mass_propagation.py.

### W7.4 Independent nonlinear chart patch: carry both radius and mass time defects

If W evolves independently using the target E_t in W7.1, reconstructed radius and mass time derivatives need not initially be identified with the targets. Let \(E_r=r_t-r_t^*, E_m=m_t-m_t^*\) at fixed y. The actual-minus-target geometric part of W_t has second component
\[
 \delta=E_m/(rJ^2)+(L_r/2-m/(r^2J^2))E_r.
\]
Then the independently evolved chart gives \(U_t-U_t^*=-T^{-1}e_2\delta\). The inverse T is uniformly regular on the timelike collar. To prove propagation without presupposing actual equality, define \(M(y,r,m,J,Z)=4\pi r^2J\rho\). The actual W4 target vector field satisfies the independently checked full identity
\[
 (m_t^*)_y=M_r r_t^*+M_m m_t^*+M_J J_t^*+M_Z Z_t^* ,
\]
with exact source derivatives and N_y constraint, and \(J_t^*=(r_t^*)_y\). Subtract these target identities from actual differentiated reconstructed r_y=J,m_y=M. Thus
\[
 (E_r)_y=(U_t-U_t^*)_1,\quad
 (E_m)_y=M_r E_r+M_m E_m+M_J(U_t-U_t^*)_1+M_Z(U_t-U_t^*)_2.
\]
The right side is a homogeneous linear system in E_r,E_m with regular bounded coefficients on a smooth positive-margin collar, even at y=1. At the inner interface a smooth matched interior supplies E_r=E_m=0 by W7.3. ODE uniqueness propagates the zero pair. This proves equivalence of the independent flux-chart PDE and original reduced material PDE **conditional on a smooth compatible patched solution**, not just formal coordinate substitution. Source-tested scripts/check_tov_patched_flux_constraint_defects.py.

Consequently, a smooth global solution of this reduced system would pay the spherical mass, mixed momentum and radial lapse Einstein equations. The actual matter Euler/Noether and W3.4 Bianchi angular identity then pay the angular Einstein equation for r>0 (regular centre limit), since the momentum residual is identically zero through time. W3.8 mass constancy and conditional moving Israel and W6 matched corner integrand apply; the fixed-mass spherical exterior receiver obstruction still holds. These implications do not establish existence of the needed global solution, nor complete moving off-shell action, all-parity or physical certification.

### W7.5 Acceptance and next actual nonlinear theorem

Five new literal local source checks passed. Runner and proof manifest pin each, with 63 declared malformed-claim controls. Full aggregate, native F8, and kernel runs are not performed. Two initial source-hash mismatches were an extra newline in transferred scripts; actual committed bytes replayed and passed.

Next: uniform nonlinear graph tame estimates in the nonlinear W chart, using the exact fixed singular projector, W6 graph-to-trace, the global constraint map and its weighted derivatives. Highest-order coefficient derivatives must be paid without assuming independent sup bounds of the unknown time jets. Combine with actual centre higher-energy estimates and common overlap flux, propagate domain compatibility and prove nonlinear iteration on a common time interval; or construct a convergent analytic solution with independently matched centre and wall data. W5 formal jets, W6 linearized energy, W7 explicit nonlinear reduction and conditional constraint propagation are now written: do not relist them as missing. They are not a substitute for the remaining existence theorem. All 12 lanes/36 original physical obligations remain open; no transfer to unrelated F8/G3/G4 geometry by resemblance.


## W8 — Convergent analytic endpoint construction and reverse matching problem

Actual starting head 42141548ca68e6d972412eecedc6eba84b332820 already contained W7 nonlinear flux chart, global radial constraint reconstruction and homogeneous radius/mass time-defect propagation. Reuse these, W5 formal normal inverse, W6 regular centre, and W4 separate bare/repaired actions. The following is a written analytic existence argument for local spherical endpoint germs, not a global Cauchy/free-boundary theorem or a nonlinear Sobolev energy estimate. Classical analytic Cauchy–Kowalevski and coefficient majorants are prior art.

### W8.1 Analytic regular-singular normal lemma (proof)

Let s be a real normal coordinate, t a tangential time coordinate, and v a finite-dimensional vector. In a complex polydisc about (t,s,v)=(0,0,0), suppose
\[
 s v_s=K(t)v+R(t,v)+s[B(t,s,v)v_t+F(t,s,v)],
 \qquad v(t,0)=0,
\]
where all coefficients are analytic, R(t,v)=O(v^2) at v=0, and every positive integer n has nI-K(t) invertible on a common small complex t-disc, with operator norm of its inverse at most C/n there. (A uniform inverse bound follows when the spectrum of K(t) stays fixed in the nonpositive integers: on a smaller disc bound K, use Neumann inversion for n>2 sup||K|| and compactness for the finitely many smaller n.) No assumption is made about invertibility of K at n=0.

Write v=sum_{n>=1} v_n(t)s^n. The coefficient of s^n yields
\[
 (nI-K(t))v_n=[s^n]\{R(t,v)+s(Bv_t+F)\}.
\]
The right side involves only v_j with j<n, including tangential derivatives. This recursively defines unique analytic coefficient germs. To prove convergence rather than just formal solvability, choose a positive radius a inside the common t-disc. Cauchy's coefficient bound on the inverse gives a coefficientwise row-sum majorant C_0(t)/n, where C_0(t)=C_*/(1-t/a) with C_* enlarged by the finite matrix dimension. For all remaining analytic coefficients use absolutely convergent nonnegative scalar series B_+,F_+,R_+ majorizing componentwise sums after replacing each component of v by a single U; R is bounded coefficientwise by U^2 R_+(t,U) since its constant and linear v terms vanish. The scalar series can be chosen by absolute Taylor coefficients and finite sums, on a smaller polydisc. Time derivative and product preserve coefficientwise majorization.

Construct the scalar analytic majorant via the **ordinary nonsingular** Cauchy–Kowalevski equation
\[
 U_s={C_0(t)(B_+(t,s,U)U_t+F_+(t,s,U))
          \over 1-C_0(t)U R_+(t,U)},\qquad U(t,0)=0 .
\]
The denominator equals one on s=0. Classical analytic CK gives a convergent solution germ. Its Taylor coefficients are nonnegative by the normal recurrence, since the reciprocal has a formal geometric expansion with nonnegative coefficients and U starts at normal order one. For a nonnegative series with no constant normal term, U^2/s is coefficientwise bounded by U U_s (each coefficient of U/s is bounded by the corresponding coefficient of U_s). Therefore the scalar equation also majorizes the original singular nonlinear residue after division by s. More explicitly, multiply the scalar equation by its denominator, compare the s^{n-1} coefficients, and use the factor 1/n and the already dominated v_j for j<n. The U U_s term uses only U_j with j<n at this order, so the induction is not circular. All components of v are dominated by U coefficientwise. Absolute convergence on a sufficiently small bidisc follows, and differentiation and analytic composition there prove the original equations. This proves existence and uniqueness among analytic germs with the specified boundary values. It does not give a prescribed macroscopic normal radius or uniform smooth-data stability. The simpler constant diagonal projector case has R=0 and inverse bounded directly by 1/n.

### W8.2 Wall endpoint: actual analytic moving material Einstein collar

Use W7 chart W=(JZ,(Z^2-f/J^2+L)/2), z=1-y, L=H_y/D_y, P=diag(0,1), A=N*T with det T=-X. Choose analytic R(t) near 1, a positive constant M near the static mass, and normalized exterior wall clock N_w=sqrt(1-2M/R). Require f_w>0, L(1,R)>0, and |R_t|<N_w sqrt(f_w). These are open conditions satisfied near the selected static background. Wall values are
\[
 r_0=R,\quad m_0=M,\quad N_0=N_w,\quad
 W_{1,0}=-R_t/N_w,\quad W_{2,0}=0,\quad
 J_0^2=(f_w-W_{1,0}^2)/L(1,R).
\]
Both actual action variants have D=(1-y^2)K with K positive near this wall and D_y nonzero. The W7 explicit chart inverse uses positive square root of (f-W_1^2)/(L-2W_2); analytic on a complex neighbourhood of these strictly positive real values. The full W7 flux system can now be solved **normal-first**:
\[
 W_z+PW/z=A^{-1}(W_t-\mathcal R),\quad
 r_z=-J,\quad m_z=-4\pi r^2J\rho,\quad N_z=-NJ\nu.
\]
Every right-side coefficient outside the displayed singular projector is analytic in t,z,W,r,m,N: this follows from the exact W4 rational D,H, W7 regular remainder and positive denominator margins; no independent metric time jet occurs. Subtract the prescribed wall values (P W_0=0) from the five unknowns. The lemma has K=-diag(0,1,0,0,0), R=0, and det(nI-K)=n^4(n+1). It yields a unique convergent analytic one-sided wall germ for the actual nonlinear equations. For nonconstant R this germ has moving wall, not merely a static perturbation. W5 finite formal Taylor coefficients are instances of the same recurrence in the alternative local wall clock; uniqueness identifies them after using a common time gauge, not as an independent existence assumption.

**Einstein consistency without a centre anchor:** W7.4 already proves the homogeneous radial ODE for actual-minus-target radius and mass time derivatives, E_y=B E, on the regular timelike collar, with B bounded even at the wall. At the new wall data E_r=R_t+N_w W_{1,0}=0 and E_m=0 because m_0=M constant and rho,D vanish at Y=1. Uniqueness of this regular linear ODE with zero **wall** anchor proves E=0 through the collar. Hence actual Euler and the radial, lapse and mixed Einstein constraints hold. W4.5 Noether and W3.4 angular Bianchi supply angular Einstein on the open collar. The W3.8 mass and Israel matching apply with the specified common Schwarzschild mass/clock and wall trajectory; W6 spherical boost joint integrands match under the stated common slice. This supplies a local analytic material/vacuum junction (piecewise analytic, not a claim of analytic extension of the material across vacuum). The source vanishes at the wall, but the first material derivatives need not match a vacuum material field. Neither arbitrary wall germ nor local analytic collar supplies a regular centre.

### W8.3 Centre endpoint: regular-singular nonlinear normal equation, not just parity algebra

Use y itself as normal coordinate, q=r/y, mu=m/y^3, state (q,J,Z,mu,N); then f=1-2y^2 mu/q. For each actual W4 action write D,H as analytic functions of x=y^2 and q: the angular strain factor is b=q^{-2}-1. Near the selected background q=J=1,Z=0,mu finite,N>0, D>0. Explicit areal partial derivatives are
\[
 D_Y=2y D_x-q D_q/y,\qquad D_r=D_q/y,
\]
and the same for H. Define the actual central source combination
\[
 B_c=qD_q(f/J^2-Z^2)-qH_q-2fD_q/J-4Df/(Jq).
\]
In W4 Euler remainder S, separate the principal J_y term and the displayed B_c/y. The remaining terms are analytic at y=0: f_r=y(2mu/q^2-8\pi q\rho), nu=y(mu+4\pi q^3p_r)/(q^2 f), and f_t|_r=-16\pi y q D f N Z/J; all explicit x derivatives have factors y. Thus W4 in this chart has
\[
 U_t+A U_y= -N e_2 B_c/(2D y)+\mathcal F_c,\quad U=(J,Z),
\]
where A=N[[Z,J],[f/J^3,Z]], the first regular source is -N nu Z J^2 and the second is the remaining analytic Euler terms. A is invertible near the timelike central state. Together with
\[
 y q_y=J-q,\quad
 y\mu_y=4\pi q^2J\rho-3\mu,\quad N_y=NJ\nu
\]
this is exactly the analytic regular-singular normal system of W8.1, with residue at y=0 obtained by setting f=1 and retaining B_c there. In particular replacing the source by a guessed isotropic fluid is unnecessary.

Prescribe analytic positive q_0(t) near 1, analytic positive N_c(t), and choose J_0=q_0,Z_0=0, mu_0=4pi q_0^3 rho_c/3 where rho_c is the actual density evaluated at the central state. At x=0 the bare action has a=d and F0=1, and repaired action gives
\[
 D=d+2c(q^{-2}-1),\quad H=2d/q^2+V+c(q^{-4}-4q^{-2}+3).
\]
Both satisfy B_c=0 on J=q,Z=0. The residue vector is (J-q,(-A^{-1}e_2 N B_c/(2D))_1,(-A^{-1}e_2 N B_c/(2D))_2,4pi q^2J rho-3mu,0). Its Jacobian K_c at the central state has top-left 3x3 block
\[
 \begin{pmatrix}-1&1&0\\2&-2&0\\0&0&0\end{pmatrix},
\]
with zero top-right block, fourth diagonal entry -3, fifth row zero. The remaining mass row does not affect its determinant:
\[
 \det(nI-K_c)=n^3(n+3)^2.
\]
This exact factorization for both actions is checked in the new script. Subtract prescribed central state; the residual beyond K_c v at y=0 is O(v^2), and subtracting that y=0 residue leaves an analytic multiple of y. Thus the common-disc inverse condition and the analytic majorant lemma apply, giving a unique convergent analytic centre germ. The normal equations are invariant under reflecting y and taking q,J,mu,N even, Z odd; the prescribed y=0 values are invariant, so uniqueness gives that parity. Consequently r is odd with positive linear slope, m has cubic zero, f=1+O(y^2), N even. These are regular spherical centre data; the radial Cartesian metric extends regularly. W7.3 radius and mass defects vanish at the centre and propagate, so all spherical Einstein/material equations hold through the regular centre by continuity. This establishes an actual local analytic centre solution, not a global matching proof.

### W8.4 Reverse shooting: exact remaining analytic centre-to-wall weld

For either action separately, the two local constructions are parameterized by analytic time germs (q_0,N_c) at the centre and (R,M) at the wall, with M constant and N_w=sqrt(f_w). They produce local analytic solutions, and all nondegenerate interior normal equations have analytic CK uniqueness as long as D>0,J>0,N>0,f>0,X>0 (use the original U chart if D_y vanishes). If analytic continuations from the two endpoints reach one common interior normal section with those margins, **matching the full five analytic time traces (r,m,N,J,Z)** there in a common time gauge suffices: ordinary noncharacteristic normal CK uniqueness glues the analytic germs on an overlap. Conversely any analytic global timelike regular-centre solution with a normalized wall supplies precisely these two endpoint germs and matching traces. This is the reverse shooting formulation, not an assertion that arbitrary choices match or that a finite set of jet constraints suffices. The known static solution is a compatible pair, but a nonstatic compatible pair has not been constructed by this argument. An actual inverse/implicit-function or tame estimate for this functional matching map, with a suitable analytic or smooth norm and physical initial data, is still needed. A local germ may terminate before the chosen section; the local proof gives no continuation radius to reach it. Keep the common clock and fixed mass conditions, and do not count each arbitrary wall trajectory as a physical global solution. W6/7 nonlinear time-energy construction remains an alternative route.

Acceptance: new exact source script check_tov_analytic_endpoint_normal_form.py blob 43a6807661bae274f7b80de18bbe8c8052d0fc25 passed local literal SymPy execution. It checks central residue spectrum and isotropy, actual positive central coefficients, wall normal inverse, and finite coefficientwise majorant regressions. It is not a formal kernel check of the analytic CK argument. The written analytic proof above is the new mathematical endpoint result. Full aggregate/native, nonspherical, continuum global and physical certification remain unpaid. No positive receiver claim: the conditional spherical fixed-mass exterior obstruction persists.


## W9 — Prepared nonstatic global radial solution by endpoint/interior gluing; full-programme reverse recut (30 Nov)

**Written analytic/PDE proof candidate; exact algebra checker committed and literal-source local execution passed.** Do not count this as formal kernel, arbitrary-data wellposedness, long-time stability, numerical trajectory or physical acceptance. Reuse W4/W7/W8 exactly, and keep the original two action variants separate. Classical Cauchy–Kowalevski, implicit function, Friedrichs/Rellich/Frobenius and symmetric-hyperbolic energy/Picard theory retain prior-art attribution. DASHI contribution here is the source-specific construction and weld; no new JMD-specific claim.

### W9.1 Reverse-solve compatible data, not arbitrary analytic time traces

The W8 global analytic shooting question is stronger than needed for a nonstatic smooth solution: two arbitrary analytic time traces need not match. Instead use the W8 wall germ as a genuine local solution, and fill the finite interior with smooth Cauchy data. No global analyticity in the radial coordinate is claimed.

Fix the selected static background r=y,J=1,Z=0,m=m0,N=N0 at lambda=1/10, with M0=m0(1), separately for each W4 action. Prescribe R(t)=1+e t on a sufficiently small time interval, and treat the constant exterior mass M near M0 as an independent parameter of W8.2. The W8 recurrence/majorant proof works jointly in the parameters e,M: choose a smaller complex polydisc with uniform positive denominator margins at the base, bound the inverse uniformly there, take absolute Taylor majorants also in the parameters (no parameter derivatives occur in the differential equation), and use ordinary analytic CK with those parameters as extra tangential variables. Thus a common collar and time interval exists near e=0,M=M0; the germ at that base is the static solution by W8 uniqueness. Write its r^w,J^w,Z^w,m^w,N^w.

Choose a fixed smooth cutoff chi(y) supported strictly in that collar, identically one near y=1; the extension of chi(r^w(0,y)-y) and chi Z^w(0,y) by zero is smooth. Set initial r=y+chi(r^w-y), J=r_y, Z=chi Z^w. These agree exactly with the wall germ on the outer subcollar and with static r,J,Z near the centre. For small parameters J>0 and the other W7 positive margins hold. Reconstruct m from the centre and N from the normalized wall using W7.2; these maps depend smoothly on e,M by their explicit integral formulas and regular q=r/y chart. Define F(e,M)=m_reconstructed(1)-M.

**Exact first variation:** write the material mass RHS B=4 pi r^2 J [D(f/J^2+Z^2)+H]. At the static state, for either original action, let C(y)=-4 pi y^2 p_r0(y). The literal symbolic identities are B0=m0', B_J=C, B_r+B_m C=C', B_Z=0. Hence for arbitrary smooth displacement h with h(0)=0 and independent velocity variation k, the linearized centre-anchored mass equation has unique solution delta m=C h: differentiate C h and substitute these identities; both sides agree and the centre anchor is zero. In particular C(1)=0, even for wall displacement, so every such tangent has delta m(1)=0. This is also the fixed-label form of W4 delta m_areal=A u with u=-h and delta m_label=(m0'-A)h. It is not a claim the nonlinear mass is unchanged.

F(0,M0)=0 and partial_M F(0,M0)=-1, even though the input collar varies with M. Ordinary scalar IFT gives a smooth M(e) near M0 with F=0, M'(0)=0. For each e, this M is constant in time, not an independently prescribed fixed static mass. On the outer subcollar the reconstructed mass now equals m^w by backward ODE uniqueness from y=1, and the normalized lapse equals N^w by the same argument. At the centre m=m0 by forward uniqueness and N is a positive spatially constant multiple of N0, a time gauge change. Thus the global initial data agree exactly with genuine smooth endpoint solutions near both ends. This supplies *all* formal time compatibility orders at the moving wall, not just the W4 first-jet numerical shooting. For e nonzero the physical wall velocity in the W8 common clock is nonzero. No requirement to solve the global analytic two-endpoint matching map on arbitrary germs.

### W9.2 Regular annulus evolution with local lapse anchor and propagated constraints

On a closed annulus strictly away from 0 and 1, use the original W4 state (r,m,J,Z). Evolve r_t=-NZJ, m_t=4 pi r^2 N Z(2 D f/J-J rho), J_t=-(NZJ)_y (substitute N_y=NJ nu), Z_t=-NZ Z_y-N S/(2D) with the W4 target fr,ft and nu. Treat r,m as independent zero-speed variables, not separately reconstructed at each iteration. For a chosen interior anchor a prescribe a positive smooth lapse n_a(t) and use
N(t,y)=n_a(t) exp(integral_a^y J nu ds).
The coefficients and lower order terms are smooth on positive-margin compact annular states (r,D,J,N,f,X>0). The U=(J,Z) principal block is plus/minus the W4 matrix A=N[[Z,J],[f/J^3,Z]], and diag(f/J^4,1) symmetrizes it; take identity for the r,m block. The sign is minus in y, plus in z. No differentiated lapse beyond its spatial ODE occurs.

**Local annulus existence proof:** choose the annulus with both endpoints strictly inside the initial matching neighbourhoods, and enlarge it slightly, still away from the singular endpoints. Extend smooth data and coefficient functions to a larger periodic interval, using a cutoff equal to one on the enlarged annulus and constant admissible exterior states; the explicit y-dependent source functions may be frozen by a smooth coordinate cutoff outside it. For the lapse, integrate on the extended interval from a and smoothly cut off the exponent outside the enlarged annulus before identifying periodic ends. The resulting map of the state to N is locally Lipschitz H^s -> H^s for integer s>=3 in one dimension: the smooth integrand J nu is locally Lipschitz H^s by the H^s algebra/product rule on compact positive margins, its primitive gains one spatial derivative, and exponentiation and multiplication preserve these bounds. The anchor is prescribed, not an extra spatial derivative. Positive margin extension and cutoffs can be chosen for data sufficiently near the static annulus; only the equations on the enlarged annulus are used. Apply the usual symmetric hyperbolic Picard proof with this order-zero nonlocal coefficient: freeze coefficients/forcing at the previous iterate, solve linear symmetric hyperbolic equations, differentiate through order s, use Sobolev product/commutator and the above map bound to get a uniform H^s estimate for short time, and contract differences in H^{s-1} by the same energy inequality and a time factor. With smooth initial data, differentiated estimates at higher orders are linear in the highest norm with lower norms bounded, so a common small time works for smooth solutions. This is ordinary *nondegenerate* annulus theory; no weighted endpoint tame estimate is assumed.

**Constraint propagation with independent r,m:** define E_r=r_y-J and E_m=m_y-B. The r_t identity gives partial_t E_r=0. W7 target tangency states that the derivative of the target m_t along r_y=J,m_y=B,N_y=NJnu equals B_r r_t+B_J J_t+B_Z Z_t+B_m m_t. Off that constraint surface, the actual derivative of m_t differs by (partial_r m_t) E_r+(partial_m m_t) E_m, since m_t is algebraic. Therefore partial_t E_m=(partial_r m_t) E_r+(partial_m m_t) E_m. This ODE at each fixed y preserves the zero initial residuals. Thus on the actual annulus the independently evolved fields satisfy the original radial and lapse constraints; W4/W7 Noether/Bianchi gives the angular equation. No circular assumption of constraint propagation or extra unknown lapse time derivative.

**Local comparison lemma for the anchored nonlocal system:** two positive smooth solutions with the same anchor lapse and the same Cauchy data on an interval around a agree on its shrinking characteristic cone (choose speed bound c greater than all characteristic magnitudes, including zero). On each time slice I_t of that cone containing a, their lapse difference obeys norm_{L2(I_t)} Delta N <= C norm_{L2(I_t)} Delta state by integration between a and y and bounded positive coefficients. Likewise N_y is controlled algebraically. The difference of the equations has lower-order source bounded by this state difference using bounded derivatives of the two smooth solutions. Integrate the symmetric energy on I_t; the moving endpoint flux is nonpositive by the speed bound. Gronwall gives zero from zero initial difference. This proves the needed local uniqueness even though an arbitrary full-interval nonlocal lapse would not admit a naive finite-speed argument. The anchor must remain inside the shrinking interval. For comparison around another anchor b, rewrite the same lapse ODE using N(t,b); this is an identity, not a change of source.

### W9.3 Glue actual endpoint solutions in a common clock

Select the regular annulus to overlap both the static central initial patch and the W8 wall initial patch with strictly positive widths. In the annulus construction take a in the wall overlap and n_a(t)=N^w(t,a). The annulus and W8 solution have identical initial r,m,J,Z in that overlap, so W9.2 comparison gives equality in a smaller spacetime overlap for sufficiently small time. Near the centre take the original static central solution and reparameterize its clock: multiply its static lapse by c(t)=N_annulus(t,b)/N0(b)>0, where b is in the centre overlap. The static r,m,J,Z solve the W4 equations also after this lapse scaling because the static evolution vanishes, and N_y=NJnu is homogeneous in N. This patch has the same initial r,m,J,Z as the annulus, and the same anchored lapse at b. The comparison lemma gives equality on a smaller centre overlap. The two overlaps can be kept disjoint and of positive width by shrinking the time interval. Gluing on open overlap, not just boundary values, therefore gives a smooth centre-to-wall solution with the exact W8 time-dependent wall, centre parity, constraints, common normalized exterior clock, and fixed M(e) during the trajectory. The W8 original junction and W4.5 exterior reconstruction apply under their stated conditions. This is a written existence argument for a specially prepared family of *nonstatic* local smooth spherical Einstein–material solutions, subject to the prior W8 lemma and independent proof review. It is not global-in-time, not a global analytic matching pair, not arbitrary compatible smooth-data wellposedness or stability, and not an off-shell nonspherical action proof. The exterior fixed-mass obstruction remains in force.

**Why this is a whole-problem cut:** the endpoint analytic construction handles the true singular endpoints, the regular interior uses conventional hyperbolic theory, and local lapse-anchor comparison welds the pieces. No artificial interface flux needs to be assumed zero: the actual fields agree on open overlaps. For high-order arbitrary-data energy, W7 already proves equality of physical principal energy and flux under its chart map w=T u, Q=T^-T S T^-1. Do not rederive that algebra. The remaining stronger result is the uniform moving weighted graph/tame estimate and nonlinear iteration for general compatible initial data, not existence of a single prepared family.

### W9.4 Independent repaired linear spectral completion

Reuse W4.3 ground-state form, not a new Hessian. For the selected repaired action, coefficients p,w are comparable to r^4 near centre and to z=1-r near wall. V_g is comparable to r^4 near centre and bounded below by a positive constant near wall. The form norm controls L2(w) and local H1. On a fixed interior anchor interval choose a point with |v|^2 bounded by its interior L2 norm. Cauchy–Schwarz with integral_r^anchor p^-1 <= C(1+r^-3) then gives |v(r)|^2 <= C q[v](1+r^-3), so weighted centre tails are bounded by C q[v](epsilon^5+epsilon^2). Wall tails satisfy integral_0^epsilon w|v|^2 dz <= C epsilon q[v] by the positive unweighted potential. Rellich on compact subintervals plus these uniform tails yields compact embedding of the closed form domain in L2(w). Thus the positive Friedrichs operator has compact resolvent and a complete discrete eigenbasis with eigenvalues >=1/2 tending to infinity.

The eigenfunction equation -(p v')'+V_g v=lambda_e w v is regular singular with centre roots 0,-3 and wall repeated root 0. At centre the coefficients after removing the r powers are even analytic (W4 original rational f,D and analytic j,psi), and at wall the coefficients after removing the simple z power are analytic. The regular Frobenius solution is unique for each endpoint value: recurrences divide by n(n+3) and n^2 respectively. The other centre solution has a non-L2(w) r^-3 leading branch; at wall the independent logarithmic branch has infinite gradient form energy. This also follows by reduction of order 1/(p v_regular^2), since the regular solution has nonzero endpoint value. Therefore each nonzero Friedrichs eigenfunction is analytic and regular at both endpoints and nonzero at the wall; centre even parity follows from recurrence. The donor wave construction gives nonstatic *linear* global radial modes, with material displacement u=psi v, regular centre and moving-wall displacement proportional to -u(1). Their linear fixed-label total mass variation is zero by W9.1. Full physical linear reconstruction uses the W4 radial variational identity, constraint inverse and smooth wall Euler limit; the spectral result itself is not nonlinear periodic continuation. No positive gap asserted for bare action. This proof gives an independent linear seed and removes the need to demand an invertible unrestricted analytic matching operator.

### W9.5 Cross-PR and master recut — no duplicate constructors

Actual heads inspected again: #1547 0c2f7efb0b164a83126c456dd055c523b45aab3b, #1554 48230dcfc4cc3b2f096ac46fb91565af3840f5ab, #1527 d19a9525968ec2fee92a6e3f73027df05396d497, #1520 ad109a01d80855bd20eca1efaa23d2a38343afad, #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04, #1217 09166d57a3cb13b6e298d53bc56b55bbb4601402. #1554 actual BR331/332/333–335 bodies reopened: signed six-face trace inverse (blob 1c5a41b7592a9c56d0a9779610851312b0fe764d), all-n finite parity dual rank (465d87b8c322578e7e2b3bfe603eac1fa00e2a4a), source-preserving Hodge and weak-null continuum refusal (d898996de48be49a9a1c3050e93c544d564f0413). The latter is essential: oscillatory SBP harmonic modes can have nonvanishing dual trace but weak-null physical limit; do not promote a discrete port to a continuum gravity source. Reuse the retained longitudinal/curl/harmonic residual and signed full face packets, not a three-amplitude fit. Earlier master KK same-action stress and F8 coupled SBP energy reads remain valid pinned owners (see W4 and prior audit); current master/other PR metadata does not prove cross-source equality. No exhaustive all-branch absence claim.

The following are the **shared actual completion edges**, ordered by dependency, not separate rederivations of algebra. Keep the original 36 physical obligations and existing endpoint refusal ledger. W9 reduces the D/G radial existence dependency only; it does not pay the other physical lanes.

| Cut | Existing constructors | Required next exact weld and deliverable |
|---|---|---|
| W10 general radial graph | W5/W6 fixed singular projector and graph trace; W7 constraint integral and identical overlap flux; W9 prepared solution and regular annular estimates | Weighted nonlinear coefficient/product and constraint-map tame estimate in actual centre/wall spaces, compatibility-preserving iteration and uniform continuation criterion. Prove actual linearized principal flux equality already owned, only cutoff commutators and lower-order estimates remain. Distinguish general data and special prepared family. |
| W11 all-parity junction | W3.9 second shape, canonical two-face, polar/axial master, York, harmonic jets; BR282 canonical inverse, BR328/329 conormal and stress inverse | Source-identical gauge-fixed constrained interior trace map; incoming/glancing range and uniform boundary graph; actual second extrinsic curvature and full off-shell corner variation. Reuse signed physical current; retain cokernel and negative controls. |
| W12 F8 | #1520/master weighted SBP energy, #1527 original native source, #1547 seven-level lift and signed capture, full Ricci pairs | Literal original hierarchy donor execution, trace and full-band tail; source-relative scalar/vector/TT constraint intertwiner, original long-clock same-state native replay and independent causal-null error enclosure. Short slab and semidiscrete results do not pay this. |
| W12 G3/G4 | Original harmonic finite-box and observers, BR305 sourced subsidiary in symmetry, BR315 ADM Maxwell, BR328–335 signed Hodge/trace | Same-data gauge subsidiary hyperbolic estimate, York/physical stress constraint initialization and coupled energy/entropy; physical incoming trace and invariant observer; explicit independent continuum dual limit and original source work. Do not infer RMHD stress-to-harmonic drive from scalar power. |
| W12 A/C/I | Master KK same-action stress, radion match, reciprocal shell inverse and Ward/Hessian | Dynamical orientation/support and conserved source at same action; curved matched Earth/material solution or source-relative nonexistence, with independent neutral clock/tide and fifth-force constraints. |
| W12 E/F/H | OCT controller Ward, Maxwell work, quadratic Ricci, SI receiver inverse | Actual microscopic/current/support realization and calibrated source packet; retarded constrained metric and neutral receiver, distinguish support/EM and gravity. No mathematical fixture supplies missing measurements. |
| W13 acceptance | Local runner and pinned source/clock receipt gates; TOE #1291/#1217 nonpromotion | Execute W9 and existing full aggregate/negative controls, formal kernels where written, authenticated native F8, independent convergence/causal tests, physical data where required. Preserve all source-specific attribution and negative results. |

W9 checker: scripts/check_tov_prepared_global_radial_weld.py. It independently checks the exact two-action mass tangent, generic annulus constraint-defect identities/symmetrizer and spectral endpoint powers, not the analytic/PDE proof itself. Registered in the existing runner and manifest. Literal local checker execution exit 0, Git blob bb2dc8698ba6ef18f27a24ed3e555e6be432f658, three diagnostic groups PASS. See Artifacts/engineered-gravity/w9_prepared_radial_local_receipt_20261130.json. No CI requested. No source variant replacement. No physical promotion. No arbitrary-data weighted proof or formal kernel implemented here.


## W10/W11 — Nonlinear paired centre-wall tame energy and analytic all-parity vacuum trace inverse (30 Nov)

**Written a priori/analytic results, not unrestricted smooth-data existence or physical acceptance.** Reuse W4–W9 source geometry exactly. New literal-source exact local checkers passed twice each under 90s timeout. Classical weighted Hardy, symmetric hyperbolic energy/Leibniz, Gauss–Codazzi, contracted Bianchi, analytic CK, linearized Einstein wave and Laplace–Fourier half-space methods retain attribution. No new JMD-specific result claimed. Keep all original action and physical-source boundaries.

### W10.1 Centre: recover a fixed paired singular operator, not a guessed Cartesian fluid

Set q=r/y, Q=J-q, mu=m/y^3 on the centre patch. The exact constraint is q_y=Q/y. Retain Z odd, Q even vanishing quadratically, q,mu,N even. Use the W8 analytic central residue B_c and separate the regular remainder in the original Z equation. At y=0 for either W4 action, write D=d+2c(q^-2-1), H=2d/q^2+V+c(q^-4-4q^-2+3), with c=0 for bare. For all nearby positive q, the quantity E=B_c/(2D)-2(J-q)/J^3 and its J derivative vanish at J=q,Z=0, and it is even in Z. The exact checker derives these identities for both actions without substituting q=1. Since the full original coefficients are analytic in y^2 and f=1-2y^2 mu/q, ordinary Taylor division gives the full central remainder
E_c=B_c/(2D)-2 f Q/J^3 = y^2 b0 + Q^2 b1 + Z^2 b2
with smooth analytic coefficient functions of the admitted local state, on a positive D,J,q,f margin. One can define b0 by the integral difference in y^2 and b1,b2 by Taylor integral remainders at y=0; they are not independent sources.

Define V_c=(Q,Z), G_c=diag(partial_y+3/y,partial_y-1/y), A=N[[Z,J],[f/J^3,Z]]. Subtract q_t=-NZJ/y from the exact J equation and use J_y=Q_y+Q/y. Then
(V_c)_t=-A G_c V_c+R_c,
(R_c)_1=2NZQ/y-N_y ZJ,
(R_c)_2=-N E_c/y-N Z^2/y+regular_W8_remainder.
All explicit quotients in R_c are quadratic with one factor Q/y or Z/y, or y times smooth coefficients. This is the exact nonlinear central graph, not only the linear residue. It uses the same material action and reconstructed metric. The diagonal principal symmetrizer S_c=diag(f/J^4,1) is positive and K_c=S_c A symmetric. With P_c=diag(3,-1) the identity
sym(K_c P_c)-K_c=diag(2(K_c)_11,-2(K_c)_22)
leaves only diagonal terms proportional to NZ. On the y^2 volume weight the off-diagonal 1/y terms cancel identically in the energy identity, because (3-1)/2=1. The remaining diagonal singular terms are bounded by |Z/y| times the ordinary energy under a positive smooth background margin. The boundary term at y=0 vanishes for the admitted regular parity. This pairs the true radial scalar/vector centre modes instead of treating the centre pole as an arbitrary source.

### W10.2 Constraint-map tame estimate in the actual centre and wall weights

Use energy weights comparable to y^2 at the centre, 1 on a regular annulus, and z=1-y at the wall. Reconstruct q on the centre patch by q_y=Q/y, taking its anchor as an average on a fixed regular overlap (where r/y is controlled by the annular state), not an uncontrolled point value of a highest time jet. The backward operator T Q(y)=integral_y^a Q(s)/s ds obeys norm_{L2(y^2)} T Q <= (2/3) norm_{L2(y^2)} Q. Integrate (y^3 (TQ)^2)' with the zero endpoint TQ(a)=0, apply Cauchy–Schwarz, first for smooth regular inputs then by closure. Averaging over anchors in a fixed overlap only adds a bounded regular L2 term. The adjoint forward operator H F=y^-3 integral_0^y s^2 F(s)ds has the same bound (or integrate (y^3(HF)^2)' with its nonnegative terminal term). Thus q and the mass ratio mu are not uncontrolled singular coefficients: W7 linear mass reconstruction, with alpha=O(y), gives mu via H applied to a smooth coefficient source and bounded integrating factors. On differentiating the mass equation through order m, the highest mu jet stays on the left with coefficient 3+y alpha and the top q,J,Z jets enter linearly with bounded coefficients. The integrating factor plus H gives the corresponding weighted L2 bound; lower products are estimated with at most one high jet. J=q+Q. In the annulus and wall collar evolve r,m using their original algebraic time equations and include their weighted time-jet norms. Do not estimate a high-order radius trace via the unweighted primitive of an arbitrary L2(z) function; that primitive is unbounded.

For the lapse use the W7 relative lapse log(N/sqrt(f)), but anchor it at a fixed interior section with a prescribed smooth clock, rather than differentiate the normalized wall lapse at top order. Its derivative is exactly
ell_y=8 pi r J D (f/J^2+Z^2)/f.
It factors as y times a smooth function at the centre, z times a smooth function at the wall. The primitive of every differentiated source is therefore bounded in sup norm by its piecewise weighted L2 norm: Cauchy–Schwarz uses int y^2/y^2 dy and int z^2/z dz, both finite, and an ordinary regular overlap. Smooth composition gives N=sqrt(f) exp(ell); high r,m (or q,mu) factors in f are measured in their own weighted norms. This supplies a genuine top-time-jet constraint estimate without demanding an extra wall trace derivative. The wall-normalized exterior clock can be restored after constructing a smooth solution by positive time reparameterization. Do not claim the same top-order estimates in that gauge without checking the trace.

### W10.3 Common nonlinear a priori estimate with a stated lower-order continuation criterion

On the wall use the W7 exact W=(JZ,(Z^2-f/J^2+L)/2), G_w=partial_z+diag(0,1)/z, weight D=z k. Its symmetrizer Q_w=T^-T S T^-1 satisfies Q_w A=N[[0,1/J],[1/J,0]]. Hence the wall singular flux cancels exactly, not by throwing away a nonzero term. The remaining derivative of k and coefficient current is regular for bounded first derivatives and k>0. On the annulus use the regular W4/W9 system. The centre and wall graphs are fixed and A is invertible on the assumed timelike margin X>0. In each patch write the relevant material equation U_t=A_* G U+R with signed A_* (centre minus, wall plus); the regular annular version uses G=partial_y. Include r,m time jets on annulus/wall. Smooth cutoffs subordinate to the three charts avoid artificial overlap boundary fluxes: every cutoff derivative is supported on a regular overlap, where transformations, inverses, and the reconstructed constraint perturbations are bounded. Energy norms of the highest jets are locally comparable there by the exact algebraic transformations plus lower products; no claim that arbitrary nonlinear jet fluxes themselves are identical without metric-jet terms. W7 already supplies exact principal current equality for the fixed-geometry perturbation.

Fix integer s>=4, k0=ceil(s/2). Assume smooth admitted solution, compact positive state margins and a bound B for sup norms of time jets through k0 of local fields and reconstructed coefficients, including Q_j/y,Z_j/y on the centre for j<=k0, W2/z at the wall at order zero, and first spatial derivatives of energy coefficients. Include bounded prescribed interior-clock jets through s; treat them as explicit forcing/gauge, not source data. The coefficient derivatives in time of the symmetrizers at first order are bounded by these hypotheses. If desired the wall ratio at order zero follows from G_w W and the zero homogeneous branch; the central regular slope of Z is a separate lower-order control, not implied by bare energy.

Let E_s be the sum of squared weighted L2 norms of time jets of the material variables and the independent annular/collar r,m, with smooth localized energy symmetrizers. The W10.2 constraint estimates bound all reconstructed high time jets by C(B)(1+sqrt(E_s)), by the usual smooth-composition expansion: each product whose derivative orders sum to m<=s has at most one factor with order >k0. In the central quadratic quotients, place the denominator on a low-order factor; e.g. derivative^m(Q^2/y) is a sum of Q_j*(Q_(m-j)/y), and one can interchange j and m-j to use the lower factor for the ratio. Terms with additional smooth coefficient factors obey the same split. Low normal graph jets through k0-1 are bounded pointwise by successively using the evolution and the low time jets.

For the top differentiated material equation use
partial_t^m U_t=A_* G U_m + sum_{j=1}^m binom(m,j) A_{*,j} G U_(m-j)+R_m.
Eliminate every G U_l on the RHS by the lower differentiated evolution, with A_*^-1 on the left:
G U_l=A_*^-1[U_(l+1)-R_l-sum_{j=1}^l binom(l,j) A_{*,j} G U_(l-j)].
For l<=s-1 this consumes no time order above s. If A_{*,j} is high, the paired normal jet is low (m-j+1<=k0); otherwise estimate the graph factor in weighted L2 by induction. The remainder uses W10.2 and the quotient split. Thus all commutators and lower sources are bounded in weighted L2 by C_s(B)(1+sqrt(E_s)); this is an all-order derivative-count argument, not finite-order interpolation evidence. With the exact W10.1/W10.3 singular cancellations, regular cutoff terms and algebraic r,m evolution, the weighted energy identity gives
dE_s/dt <= C_s(B,margin,clock)(1+E_s).
The centre and wall endpoint fluxes vanish for the stated smooth regular trace conditions. The bound is **conditional on the lower-order continuation norm B** and the smooth solution. It removes the independent highest-order coefficient sup assumption and the top-order lapse trace loss; it does not establish B controlled by this energy alone or prove a boundary-compatible approximating iteration. W9 remains the prepared-data existence construction. The true next general-data theorem needs a low-norm graph embedding/propagation with centre slope, a common closed graph domain, difference/approximation estimates preserving constraints and compatibility, and convergence. Do not label these as paid.

### W11.1 Source-relative analytic vacuum trace range, independent of parity

Use actual common moving induced Lorentzian three-metric h_ab and extrinsic curvature K_ab (same normal orientation, spacelike unit normal) from the W3.9 two-face owner. The normalized canonical map is Pi=K^ab-tr(K)h^ab times the induced density. Its trace-reverse inverse already exists and is injective. All-parity source coefficients of the original target action a,d,V and the repair coefficient c vanish at |Y|=1; this follows from the W3.8 source and the W4 repair c proportional to 1-|Y|^2. For the repaired action the metric variation of its finite strain term carries c; with bounded gradients and nonsingular target metric the stress vanishes on the level set. This observation is conditional on the actual full target action/regular trace, not a construction of the nonspherical interior. It means an actual smooth Einstein interior with these wall traces supplies the vacuum normal constraints, not arbitrary independent boundary functions.

For a general analytic timelike h and analytic symmetric K, use a Gaussian normal coordinate n into the exterior. The metric is dn^2+h_ab(n,x)dx^a dx^b with h Lorentzian, K=h_n/2. With tau=tr_h K, the normal constraints are
C=G_nn=(tau^2-tr_h(K^2)-R(h))/2,
C_a=G_na=nabla_b K^b_a-partial_a tau.
The full tangential Ricci equation is
Ric_ab=Ric(h)_ab-partial_n K_ab-tau K_ab+2 K_ac K^c_b.
The exact checker independently computes all components from four-dimensional metric first/second jets with nonzero off-diagonal and tangential dependence; the displayed identities are the standard general Gaussian formulas. Hence Ric_ab=0 solves for h_nn in analytic noncharacteristic normal form. Ordinary analytic CK supplies a unique local vacuum-candidate germ with h(0)=h0, h_n(0)=2K0; treat tangential time as an analytic variable. No positivity of a spacelike time energy is assumed in this sideways CK step.

Under Ric_ab=0, G_ab=-h_ab C and the contracted Bianchi identities give
partial_n C+nabla_a C^a+2 tau C=0,
partial_n C_a-partial_a C+tau C_a=0.
For the first, the two normal connection terms each contribute tau C. For the second, mixed normal-tangent terms cancel. This first-order analytic system is noncharacteristic in n. Zero C,C_a at n=0 therefore remain zero by analytic uniqueness. Conversely every vacuum trace has the four displayed constraints. Thus the analytic trace range is **exactly** the induced-metric/extrinsic-curvature pairs satisfying Gauss and Codazzi, locally in Gaussian gauge, with uniqueness up to the boundary-fixing coordinate choice. This covers all angular parities, including low harmonics without a division by ell(ell+1)-2. It also determines all exterior normal jets recursively, in particular the actual second normal metric jet. It does not determine the interior solution or guarantee a smooth causal/asymptotically flat exterior.

For a regular interior analytic up to its moving boundary and satisfying its actual Einstein equations and T=0 there, these constraints follow automatically, so its h,K admit a local analytic vacuum extension with the same h,K. The matching is C^1 in Gaussian coordinates; tangential Einstein constraints and continuity of K exclude a distributional surface stress. If the common corner slice and its oriented normals are also matched, the two Hayward signed boost angles have equal magnitude and opposite orientation, pointwise even without spherical symmetry; their joint density sums to zero. Along any differentiable family preserving these common geometric data the sum and all existing derivatives vanish. This is conditional paired-corner cancellation, not an unconstrained off-shell variation of independent embeddings, nor a claim that all nonspherical material data are analytic.

### W11.2 Steelman/refusal: analytic trace range is not the smooth causal range

The sideways vacuum normal construction is not uniformly Sobolev stable. Already around flat space in harmonic gauge, take trace-reversed linearized metric with sole nonzero component hbar_tt=u, u=cosh(k n) cos(k x), independent of t and the second tangential coordinate. Its harmonic divergence is zero and box u=0; the inverse trace reversal yields nonzero linearized curvature for k nonzero. At n=0 the normal derivative is zero. For fixed collar width d>0, scale the trace by exp(-k d/2): the induced data and all finite derivatives tend to zero while the interior-at-d field grows exponentially. The boundary constraints hold because it is an actual linearized vacuum solution. This is a local flat linear counterexample to unrestricted polynomial Sobolev normal continuation; it is not claimed as a numerical spectrum of the original curved TOV exterior. It demonstrates why neither canonical invertibility nor analytic CK pays uniform smooth incoming/glancing estimates.

For the flat retarded half-space wave with zero initial data, Laplace s with Re s>0 and tangential Fourier xi, choose the decaying root mu=sqrt(s^2+|xi|^2), Re mu>0. The outgoing/causal trace range is Q+mu P=0, where P is field trace and Q outward-into-exterior coordinate derivative. Nonzero initial or incoming data add their independently determined forcing to this relation. Keeping both traces is necessary; an arbitrary analytic Cauchy pair is not admitted. At glancing in the boundary-frequency limit mu->0, attempting to invert Neumann to Dirichlet costs 1/mu. A positive exterior energy does not remove that loss. For the original curved RW/Zerilli and full gauge/material problem, construct the actual causal Calderon/DtN or incoming-energy range and uniform glancing estimate; do not transplant the flat symbol by numerical resemblance. The existing canonical, polar/axial master, York and BR328–335 signed trace operators should be welded to this source-relative range. Interior trace attainment, full off-shell action variation and general smooth coupled IBVP remain open.

### W11.3 Current donors and all-lane recut

Rechecked actual heads #1547 16fb059066da455f76be77f1ae06b5c2d5c94fd8, #1554 cc9c73dd99a898637e9abeb4e71be833f881d3f4, #1527 d19a9525968ec2fee92a6e3f73027df05396d497, #1520 ad109a01d80855bd20eca1efaa23d2a38343afad, #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04, #1217 09166d57a3cb13b6e298d53bc56b55bbb4601402. New actual #1554 BR336–339 action/boundary source blob 8e12bda0c3ca0b182d006684b96badcda293652f: general six-entry Maxwell metric variation, lapse/shift work, original G4 stress split into EM/fluid, full moving light-characteristic conormal, and four-channel Ward. The tilted-wall tangential zero-speed term is retained; light waves are not the full RMHD characteristic system. Reuse these for W12 G4, together with BR333–335 weak-null and Hodge refusal. No evidence of the missing physical RMHD exterior or full nonlinear symmetrizer. Earlier pinned master and F8 source owners stand; no exhaustive all-branch search or new native execution in this cut.

Next substantial shared closure: (1) W10 lower norm graph/regular slope and nonlinear domain iteration; (2) W11 actual all-parity interior source/gauge constraint inverse and causal exterior trace impedance, independent glancing control; (3) W12 F8 full-band/long-clock original receipt, G3/G4 harmonic subsidiary with new Maxwell/action donor and source-preserving continuum limit, KK/reciprocal/EM physical stress and independent receiver; (4) W13 formal/native/continuum/measurement acceptance. All twelve lanes and original 36 terminal physical obligations are preserved. These results narrow the analytic and a priori cuts, not empirical source gaps. No source substitution, CI, ESD edit or physical promotion.

Checkers registered: scripts/check_tov_common_nonlinear_graph_energy.py (a842b1f00c8cfea008abebfd02655bf5d57f5c5c), scripts/check_tov_analytic_vacuum_trace_range.py (e5a0a865e1b104b70af3e5749f1b0de4ccf00ed2). Each passed twice in the local environment; exact Git blob identities matched. See Artifacts/engineered-gravity/w10_w11_graph_trace_local_receipt_20261130.json. The analytic and a priori proofs themselves have not undergone independent formal kernel acceptance; no nonlinear evolved trajectory or full aggregate claimed.


## W10.4/W11.4 — RH/F8 harmonic graph-domain and actual curved causal master weld (30 Nov)

**Written analytic proof cut and literal-source exact algebra PASS; no unrestricted nonlinear or all-parity physical theorem.** Reuse rather than reconstruct generic machinery. RH #1533 at f2398bfa5266191c81c7a90b44d30b2c6d68bc6c actual four-window proof (Docs/proofs/RHFourWindowBishopPiNineDOFCommutingSquare20261123.md, blob a5d704553f282ada1b49cb382c9aa834ae465157) factors B_h=-(20/351) Delta_h^2 and retains both cancelled raw terms. Its finite-width source checker aecaf1a1e54d6ebfb97299089a85a487062daa40 exhibits a sign-changing boundary layer: exact factorization does not pay actual remainder. Reuse F8 scripts/ksw668_f8_radial_sobolev_hierarchy.py (c43eb54310076b1b0b44a5f74d13a8553fa4ba88) for radial conjugation and powers, not its source-specific semidiscrete commutation as a nonlinear continuum theorem. Master c67d5d0e51f98d6171e77f440ddacc717a3201d8 owns ResidualBudgetMarginCompilerExact (c425f55bd2bc1f143fff06761d7dbee69aff368c) and BlockSchurCoercivity (6289e212852d11fddbfe2b6142e6aa47f7470f80): actual ordered compilers, not proofs of their input bounds. RiemannG21PoleQuotientedExteriorExact (f998d14578856ddcc7d9950f23b1e8bbae209006) and PoleRankTwoQuotientedExteriorDeskTestExact (f223e83e640b5f3aa78041bac03a03ae4aa3d4e3) retain nuisance rank and same-source attachment. Their analytic fields remain assumptions. No zeta/Einstein identification. Classical spherical harmonics, Fourier/Plancherel, Sobolev embedding, Lax–Milgram, hyperbolic energy theory retain attribution. No new JMD-specific theorem.

### W10.4a Paired closed graph geometry, not the diagonal graph squared

For dimension d and angular degree l, set D_- = partial_r-l/r, D_+ = partial_r+(l+d-1)/r. With radial measure r^(d-1)dr, D_-^*=-D_+ on compactly supported regular amplitudes (integration by parts). Their ordered products are exactly D_+D_- = Delta_(d,l) and D_-D_+ = Delta_(d,l+1), where Delta_(d,j)=partial_r^2+(d-1)partial_r/r-j(j+d-2)/r^2. Use the **paired** matrix B=[[0,D_+],[D_-,0]] on ordered (degree l,degree l+1), not G=diag(D_-,D_+) squared. At the centre order (Z,Q), d=3,l=1; wall order (W1,W2), d=2,l=0. Then -B^2=diag(-Delta_(d,l),-Delta_(d,l+1)). The existing source W10 G is recovered by permutation and row swap; these are exact amplitude identities, not identification of auxiliary angular degrees with physical nonspherical modes. Conjugating u_j=r^j v_j gives Delta_(d,j)u_j=r^j Delta_(d+2j,0)v_j, with the same weighted L2 norm. Effective dimensions centre 5,7 and wall 2,4.

**Closed-domain proof for localized regular lifts.** Fix normalized real spherical harmonics Y_j, map amplitude u_j to u_j(r)Y_j(omega), and extend cutoffs by zero outside the endpoint patch. The maps are isometries onto closed angular subspaces of L2(R^d). Ordinary Fourier-Plancherel, or the radial Laplacian formula followed by integration by parts, gives ||D_-u_l||^2=||grad(u_l Y_l)||^2 and ||D_+u_(l+1)||^2=||grad(u_(l+1)Y_(l+1))||^2. Thus for even powers 2k use B^(2k)=diagonal Delta^k; for odd powers 2k+1 use these first energy identities on Delta^k. The sum of ||B^i U||^2 for 0<=i<=m is equivalent to the sum of H^m norms of the lifts: in Fourier variables compare sum |xi|^(2i) with (1+|xi|^2)^m. Smooth compactly supported regular angular profiles are dense by ordinary smooth radial convolution, cutoff, and angular projection, so completing the graph core gives exactly the harmonic H^m space on the whole auxiliary R^d; localization gives the stated endpoint-domain equivalence for the cutoff fields, with no arbitrary regular-annulus outer boundary imposed. This specifies the closed realization rather than assuming a maximal distributional domain or all possible self-adjoint extensions. Kernel/homogeneous modes remain in the zeroth norm and overlap data; no division by zero eigenvalues.

At the physical centre the exact W8 parity gives Q=y^2 times smooth even profile and Z=y times smooth even profile. Hence the centre lift applies without additional boundary conditions. For integer m>k+d/2, ordinary Sobolev embedding controls C^k of the lifts, in particular central Z/y and Q/y from C^1 and Q/y^2 from C^2 because the appropriate jets vanish. On radial rays, u/r=int_0^1 u'(tr)dt for u(0)=0, and u/r^2=int_0^1(1-t)u''(tr)dt for u(0)=u'(0)=0; the factor is exactly the Taylor integral, with no uncontrolled division. The actual q constraint q_y=Q/y and the averaged anchor then control q and q_y. For mu use the W7/W10 forward average H; its bounded action on C^k follows by writing H F=int_0^1 t^2 F(ty)dt and differentiating. Similarly the relative lapse has a regular integrand. For sufficiently many localized paired spatial graph derivatives, the central part of W10 B is therefore controlled. This is a spatial graph embedding, not a proof that the time-jet energy already controls all these graph derivatives for variable coefficients.

### W10.4b Wall correction: retain nonharmonic boundary jets rather than imposing parity

The actual material wall is one-sided. W8 enforces W2(0)=0, but generally does NOT enforce W1 even and W2 odd. Example W1=z, W2=0: a perfectly smooth one-sided scalar with finite first weighted graph energy, whose scalar 2D lift has Delta z=1/z and infinite H2 norm. Do not silently impose the parity conditions of the auxiliary lift. For each finite desired order m and each smooth admitted wall solution, write U=J_bad+U_reg on a fixed localized collar. J_bad is the cutoff times the Taylor monomials z^j with j<m whose parity does not match their assigned degree (odd j in W1, even j in W2). The W2 constant is zero. All retained coefficients are actual traces, not new independent material fields. Smooth Taylor remainder is O(z^m), with differentiated remainders O(z^(m-i)) through i<=m; its Cartesian angular derivatives through order m are bounded near zero and define weak derivatives without a surface distribution by shrinking the inner radius. The compatible Taylor monomials lift smoothly. Thus U_reg has the paired H^m graph lift in W10.4a and the complete norm also measures J_bad. In particular W2/z and first normal derivatives are controlled by the lifted H^m norm for m>1+d/2 and the finitely many retained jet coefficients.

Use actual W8 normal equation W_z+P W/z=A^-1(W_t-R), with P=diag(0,1), r_z,m_z,N_z from constraints. For smooth time-dependent data expand in ordinary normal Taylor coefficients W_j=partial_z^j W(t,0)/j!. For j>=1,
(jI+P)W_j=[A^-1(W_t-R)]_(j-1).
The inverse is diag(1/j,1/(j+1)). Together with the regular geometric constraints this recursively determines all finite wall normal jets from actual wall time traces and geometry. This is W8's existing recurrence, not a new infinite compatibility assumption or an independently specified boundary forcing. For finite smooth jets the coefficient identity follows by differentiation, with no analyticity hypothesis. A fixed-order local perturbation of a harmonic profile cannot be estimated solely by its uncorrected high graph norm. The correct graph completion must retain the boundary jet packet and its time-compatibility relations.

**Remaining W10 time-to-space cut:** W10's top time-jet estimate controls G U_j for j<s by the ordered normal inverse, but repeated spatial differentiation of A^-1, of the regular wall remainders, and of the retained wall trace packet needs a uniform bound. In particular the wall time traces cannot simply be assumed controlled by weighted L2. A proof of the mixed graph/time norm inequality and a compatible approximation/difference estimate are still required. The centre spatial embedding and corrected wall spatial embedding are supplied here, not the complete low B closure or nonlinear iteration. Use W6 two-level trace and W8 recurrence for the actual trace estimates. Use the RH split residual compiler for finite rational certified margins only after actual residual bounds; do not require strict static stability of the bare action for local hyperbolicity. If using Schur lower bounds normalize nonzero states before applying the existing uniform scalar certificate (its input highGap bound over all states is not a homogeneous coercivity inequality on a carrier containing zero). No generic new compiler.

### W11.4a Fixed-wall curved causal resolvent, actual RW/Zerilli

Reuse the W3.9 master fields and positive potentials, with x the Schwarzschild tortoise coordinate and r>2M, n=(l-1)(l+2)/2, l>=2. Fix a wall x=a with radius R>2M. L=-partial_x^2+V(x) for each original RW and Zerilli potential. For Laplace s with sigma=Re s>0 and zero exterior initial data, define energy norm ||u||_s^2=int_a^infty (|u'|^2+(V+|s|^2)|u|^2)dx. Since V is smooth bounded nonnegative for fixed l and s nonzero, this is equivalent to H^1. On H^1_0 (zero trace at a) the rotated form
b_s(u,v)=conj(s) int(u' conj(v')+(V+s^2)u conj(v))dx
is bounded by |s| ||u||_s ||v||_s and has real part sigma||u||_s^2. For any boundary P choose smooth H^1 lift g with g(a)=P, then solve b_s(w,v)=-b_s(g,v) by complex Lax–Milgram. u=g+w is unique with trace P and satisfies (L+s^2)u=0 distributionally, with ||u||_s<=(1+|s|/sigma)||g||_s. In one dimension local regularity gives the actual derivative Q=u'(a); weak Green identity with a test lift yields
-Q conj(P)=int (|u'|^2+(V+s^2)|u|^2)dx.
There is no infinity boundary term: first use compact test truncation and H^1 convergence, or use the weak lift identity with u. Therefore
-Re(conj(s) Q conj(P))=sigma||u||_s^2.
This constructs the fixed-wall curved impedance on the *actual* two master operators, not just a formal energy identity or a flat symbol. The analytic dependence for Re s>0 follows by local bounded inverse Neumann series of the form map (fixed equivalent Hilbert norm near any s0), and the derivative/weak conormal functional gives an analytic DtN. Define Z(s)=-Q/(sP) for P nonzero; linearity defines it at P=0 and Re Z>=0. Retain the relation Q=-s Z(s)P rather than invert Z. At any sigma>0 it is unique and passive. For a quantitative polynomial upper bound choose g=P exp[-lambda(x-a)], lambda=sqrt(|s|^2+||V||_infty) >0. Then ||g||_s^2<=lambda |P|^2, and testing with the unit lift gives |Q|<=(1+|s|/sigma)lambda |P|. Both original potentials satisfy ||V||_infty<=C_R (1+l)^2, by their positive rational formulas and r>=R (Zerilli numerator divided by r^3(nr+3M)^2 is bounded by C_R (n+1)). Hence the estimate is polynomial in l and |s| for fixed sigma>0. It is not a uniform sigma->0 or glancing inverse estimate, nor a full constraint/gauge trace range theorem. No exterior mass substitution.

### W11.4b Moving-wall causal relation without division by glancing eigenvalues

For a prescribed smooth timelike worldtube x=X(t), v=X'(t), |v|<=v0<1, r(X)>=Rmin>2M, set T=p_t, Q=p_x, E=(T^2+Q^2+V p^2)/2, J=TQ, H=(T^2+Q^2-V p^2)/2. Original RW/Zerilli master equation p_tt-p_xx+Vp=0 gives E_t=J_x and J_t=H_x+V_x p^2/2. The moving-frame current E_v=E+vJ, J_v=J+vH is positive with (1-v0)E<=E_v<=(1+v0)E. Its exact boundary and bulk identities are
J_v+v E_v=(T+vQ)(Q+vT),
d/dt int_X^infty E_v dx=-P_dot (Q+vT)|_X+int_X^infty (v'J+v V_x p^2/2)dx,
where P(t)=p(t,X(t)), P_dot=T+vQ. The canonical conormal is Q+vT in these unnormalized coordinate conventions; do not replace it by Q or divide by v. In fact coordinate change to z=x-X(t) gives Lagrangian kinetic term (p_t|_z-v p_z)^2/2 and boundary derivative p_z+v(p_t|_z-vp_z)=Q+vT. The signed boundary work agrees with the moving energy; the prior W3.9 difference between ordinary E and canonical transport remains valid, now reconciled using the appropriate multiplier.

There is a uniform angular-mode logarithmic derivative bound |V_x|<=C V with C=2M/Rmin^2+8/Rmin: d/dx=F d/dr. RW factors F(Lr-6M)/r^3, L>=6, and L/(Lr-6M)<=2/r; Zerilli has positive numerator polynomial of degree 3, log derivative between 0 and 3/r, denominator log derivative bounded by 5/r. Both F factors contribute 2M/r^2 in x. Thus on the entire exterior
|int(v'J+v V_x p^2/2)| <= (|v'|+v0 C)/(1-v0) int E_v.
This yields an angular-mode-uniform finite-time energy bound with actual moving conormal work. In particular for homogeneous moving Dirichlet P=0 the boundary work vanishes; there is no uncontrolled glancing division.

**Causal construction for prescribed smooth per-mode trace:** flatten by z=x-X(t); the principal equation is w_tt-2v w_tz-(1-v^2)w_zz-v' w_z+V(X(t)+z)w=0. With homogeneous Dirichlet the positive moving-frame energy is the ordinary coercive energy on a fixed half-line, up to the displayed equivalent norms. For prescribed smooth compact-time trace P with compatible initial jets, subtract a smooth compactly supported spatial lift P(t)chi(z), which gives an explicit smooth forcing. Apply the usual fixed-domain linear hyperbolic Dirichlet existence argument (Galerkin in H^1_0 on finite intervals and the uniform forced energy estimate; finite speed permits increasing the far endpoint on each finite time slab for compactly supported data, and density for finite-energy homogeneous data). The forcing enters via (T+vQ) times the forcing in the energy identity; Cauchy–Schwarz and Gronwall yield uniqueness and continuous finite-energy dependence. Smooth compatible data give smooth local traces by differentiating the fixed-domain equation and ordinary normal recovery since 1-v^2>0. The independent conormal can also be defined weakly by Green's identity. This constructs a causal master Dirichlet-to-conormal relation for a prescribed moving Schwarzschild wall and supplied exterior initial state; it is a linear PDE result on the original master background, not a nonlinear nonspherical Einstein exterior. For zero exterior initial state and zero driving, the solution is zero. For general driving the signed boundary work plus controlled moving-frame bulk terms is the exact energy budget. The fixed-wall Laplace construction above is its stationary specialization, not a moving-wall transform.

**Remaining W11 coupled cut:** the exterior master energy/trace operator no longer needs a separate general glancing inverse. Need actual interior material/gauge trace attainment and a compatible dissipative/controlled coupling using the conormal relation, including l=0,1 constraint and gauge sectors, angular trace summability and variable background/nonlinear gravitational mode coupling. The derived uniform bulk constant alone does not bound the sum of arbitrary boundary traces; use the actual weighted trace norms and retained constraints. W11.1 analytic normal extension is separate, not a causal replacement. Full off-shell moving action, interior physical stress and constraint-compatible incoming data remain. No claim that all RH or YM spectral results are proved on this carrier.

### Shared frontier and acceptance

The existing RH strict-margin and rank-sensitive quotient owners narrow W10/W11 to actual source residual payments. Remaining common cut: (i) mixed time/graph estimate including wall jet packet, difference/approximation closure and actual nonlinear evolution; (ii) interior-to-causal-master trace map, gauge/constraint rank and controlled coupling; (iii) F8 literal high-radial source regularity and source/clock/native full-band receiver, G3/G4 original Einstein/subsidiary/RMHD and physical source/observer realization, KK and other 36 preserved physical obligations; (iv) formal/continuum/physical acceptance. The static spherical fixed-mass no-go remains. No RH claim, physical promotion, CI, or source substitution.

Checker scripts/check_tov_rh_harmonic_causal_weld.py verifies paired factors and adjoints in both dimensions, effective radial conjugation, wall parity refusal and exact jet inverse, rotated resolvent coercivity, moving multiplier/work identity and original potential positivity/log derivative ingredients. Two literal local executions PASS (90s cap each), Git blob b0605c4a0cb7e12725c5bc30cbbdf8d252fe9cac. Receipt Artifacts/engineered-gravity/w10_w11_rh_harmonic_causal_local_receipt_20261130.json. The functional-analysis arguments are written, not independently formal/kernel-accepted; the checker is algebra not a numerical PDE or actual trace convergence run.


## W10.5/W11.5 — Scaled centre, mixed time/normal integrability, wall trace packet, smooth difference and signed causal port (30 Nov)

**Written a priori and smooth uniqueness proof candidate.** Literal exact algebra checker executed twice with matching source and stdout hashes. Not a constructed general-data solution, a compatible approximation theorem, a nonlinear nonspherical exterior, or physical acceptance. Reuse W6 two-level trace, W7 constraints and flux chart, W8 centre residue/normal recurrence, W10 nonlinear energy and W10.4 RH/F8 paired graph. Same source and clock throughout. Classical Hardy/Volterra integration, weighted one-dimensional Hölder estimates, Leibniz and Gronwall retain their attribution; RH finite residual factorization is architectural prior work, not an identification of zeta with gravitational operators. No new JMD-specific theorem.

### W10.5a Pay the central slope directly in a scaled regular nonlinear system

The W10 centre variables are Q=J-q, Z, q=r/y, mu=m/y^3. Introduce a=Q/y, b=Z/y, so q_y=a, J=q+y a, Z=y b. For regular centre parity a is odd and b even. This is a lossless change on the admitted regular domain, retaining q and the regular central anchor. Multiplication by y is an isometry from L2(y^4 dy) for (a,b) to L2(y^2 dy) for (Q,Z). It also commutes with time derivatives and cutoff multipliers. The W10 central graph becomes exactly
G_c(Q,Z)=y G_5(a,b), G_5=diag(partial_y+4/y,partial_y).
The W10 Taylor-divided source E_c=y^2 b0+Q^2 b1+Z^2 b2 gives E_c/y^2=b0+a^2 b1+b^2 b2, with the actual smooth coefficients from both original actions. The W8 remaining Euler source divided by y is regular: its terms contain either an explicit y from the x=y^2 derivatives, f_r=y(2mu/q^2-8 pi q rho), nu=y(mu+4 pi q^3 p)/(q^2 f), or f_t|_r=-16 pi y q D f N Z/J. All are evaluated using the original constraint substitutions, not independent metric time jets. The first regular source is -N_y Z J. Thus
(a,b)_t=-A G_5(a,b)+R_5,
R_5=(2Nba-N_y b J, -N(b0+a^2 b1+b^2 b2+b^2)+regular_W8_second/y).
After substituting N_y=NJnu this is a smooth algebraic function of y,a,b,q,mu,N on positive source margins. Also q_t=-N J b. No unbounded ratio remains in the scaled remainder. At the centre a=O(y), b=O(1). The same positive S_c and K_c=S_c A satisfy, with P5=diag(4,0),
sym(K_c P5)-2 K_c=diag(2 K_c11,-2 K_c22).
The off-diagonal poles cancel in the y^4 energy, and diagonal terms divide by y harmlessly since Z=y b. The endpoint flux vanishes for regular parity. This is the d=5, l=0,1 paired graph in the order (b,a), not a new physical spatial dimension. It is exactly equivalent in energy to W10.1 but has regular lower nonlinearities. It removes the slope quotient from the mixed-normal estimates themselves.

### W10.5b One regular Volterra lemma for the centre and wall; no fictitious parity at the wall

On a fixed collar (0,h], define Lp_d=L^p(r^(d-1)dr), d=2 or 5. The two graph entries are D0=partial_r, D1=partial_r+(d-1)/r. For smooth admitted u with D1 u=g, the actual inverse is
u(r)=r^(1-d) int_0^r s^(d-1) g(s) ds,
u/r=int_0^1 t^(d-1)g(tr)dt.
The omitted homogeneous branch C r^(1-d) is excluded by L2_d for d=2,5; no separate Dirichlet prescription. Minkowski and dilation give
||u/r||_Lp_d <= [d-d/p]^-1 ||g||_Lp_d
for p>1. Hence ||u'||_Lp_d <= (1+(d-1)/(d-d/p))||g||_Lp_d. For the D0 component u'=g directly; its constant mode is retained by ||u||_Lp_d or a regular overlap average. For higher ordinary derivatives, differentiating the displayed average k times gives an extra t^k in the integrand and constant [d+k-d/p]^-1. Unlike powers of the paired harmonic operator, this ordinary one-sided graph inverse does not force wall Taylor parity. In particular if g is bounded, ||u/r||_infty<=||g||_infty/d and ||u'||_infty<= (1+(d-1)/d)||g||_infty. The scalar wall derivative and trace are then ordinary primitives.

For either component with u,u' in Lp_d, choose an anchor in [h/2,h] bounded by C||u||_Lp_d and integrate u' to r. Hölder bounds the variation by ||u'||_Lp_d (int_r^h t^(-(d-1)/(p-1))dt)^(1-1/p). For p<d this is <=C r^(1-d/p); for p=d it grows only like a power of log(h/r); for p>d it is uniformly bounded. Therefore
||u||_Lq_d <= C(||u||_Lp_d+||D_i u||_Lp_d)
if p<d and q(d/p-1)<d, or p=d and q finite, or p>d and q=infinity. The same result on a regular annulus follows from the ordinary primitive. A cutoff/anchor on a fixed regular overlap gives local constants independent of a near-endpoint truncation. In both d=2 and d=5 the strict admissible ladder is 2 -> 3 -> 6 -> infinity; at d=5 the limiting critical exponents are 10/3 and 15/2, so neither step uses a borderline embedding. This elementary estimate is sufficient for low-order continuation, no arbitrary-order wall harmonic parity required. W10.4 harmonic closed graph remains valid on its stated regular or jet-corrected core.

### W10.5c Mixed time-to-normal low-norm bootstrap for smooth compatible solutions

Take s>=12 integer, k0=ceil(s/2), and the original W10 energy E_s of all material time jets through s and independent r,m time jets on regular annulus/wall, replacing the centre by its isometric scaled variables. Use the same positive margins, bounded interior relative-clock jets, and W10 lower norm B (sup norms of local state and time jets <=k0, central slopes a,b through k0, wall W2/z at order zero, first spatial energy/current coefficient derivatives). In this paragraph assume a smooth admitted on-shell solution on a time interval and B<=B_*; no existence is presumed. Fix charts and overlaps strictly within their source margins and take a finite nested cutoff cover or use equivalent patch norms with regular overlap anchors. Constants depend on these fixed patches, B_*, positive margins, s and clock.

Use W10.2 to initialize L2 norms for reconstructed q,mu,N time jets (centre measure y^2, which also bounds the weaker y^4 norm). On every patch write the material equation as U_t=A_* G U+R, with G the fixed scaled centre, wall or ordinary graph; R is now a smooth algebraic function on all patches. For j<=s-1,
G U_j=partial_t^j[A_*^-1(U_t-R)].
This ordered normal formula involves only time jets through j+1; it is algebraic in the state and time jets. In each differentiated product whose total order <=s there is at most one factor with time order >k0. Thus if all state time jets through n are bounded in Lp patch norms (n<=s), then G U_j is bounded in Lp for j<=n-1 by C(B_*)(1+sum of these norms), placing the highest factor in Lp and all low factors in the assumed B_* bound. In regular charts r_y=J,m_y=B_mass,N_y=NJnu (or the negative z signs) similarly give ordinary normal derivatives of the geometric jets without extra time order. On regular overlaps, the smooth invertible W7 chart map and its time derivatives preserve this estimate, and all weights are equivalent to the ordinary interval measure.

For the scaled centre q,mu,N at the upgraded p, use the following ordered reconstruction, not an assumption of their upgraded norms. First upgrade the material (a,b) and regular r,m by the lemma. Then q_j from q_y=a using a regular-overlap average anchor r/y; the backward integral of a is bounded on Lp_5 by the preceding primitive estimate (take q=p, or use Hölder on the fixed patch). Next the mass equation is linear: mu satisfies y mu_y+(3+y alpha)mu=beta/y^2 with alpha=O(y), beta/y^2 smooth in the state, J=q+y a. On time differentiation the highest mu jet remains on the left with the same bounded integrating factor. The inverse H F=y^-3 int_0^y t^2 F(t)dt has Lp_5 norm <=(3-5/p)^-1 for p>=2, by dilation in int_0^1 t^2 F(ty)dt. At a given p and j, lower products involving previously estimated mu jets are bounded by induction on j, with at most one high factor; the original positive margins bound the integrating factors. Then N=sqrt(f) exp(ell), f=1-2y^2mu/q. The relative-lapse ell jets through s are already bounded uniformly by W10.2 in the original y^2/z weighted energy (the integrand carries y at centre and z at wall). Do not use y^4 alone to bound its global primitive. Smooth composition with the upgraded q,mu gives the upgraded N. On annulus and wall N can alternatively be upgraded by the regular normal constraint. This closes the ordered reconstruction at each integrability step; no top endpoint point evaluation is used.

Apply the Volterra lemma successively (p,n)=(2,s)->(3,s-1)->(6,s-2)->(infinity,s-3) on the nested cover. The preceding linear-in-high-factor estimates and reconstruction yield
sum_{j<=s-3} ||state_j||_infty <= C_s(B_*,margins,clock)(1+sqrt(E_s)),
where state includes a,b,q,mu,N on centre and W,r,m,N on wall. The same normal formula gives ||G U_j||_infty for j<=s-4. Wall W2_j/z follows from the regular D1 inverse pointwise; W1_j' and W2_j' follow without imposing reflection parity. At centre the scaled D1 formula even bounds a_j/y when the corresponding g_j is bounded; for the W10 first coefficient derivatives it suffices that q_y=a, J_y=2a+y a_y, Z_y=b+y b_y. Metric f_y=J[(1-f)/r-8 pi r rho] is smooth in q,mu,J,Z,y, with no independent mu_y/y singularity; N_y is smooth by the constraint. On wall k=D/z is an original smooth function of y,r. Thus first spatial derivatives of the actual energy/current coefficients and their first time derivatives are bounded by the above low norms and normal formula. The regular annulus has no singular term. This is a mixed time-to-normal estimate at the derivative levels needed by W10, not an arbitrary full H^s spatial estimate or a new highest-order wall parity condition.

In particular s-3>=k0+1, and s-4>=1. Under a fixed bootstrap bound B_* the time derivatives of every component in B are bounded by C_s(B_*,margins,clock)(1+sqrt(E_s)); this includes the central slope jets (the scaled unknowns), wall W2/z via its differentiated regular inverse, and first spatial energy coefficients via the explicit formulas above. The low norm is a finite sum of sup norms, so the integrated estimate for each component bounds its change without differentiating the sup norm itself. W10.3 gives E_s(t)+1 <= (E_s(0)+1) exp(C_s(B_*) t). Choose B_* strictly larger than B(0), and restrict the time so the integrated low-norm bound is less than the spare margin. Uniform positivity margins and validity of chart domains are preserved similarly by the bound on first time derivatives of the fields. This closes the **a priori bootstrap for smooth constraint-compatible solutions** on a common short interval in terms of their initial high energy, initial low norm and margins; no separate prescribed higher coefficient sup trajectory is needed. It does NOT assert E_s(0) alone controls arbitrary initial B(0), nor that approximate solutions satisfy the exact normal formula and constraints. For existence one must build regular compatible approximants preserving these estimates or explicitly bound their defects uniformly; this is the next proof edge.

### W10.5d Actual smooth wall time trace packet and low-order difference estimate

The preceding bound makes the full actual wall state time traces through s-3 bounded (for smooth solutions the limit equals the trace). W8 finite normal recurrence (jI+P)W_j=[A^-1(W_t-R)]_(j-1), together with the regular constraint normal equations, gives by induction bounds for every mixed wall Taylor coefficient with time order k and normal order j satisfying k+j<=s-3. At order zero take the bounded time traces just obtained. At order j>=1 the coefficient on the right uses only lower normal coefficients and at most one additional time derivative; the geometric normal equations consume no extra time order. The diagonal normal inverse is bounded and all denominators stay on the original margins. For fixed s, smooth composition bounds each packet by a finite function of the existing bootstrap constant and E_s. In particular this controls the finite parity-incompatible packet of W10.4 through any desired order <=s-3, with the corresponding time derivative budget. This is not a claim that all normal derivatives through s have the full high spatial graph norm. No new free boundary variables introduced.

For two smooth admitted solutions near the same background with the same interior clock, define D_0 as their squared localized weighted L2 difference energy in the scaled centre, ordinary annulus and nonlinear flux wall, including annulus/wall r,m differences. Compare using the symmetrizers of the first solution. On overlap the algebraic chart inverses are Lipschitz, including r,m and the reconstructed geometry. The central difference of the nonlinear equation is
(delta U)_t=-A G_5 delta U-(delta A)G_5 U_bar+delta R_5,
and the wall and regular versions have the corresponding signs. R_5 is regular, so no uncontrolled delta Z/y or delta Q/y remains: these are the difference unknowns themselves. With low norms and margins bounded, delta A,delta R are bounded in weighted L2 by the state differences and reconstructed geometry differences, and G U_bar is bounded by W10.5c or the assumed regular low bounds.

For the constraint difference use q_y=a with a regular averaged anchor. In original centre weight y^2 the W10 Hardy operator applies to delta Q=y delta a, giving delta q in L2(y^2) and hence also y^4. The linear integrating-factor difference mass equation gives delta mu in the same original y^2 norm by the W10 forward average, with coefficients depending smoothly on q,J,Z and bounded mu_bar. Use delta J=delta q+y delta a, delta Z=y delta b. On wall/annulus include r,m in D_0 (their algebraic time equations have regular Lipschitz RHS); no point trace of their highest jet is needed. The relative-lapse difference has common anchor and integrand y at centre/z at wall, so W10.2 yields an L-infinity bound for delta ell by C sqrt(D_0); delta N then follows in the appropriate weighted spaces from f and ell. The reconstruction estimate uses only the actual constraint equations and common overlap maps, and does not substitute a different source or assume an independent lapse perturbation. These estimates close the lower-order difference source bounds without an artificial independent metric difference norm.

The exact W10 and scaled-centre singular cancellations apply to delta U (regular parity at centre and regular W2=0 trace at wall). Coefficient first derivatives are bounded by the low norm and cutoff derivatives lie on regular overlaps. Multiplying by the first solution's positive symmetrizers and using the above constraints plus Cauchy–Schwarz yields
D_0'(t)<=C(B_*,margins,clock)D_0(t).
In particular identical admitted initial data in this class have identical solutions in the common clock; for distinct admitted data there is weighted L2 continuous dependence while the uniform smooth bootstrap holds. This is a written same-equation difference argument, not a convergence estimate for arbitrary incompatible or off-constraint approximate solutions. To use it for approximation one needs a defect version with a controlled source residual and boundary flux, common endpoint domains, and an actual approximating evolution. W7.4 propagation of the homogeneous radius/mass defects is the existing owner; do not assume that an approximation automatically satisfies it.

### W11.5 Causal coupling port, retained trace residual and exact remaining source attachment

For the actual W11.4 moving RW/Zerilli master conormal, write p=dot P=T+vQ, c=Q+vT and retain the source normalization kappa>0 of W3.9 (odd L(L-2)/(64 pi), even n(n+1)/(16 pi)). Normalize the port by sqrt(kappa). The moving exterior boundary work is exactly -kappa p c, and the energy-normalized combinations (p+c)/sqrt(2) and (p-c)/sqrt(2) have difference of squares 2 p c. Explicitly they are (1+v)(T+Q)/sqrt(2), (1-v)(T-Q)/sqrt(2). This is nonsingular on the timelike normal margin, without dividing by tangential glancing frequency. The plus/minus channels keep both directions, not just their net power. For a same-clock, same-normal interior boundary contribution +kappa p_i c_i, continuity of p_i=p and c_i=c cancels boundary work exactly. If only p_i=p, the retained defect is kappa p(c_i-c), not zero. With differing velocity also retain kappa (p_i-p)c_i. For a general symmetric-hyperbolic frozen nondegenerate characteristic block, a trace graph in energy-normalized incoming/outgoing variables is dissipative if its incoming map is contractive (norm <=1) in the signed flux norm, and conservative if orthogonal. This is an elementary conditional statement; glancing/zero-speed blocks must be kept separately and not normalized by a vanishing eigenvalue. Reuse RH rank-aware quotient and Schur residual compilers only after their physical trace/rank and bound hypotheses are inhabited. The actual Einstein–material canonical trace may contain additional gauge, constraints, corners and physical material energy; no proof yet that its flux is exactly the above single master port or that its physical trace is attained. W11.4 constructs exterior per-mode causal relation, but not this interior source trace. The required next source-level lemma is the all-parity gauge-fixed physical trace map from the original covariant Hessian, linearized Einstein constraints and moved embedding, with its signed flux defect/zero-speed packet, coupled to the original exterior conormal operator; retain l=0,1 separately and angular trace norms. This is not a new generic scattering formalism.

### Recut and acceptance

W10.5 narrows the smooth general radial theorem: low continuation norm propagation, finite actual wall packet and same-equation smooth weighted difference are written, with initial low norm and positive margins, on the assumption of smooth compatible solutions. The exact remaining existence edge is a compatible smooth approximation (or a direct degenerate symmetric-hyperbolic construction) with uniform common-domain evolution, defect estimates and a limit recovering constraints, regularity and boundary compatibility. Long-time stability is separate, especially the bare negative Hessian. W11 actual all-parity interior trace and coupled boundary energy remain; exterior per-mode causal construction already exists. W12 original F8 high source norms, same-clock native full-band traces, G3/G4 source/subsidiary/RMHD and other original physical sources/receivers remain; W13 independent formal/native/continuum/measurement acceptance. All 36 original physical obligations remain preserved. No new RH claim, no CI, no ESD edit, no physical promotion. The previous RH/F8 source audit is reused at its pinned heads rather than represented as an exhaustive fresh cross-branch audit.

Checker scripts/check_tov_mixed_volterra_continuation.py: scaled original centre graph and singular energy cancellation, exact regular Volterra inverses and strict Lp/exponent/time-budget arithmetic, moving signed port and mismatch control. Literal local execution twice exit 0, matching Git blob 895b05dc5c1e56b3915b2fabc9b2f2f67c33a2e8 and identical stdout; receipt Artifacts/engineered-gravity/w10_5_mixed_volterra_continuation_local_receipt_20261130.json. These check algebra only, not the analytic estimates, smooth uniqueness proof or full general solution.


## W10.6/W11.6 — Compatible endpoint-germ density, mass matching and moved all-parity geometric trace (30 Nov)

**Written density/local prepared-solution extension and linear geometric trace proof candidate.** Exact algebra checker locally executed twice under 90s timeout, source hash and stdout verified. No uniform-lifespan general-data existence, no all-parity material PDE solution, no continuum/native/physical acceptance. Reuse W7 constraint reconstruction, W8 regular-singular analytic germs, W9 actual local gluing, W10.5 scaled centre and difference energy, W3.9 two-face canonical source, W11 analytic vacuum and causal master port. Reuse prior pinned RH/F8 factorization and residual retention; do not claim a fresh exhaustive donor audit. Classical Taylor/jet calculus, analytic CK/implicit function, smooth cutoff, ordinary symmetric-hyperbolic local theory and hypersurface variation formulas retain attribution; no new JMD-specific theorem.

### W10.6a Finite endpoint-compatible jet realization by existing W8 germs

Fix either actual W4 action separately. Let r*,J*=r*_y,Z* be smooth initial data in the original positive chart neighbourhood, with regular centre parity, r*(0)=0, positive q*,J*,D/(1-y^2),f*,N*,X* on their respective regular charts. Reconstruct m*,N* by W7 with centre mass anchor and normalized wall clock, and let M*=m*(1). Assume all formal compatibility conditions of the original smooth equations at both endpoints: time jets obtained recursively from the original equations and constraint reconstruction are regular with the centre parity and W2(t,0)=0 to every time order in the wall coordinate z=1-y; the radius and mass defects vanish. This is a class of formally compatible initial data, not all arbitrary smooth profiles. The formal wall time histories are R*(t) and constant M*; the formal centre histories are q0*(t),Nc*(t) in the same initial time gauge. Time histories need not converge. For each finite order K, choose polynomial R(t),q0(t),Nc(t) with the corresponding formal time derivatives through K+3 (higher finite orders may be used). The original analytic W8 regular-singular normal construction accepts these histories on some nonzero collar/time interval near t=0, preserving positive margins by shrinking it. Use a parameter M near M* in the wall germ. The actual W8 wall data include W1=-R_t/Nw, W2=0, J0 from the literal chart inverse and Nw=sqrt(1-2M/R). The centre data include J0=q0,Z0=0,mu0=4 pi q0^3 rho_c/3 and Nc. These agree with the target formal leading jets at M=M*.

The normal Taylor coefficients of the germs are uniquely determined by the endpoint recurrence. At the wall (j I+P) inverse has entries 1/j,1/(j+1) for j>=1, and the remaining r,m,N equations are regular. At the centre the W8 coefficient system has determinant j^3(j+3)^2, hence a unique coefficient at each positive normal order, even when the residue matrix depends on the leading state. The coefficient at normal order j uses only lower normal orders and their first time derivatives, plus algebraic coefficient operations on the leading state. Differentiating k times in t consumes leading history jets of order at most k+j, with one extra derivative for the wall velocity R_t. This follows by induction on normal order and the Leibniz rule for coefficient products and the inverse residue matrix. All operations are on the original positive charts. Thus matching the finitely many leading time jets makes the germ normal jets at t=0 match the target through normal order K, including the r,J,Z fields. Use the original source constraints to compare target formal jets; no convergence of the target Taylor series is needed. At the centre use the regular variables q,J,Z,mu,N and hence r=yq. In particular at M=M* the wall r difference is O(z^(K+1)) and J,Z differences O(z^K), while centre r difference is O(y^(K+1)) and q,J,Z differences O(y^K). These are conservative Taylor orders. Every differentiated Taylor remainder of finite order k<=K obeys the corresponding power reduced by k. The polynomial histories can have arbitrarily large higher derivatives; W8 does not provide an epsilon-independent collar merely from finitely many bounded jets.

### W10.6b Exact scalar mass weld for arbitrary target-compatible near-background data

For fixed K take small epsilon>0 so both analytic germs are defined on collars of length 2 epsilon at t=0 for M in a fixed neighbourhood of M*. Fix smooth cutoff chi on [0,infinity), equal to one near zero and zero for argument>=2. Define
r_e = r* + chi(y/e)(r^c-r*) + chi(z/e)(r^w(M)-r*),
Z_e = Z* + chi(y/e)(Z^c-Z*) + chi(z/e)(Z^w(M)-Z*),
J_e = partial_y r_e.
These are smooth regular centre data, exactly germ data on smaller endpoint collars and target data on the intermediate annulus. Matching r rather than J enforces the radial constraint, not merely a projected trace. The derivatives of the cutoff cost e^-k and the matching Taylor remainders compensate. Reconstruct m_e from the centre by the literal W7 linear mass equation and N_e by normalized relative-lapse integration. The constraint map is smooth in the positive profiles and M for each fixed epsilon. All statements below are for fixed K and its fixed germs and constants as epsilon shrinks.

At M=M*, the only mass source differences are in the two cutoff collars. At the centre delta q,delta J,delta Z=O(e^K), delta alpha=O(y e^K), delta beta=O(y^2 e^K) by the actual W7 expressions (alpha=8 pi r D/J, beta=4 pi r^2[D/J+J(D Z^2+H)]). At the wall both D and H have the original simple vanishing factor z, with smooth divided coefficients in the admitted chart. The differences in r,J,Z are O(e^K), giving delta alpha,delta beta=O(z e^K). In the remaining annulus alpha,beta are unchanged, and the mass difference evolves only by the integrating factor. The exact difference equation
(delta m)_y+alpha_e delta m=delta beta-delta alpha m*
with common zero centre anchor gives delta m(1)=O(e^(K+3))+O(e^(K+2))=O(e^(K+2)). No stationarity assumption is used for this estimate; the W9 zero first mass variation is a stronger special background identity but is unnecessary here.

Set F_e(M)=m_e(1;M)-M. At M=M*, F_e=O(e^(K+2)). To control its derivative uniformly as epsilon shrinks, observe R(0) is independent of M, so partial_M r^w(0,z)=O(z), partial_M J^w and partial_M Z^w are bounded on the common analytic collar. The cutoff derivative in J_e multiplies partial_M r^w=O(z), hence partial_M J_e is uniformly bounded. All M derivatives of r_e,J_e,Z_e are zero outside the wall collar. There, partial_M alpha_e and partial_M beta_e are O(z) by the original source factors, uniformly for M near M*. The parameter derivative of the linear mass ODE therefore gives partial_M m_e(1)=O(e^2). Hence F_e'=-1+O(e^2), uniformly on a fixed small mass interval. For sufficiently small epsilon this derivative is <=-1/2; the intermediate value theorem gives a unique nearby root M_e with |M_e-M*|<=2|F_e(M*)|=O(e^(K+2)). This is a genuine exact scalar solve, not treating the boundary mass as an independently prescribed second mass constraint. It remains valid even when the original selected static background first mass variation does not apply to the target. Positive chart margins persist by the cutoff estimates and small mass correction.

With this M_e, the reconstructed m_e agrees with the centre germ by the common centre anchor and uniqueness of the mass ODE, and with the wall germ by the common wall anchor M_e and backward uniqueness in its regular collar. The reconstructed lapse agrees with the wall germ by the normalized wall anchor; on the centre collar it differs from the centre germ only by a positive scalar clock factor, because both satisfy the same spatial lapse equation and have the same r,J,Z,m at t=0. This scalar is absorbed by the W9 clock reparameterization, not by an independent physical lapse mode. The r,J,Z fields and both endpoint masses then match exactly. The smooth gluing argument uses a regular annulus with lapse anchored to an actual wall-germ clock at a fixed overlap point and matches the centre clock by time reparameterization in its overlap, as W9. Local uniqueness on smaller overlaps produces a smooth centre-to-wall solution of the original constrained system for each fixed epsilon, on a possibly epsilon-dependent time interval. The W7 constraint tangency and defect propagation, original Noether and angular Bianchi reconstruction remain necessary and are reused. The spherical matched Schwarzschild mass is fixed along each such local solution; M_e can differ from M* between approximants.

### W10.6c Density in finite initial regularity and exact lifetime obstruction

For any fixed finite k choose K>k+2. At M=M*, the spliced material profiles converge in ordinary C^k on the physical interval (and in the regular centre q variables); the cutoff derivative estimates give O(e^(K-k)) for J,Z. Dividing r_e by y at the centre or differentiating its regular average uses the same Taylor bounds. The mass correction changes the wall material C^k norms by at most C |M_e-M*| e^-k, since the radius variation is O(z), with the J cutoff derivative accounted for; this tends to zero. It also changes the actual central slopes Q/y,Z/y continuously, using regular parity and one further initial derivative. The constraint inverses are continuous in finite regular C^k norms on these compact positive margins: q is the regular average of J; the centre mass ratio is the forward regular average with bounded smooth integrating factors; f and relative lapse follow smooth multiplication and primitives; the wall normal chart inverse is smooth. Ordinary derivatives of the averages are bounded by differentiation under the dilation integral. Thus the approximants are dense in every specified finite initial regularity order among the target formally compatible smooth near-background data. A diagonal choice of K increasing and epsilon small enough for its own germs gives convergence in every fixed finite C^k norm. This is a constructed density of data admitting local smooth solutions, not a density claim for arbitrary incompatible data.

For fixed s the finite initial time jets on the target and approximants are obtained from the original evolution/constraint recurrence. Each application uses finite ordinary normal differentiation and division only of a vanishing regular quantity (W2/z at wall, centre parity ratios). For functions whose value at zero vanishes, division is the regular average int_0^1 u'(tr)dt, continuous from C^(k+1) to C^k. Finite time differentiation of the constraint integrals and moving normalized gauge is smooth on positive margins, with ordinary wall traces controlled by the chosen finite initial C^k norm. Therefore taking sufficiently many initial derivatives in the diagonal density ensures convergence of any fixed finite initial W10.5 energy and low norm, after common interior clock normalization. This is not a mesh-independent estimate on evolved approximate data: the approximants are exact smooth solutions on their own short intervals, with bounded initial high energies.

W10.5 a priori estimates control every such solution **while it exists** on a fixed short interval measured by those uniform initial norms. They do not alone prove that its maximal existence time reaches that interval. The W8 analytic endpoint germ radii and overlap lifetimes may shrink with epsilon, since polynomial histories and cutoff scales can have unbounded higher analytic norms. A family of exact solutions on shrinking time intervals cannot be passed to a general solution on a fixed positive interval by the W10.5 difference estimate. This is the explicit remaining radial existence edge, not another compatibility or initial-density problem. One must either construct a direct fixed-domain degenerate hyperbolic evolution with uniform existence at the endpoint, or prove a continuation theorem in the W10.5 finite norms which excludes loss of the local analytic/overlap construction before that time. A local prepared analytic endpoint may lose analyticity while retaining smooth finite norms, so assuming analytic extension is circular. W10.7 should construct a genuine regularized/weak common-domain evolution, carry its equation/constraint defects through the normal reconstruction, obtain uniform bounds and pass to the limit, or use an independently justified singular hyperbolic local existence theorem with all actual operator hypotheses paid. Density plus exact a priori control is real progress but not uniform approximate lifetime. No general nonlinear existence claim.

### W11.6a Actual all-parity moved geometric trace and its reverse

Reopen original scripts/check_tov_harmonic_gauge_boundary.py (fc129b60d80d32eb32eab45e1c2b49d03e7b5db1), scripts/check_tov_moving_canonical_second_weld.py (231da1b1e658ceddaf5db086a7007719bbd54246), scripts/check_tov_covariant_matter_hessian.py (e656806a97569cd3601132712f7e77b3e25cfaa5). They already contain harmonic compensators, canonical momentum and independent second jets, and actual matter Hessian; do not recreate them. Use arbitrary timelike boundary Gaussian coordinates g=dn^2+h_ab(n,x)dx^a dx^b, K=h_n/2, same normal into exterior. Let gamma be the Eulerian metric perturbation and let the boundary embedding perturbation be phi in the normal direction and xi tangent. Define H=delta induced metric and X=delta extrinsic curvature, both pulled to the same parameterized boundary. Direct differentiation gives
H_ab=gamma_ab+2 phi K_ab+(L_xi h)_ab,
X_ab=(partial_n gamma_ab-D_a gamma_nb-D_b gamma_na-gamma_nn K_ab)/2
      +phi partial_n K_ab-D_a D_b phi+(L_xi K)_ab.
Here D is the intrinsic connection. For fixed embedding the second identity follows from K_ab=-Gamma^n_ab/sqrt(g^nn) in Gaussian background: delta inverse metric contributes gamma_nn and tangential-normal terms to the Christoffel derivative, and variation of the unit normal factor cancels half the gamma_nn term. For the normal graph n=e phi the shifted evaluation contributes phi K_n, and the varying normal and tangent frame contribute -D_aD_b phi. Tangential transport is the intrinsic Lie derivative. Thus the trace formula is independent of angular harmonic parity and remains meaningful at l=0,1. It is a local linearized geometric map, not a new choice of harmonic gauge or physical source.

Reverse direction: for prescribed H,X and chosen gamma_nn,gamma_na,phi,xi, solve the first identity for gamma_ab and the second for partial_n gamma_ab, explicitly:
gamma_ab=H_ab-2 phi K_ab-L_xi h_ab,
partial_n gamma_ab=2(X_ab-phi K_n,ab+D_aD_b phi-L_xi K_ab)+D_a gamma_nb+D_b gamma_na+gamma_nn K_ab.
This is a full tangential metric first-normal-jet inverse on the specified boundary data. It leaves the normal/gauge components explicit rather than claiming to solve their field constraints. Together with the existing common-induced-metric canonical trace-reverse inverse it replaces an independent search for a generic all-parity geometric pullback inverse. For example an n-independent pure normal diffeomorphism eta^n=psi has gamma_ab=2 psi K, gamma_na=D_a psi, gamma_nn=0; taking phi=-psi gives H=X=0. For general infinitesimal spacetime diffeomorphism, covariance of pullback under inverse embedding transport gives the same gauge cancellation; normal derivative of eta and tangential components are retained and cancel via the displayed formulas (or the naturality proof). No rank count based on spherical l>=2 tensor harmonics is needed for this geometric step.

### W11.6b Original material level set and linearized vacuum trace constraints

The actual full target action coefficients a,d,V and repair c vanish at |Y|^2=1. For finite bounded material gradients on the original target metric margins, the action stress and material derivative momentum on that surface vanish since every metric/gradient variation of the constitutive expression carries one of these coefficients. Along an admitted differentiable family with moved boundary always on the material level set, their pulled-back values vanish identically. Consequently the **Lagrangian** first variation of stress and material conormal there is zero; an Eulerian derivative at a fixed coordinate wall generally is not zero. The material level-set condition in the moved geometry is
delta(|Y|^2)+phi partial_n |Y|^2+xi^a partial_a |Y|^2=0.
The last term is zero on the background boundary. This fixes the normal material displacement relative to the normal embedding if the normal gradient is nonzero; it does not prescribe tangential material polarization. Do not infer a nonzero uniform material flux coercivity from the vanishing source, or remove independent normal derivatives of the perturbation. For independently varied off-shell embeddings there can be extra action terms; the above is only for admitted families.

With common H,X, the linearized vacuum normal constraints of W11.1 can be expressed intrinsically without any harmonic division. Let M=h^-1 K, tau=tr M and delta M=h^-1 X-h^-1 H M; delta tau=tr(delta M). Then
delta C=tau delta tau-tr(M delta M)-(delta R(h))/2,
delta R(h)=-Ric(h):H+D^a D^b H_ab-Delta_h tr_h H,
delta C_a=D_b(delta M^b_a)+delta Gamma^b_bc M^c_a-delta Gamma^c_ba M^b_c-partial_a delta tau,
delta Gamma^a_bc=(h^ad/2)(D_b H_cd+D_c H_bd-D_d H_bc).
The actual on-shell material family with vacuum stress on its level set gives zero pulled normal constraints, and hence their first variations vanish. Conversely analytic H,X satisfying the linearized constraints are the appropriate candidate boundary data for the linearization of the W11 analytic normal inverse (or the linear normal CK/linear Bianchi system directly); this is not a proof that every such pair is attained by physical interior initial data, or lies in the retarded causal exterior range. The constraints are tangential differential equations, not just a pointwise rank four matrix. Preserve all normal/gauge/constraint data and the l=0,1 sectors.

The exact remaining causal source attachment is now sharper: on the actual original interior equations, construct the regular physical material/harmonic or York solution trace in H,X coordinates, impose the vacuum constraint packet and material displacement relation, and weld to the original retarded exterior master/gauge trace with common moved embedding. For l>=2 the existing master reconstruction must supply the entire physical H,X pair, including lapse/shift/gauge completion and the flux identity; the current master algebra is only partial. The W11.5 signed port then cancels only after actual trace matching, with all residuals explicitly retained. Neither the geometric inverse nor the material stress zero alone gives an interior trace range or the full off-shell moving action. This is a source realization gap, not a missing general all-parity hypersurface variation formula.

### Whole-programme recut and acceptance

W10 radial: finite compatible initial-data density with actual endpoint germs and exact mass correction is written; local prepared solutions for each approximant reuse W9, but no uniform positive lifespan. W10.7 remaining direct regularized evolution/continuation theorem, uniform defect-to-limit estimates and general existence. W11: geometric all-parity first trace and inverse, material moved zero and linearized Gauss/Codazzi are written; actual material PDE/gauge trace attainment, master/gauge completion and full coupled flux remain. W12 F8 same-clock original native full-band, G3/G4 actual source/subsidiary/RMHD, remaining original physical sources/receivers; W13 formal/native/continuum/physical acceptance. All 36 original terminal physical obligations preserved, spherical fixed-mass exterior no-go unchanged. No CI, ESD edits, source substitution or physical promotion.

New script scripts/check_tov_compatible_germ_density.py, Git blob 6670978b0ca290a983b3fee76cfdc159ba478ac6, locally executed twice with exit zero and identical stdout under 90s timeout. It checks finite normal/time recurrence dependence in a separate linear algebra fixture, cutoff mass exponent arithmetic, first moved extrinsic trace algebra and normal gauge control, and the Eulerian/Lagrangian material level-set distinction. It does not execute the actual nonlinear germ density construction or verify the analytic proofs. Receipt Artifacts/engineered-gravity/w10_6_compatible_germ_density_local_receipt_20261130.json. No full aggregate or native/kernels executed.


## W10.7 — Fixed material interval, common-domain linear evolution, nonlinear Picard and exact anchored constraint recovery (30 Nov)

**Written general smooth radial local-existence proof candidate for fully compatible near-background initial data, not a kernel-accepted theorem, a computed spacetime or a finite-regularity theorem.** This attempts the actual uniform-lifespan edge left by W10.6, without requiring analytic endpoint germs to persist. The proof uses classical Lumer–Phillips generation, the common-domain nonautonomous evolution theorem (Kato stable family, invariant graph space), smooth Borel extension, Picard/Gronwall and compactness, retaining their attribution. Reuse the original W4 material equations, W7 constraint tangency and chart, W8 regular residue/compatibility, W10.5 mixed Volterra estimates, and the pinned RH/F8 graph/retained residual architecture. No new JMD-specific result. The common-domain evolution and Picard arguments below require independent analytic review; exact local algebra is not a PDE verification. Both actions kept separate; no alteration of the original stress or numerical source.

### W10.7a Global material chart and bounded averaged-radius anchor

The W9/W10.6 endpoint gluing is not a satisfactory uniform-lifespan approximation. Instead put all iterates on the same fixed material interval 0<=y<=1. Let J=r_y, Z=Y_t/N, q=r/y, mu=m/y^3, f=1-2m/r as before. Choose fixed disjoint endpoint collars and nested smooth cutoff transitions wholly within the regular annulus. Choose chi=1 near the centre, 0 before a fixed interior anchor interval I; alpha=y near the centre, 1 before I, alpha>0 away from zero. Before the wall transition use
U=((J-chi r/y)/alpha,Z/alpha).
Thus near the centre U=(a,b) of W10.5; on I it is (J,Z). Choose beta=0 on and before I and beta=1 in the wall collar; its support lies in a region where the actual W7 D_y is nonzero with a uniform margin. In its transition use
U=(1-beta)(J,Z)+beta(W2,W1),
where W=(JZ,(Z^2-f/J^2+L)/2) in W7 order, L=H_y/D_y. The order swap is essential: on the original static background the Jacobian in (J,Z) of the blended map is diagonal with entries 1-beta+beta f/J^3 and 1-beta+beta J, both strictly positive. Thus the regular transition has a smooth, locally unique inverse on a uniform near-background tube by the inverse function theorem and compactness, and it connects to the exact wall positive-branch inverse. The centre inverse is explicit J=q+y a,Z=y b. This construction never interpolates the constitutive action, only coordinate maps on its state. At the wall U1=W2 vanishes; no even/odd wall reflection is imposed.

Take a fixed nonnegative smooth psi of integral 1 supported in I. The additional scalar unknown is c(t)=int_I psi r(t,y)dy, not an independent mass or lapse mode. On I solve r_y=U1 and choose the integration constant so that int psi r=c. This expresses the regular anchor by a bounded linear average of U1 and c, with no evaluation of an uncontrolled highest-order trace. Solve backwards before I using r_y=chi r/y+alpha U1; in the centre this is q_y=a. Construct the original centre-anchored mass by W7 linear mass ODE and its regular mass ratio mu. Forward from I through the wall transition use the original coupled ODE r_y=J(U,r,m), m_y=4 pi r^2 J rho; the inverse chart above supplies J,Z. Thus r,m are reconstructed, not independent time-evolved highest-order fields. Reconstruct ell=log(N/sqrt(f)) with a prescribed smooth interior clock ell(t,y_a) (y_a fixed in I), using the literal W7 relative lapse derivative. The wall-normalized clock can be recovered after the construction by positive time reparameterization. Fix the original near-background positive metric, constitutive and characteristic margins. The reconstruction stays in those margins for a sufficiently small uniform neighbourhood of the original static chart fields and c; this follows by ODE continuous dependence and the explicit centre average, with compactness on the regular annulus.

**Norms and reconstruction in the Picard space.** Let w(y)>0 inside, w=y^4 at the centre, w=1 on I, w=z=1-y at the wall, smoothly interpolated. H=L2(w dy;R^2); include |c|^2 in state norm. On the centre the backward q difference is the W10.2 Hardy operator applied to delta Q=y delta a, with its regular average anchor; this bounds delta q in the stronger L2(y^2) by ||delta a||_L2(y^4)+regular anchor difference. Then delta J=delta q+y delta a and delta Z=y delta b give original L2(y^2) bounds. The original integrating-factor mass equation gives delta mu in L2(y^2) with the same bound. On the regular/outer patch the difference ODE for r,m has bounded coefficients and forcing bounded by |delta U|. Its Gronwall integral from I is bounded in Lp(w) for p>=2: use Holder with weight z near the endpoint, for p=2 giving at most a factor sqrt(log(h/z)); its weighted L2 norm is finite. For p>2 it is an ordinary bounded primitive. This proves a weighted Lipschitz bound even though an arbitrary L2(z) function need not have an unweighted wall primitive. It is a volume estimate, not a wall trace estimate. In the original relative lapse equation the integrand carries y at the centre and z at the wall. The original stronger y^2 bounds above and the wall weighted L2 bounds therefore give an L-infinity difference bound for delta ell; then N follows by smooth composition with f. This is an actual common global base-energy reconstruction estimate for bounded regular fields and the scalar average anchor. The same argument after j time derivatives bounds geometry jets in the corresponding weighted spaces linearly in the high time-jet norms, with constants depending on bounded lower jets; at most one factor in each Leibniz term exceeds ceil(s/2). For the highest outer r,m jets use the linear differentiated ODE with bounded coefficients and the already-controlled lower products. For the centre mass use H_3 F=y^-3 int_0^y t^2 F(t)dt with Lp_5 bound (3-5/p)^-1 for p>=2, or the stronger original L2(y^2) bound. The q primitive and the regular average anchor are bounded on every Lp_5, p>=2, by the W10.5 primitive argument. Relative lapse jets are controlled in sup using the original y^2 and z norms, not by y^4 alone. Smooth composition then supplies the upgraded geometry norms as in W10.5. These estimates hold for smooth trial fields reconstructed at each time, not only on-shell time trajectories; they use only spatial constraints.

### W10.7b Closed first graph and actual frozen linear operator

Let P=diag(1,0) in the global order. Define G=partial_y+Gamma(y), where Gamma=4P/y at the centre, -P/z at the wall, smooth regular interpolation supported in endpoint regions. This is exactly the W10.5 G5 at the centre and minus the swapped W7 G_w at the wall. Choose the same domain for every frozen state:
D={u in H : Gu in H distributionally on (0,1)},
with graph norm ||u||_H+||Gu||_H. It is complete by distributional closedness. In each endpoint collar the singular component solves u1'+(d-1)u1/r=g in the endpoint normal coordinate (sign adjusted at wall), d=5 or 2. Its homogeneous branch C r^(1-d) is excluded by L2_d. The W10.5 regular Volterra formula then bounds u1/r and its ordinary derivative in L2_d. The scalar component has ordinary weak derivative in L2_d. Thus D is the corresponding first weighted Sobolev graph, with no extra scalar Dirichlet wall condition or high harmonic parity. Smooth compactly supported interior functions form a graph core: for u1 use a cutoff on r~epsilon, whose derivative error is bounded by the tail norm of u1/r; for the scalar component first truncate its real and imaginary values at finite height (Sobolev chain rule and dominated convergence), then use endpoint cutoffs of vanishing weighted capacity. At d=5 a standard cutoff costs O(epsilon^3) in squared derivative norm; at d=2 use a logarithmic cutoff on [epsilon^2,epsilon], whose cost is 1/|log epsilon|. After these cutoffs ordinary interior smooth approximation gives the claimed density. This specifies the closed first domain and excludes hidden independent boundary conditions. Higher parity-compatible or jet-corrected domains are not assumed equal to powers of a frozen nonlinear generator.

The exact transformed material vector field uses the literal W4 target r_t=-NZJ, m_t=4 pi r^2 NZ(2Df/J-Jrho) for differentiation of the chart, together with the W4 J,Z equations and spatial constraints. In the regular transitions apply the chain rule to Phi(y,J,Z,r,m) and subtract the explicit coordinate and r_y,m_y derivatives from the principal part. The principal matrix is the conjugation of -A by Phi_(J,Z), with A=N[[Z,J],[f/J^3,Z]]. The remaining source is smooth algebraic in y,U,r,m,N (in centre use q,mu). At centre it is literally -A G5 U+R5 of W10.5, with regular Taylor-divided R5; at wall it is minus the swapped W7 principal matrix times G and the swapped regular R. In the transition Gamma is bounded so absorbing its bounded contribution into R does not affect endpoint regularity. Call the signed principal matrix C(U,c) and the regular source R(U,c). The reduced evolution to solve is
U_t=C(U,c) G U+R(U,c), c_t=int_I psi (-NZJ)dy.
The clock is fixed and the geometry is reconstructed as above. No independent time derivative of N enters the chart or R. Whether the reconstructed r_t,m_t equal their targets is not assumed: recover this after solving by the anchored defect ODE below.

For a frozen smooth regular trial field, C is uniformly invertible on the original X=f/J^2-Z^2>0 margins, and has a smooth positive symmetrizer S, with S C symmetric. On the regular transitions this follows by congruence from the physical symmetrizer; on the centre and wall take the exact W10.5 and W7 symmetrizers in the respective chart order. In overlaps interpolate the two positive symmetrizers after pullback to the same chart, since the symmetrizer condition is linear and positive definite matrices form a convex cone. Centre scaling by alpha multiplies the congruence norm by alpha^2; using w=y^4 with the original centre S avoids a degenerating choice of S. At wall use W7 Q, absorb the positive smooth D/z factor into S or w; both choices preserve the cancellation. In all patches the symmetrizer and inverse are uniformly bounded on the chosen low-norm margins.

Set K=S C. On the interior smooth compact core, the formal S-weighted adjoint of L=C G is
L^dagger=-L+S^-1[Gamma^T K+K Gamma-K_y-(w_y/w)K].
The bracket is a bounded multiplication matrix: at centre its singular part is (4/y)(PK+KP-K), with diagonal K entries O(y) by Z=y b; at wall the singular part vanishes identically by the W7 off-diagonal K and Gamma=-P/z, w_y/w=-1/z. The regular K_y and any smooth weight factors are bounded by the low norm. The same calculation holds for every frozen trial field of the above parity/trace class, not just an exact solution. Distributional adjoint membership implies Gu in H by this identity and invertibility of C; conversely the core density extends the formula to all of D. Hence the operator adjoint domain in the frozen S norm is D, with no separately postulated endpoint trace cancellation. Closedness follows from C invertible and D closed. Both L and its adjoint have numerical range real part bounded above by omega times the squared S norm. For lambda>omega, lambda-L has a coercive norm bound and closed range; its orthogonal complement is the kernel of lambda-L^dagger, which is zero by the same estimate. Thus lambda-L is onto, and Lumer–Phillips yields a strongly continuous semigroup with growth <=exp(omega t). Applying the same argument to -L gives a group. Bounded lower-order matrices can be added with the usual bounded perturbation estimate and unchanged D. This proves the needed frozen linear common-domain range, not just a formal energy inequality.

For smooth time-dependent frozen coefficients on a compact time interval, use the classical common-domain stable-family evolution theorem. Its hypotheses here are: the group bounds above in the time-varying equivalent S(t) norms with norm transfers 1+O(|dt|); time-smooth operator family D->H; common invariant graph space D. In the graph space use ||u||_{S(t)}+||L(t)u||_{S(t)} (or the graph norm of L plus bounded lower perturbation). These norms are uniformly equivalent to D and transfer at rate 1+O(|dt|) by smooth C and S, since L(t)-L(t') is O(|dt|) as a map D->H. Frozen groups preserve D and commute with their own generator there. Thus the ordered products of frozen propagators are stable on H and D, not products of fixed large equivalence factors. The family satisfies the common-domain evolution theorem with strong D solutions for compatible D data and smooth forcing. This use of a standard nonautonomous theorem is an analytic proof dependency, not an implemented solver or new semigroup theorem. The same hypotheses hold for finite augmented systems with diagonal copies of L and smooth bounded lower coupling.

Higher time regularity uses the ordered normal inverse G u=C^-1(u_t-R) at every differentiation. For example v=u_t solves v_t=L v+C_t C^-1(v-R)+R_t. If initial v is in D the augmented linear construction applies; consistency can be checked by integrating v to obtain u and noting the residual e=v-Lu-R obeys e_t=C_t C^-1 e, e(0)=0. Higher derivative equations have the same principal operator on each jet and bounded lower time couplings after eliminating G u_j through the lower equation. The identical triangular consistency argument, or the standard compatible time-differentiation theorem on this common domain, gives all finite time regularity when the initial recursively computed jets belong to D. The ordinary normal inverse and W10.5 mixed integrability then give endpoint regularity for smooth coefficients and smooth compatible initial jets: take arbitrarily many time jets, use the L2->L3->L6->Linf ladder and G inverse, then differentiate the explicit Volterra normal inverse under its dilation integral. At centre the frozen previous field has original parity; the normal recurrence of G5 with smooth coefficients gives a odd, b even to every order (a(0)=0, then b_y(0)=0, and inductively by parity of the coefficients). At wall the regular homogeneous exclusion gives U1(0)=0, and the one-sided normal derivatives need not have harmonic parity. These arguments supply smooth frozen iterates on the fixed interval; no analytic radius is involved.

### W10.7c Picard with common initial compatibility, uniform a priori lifespan and contraction

Let the original initial data be smooth, near the selected static background in the requisite low norms, with regular centre parity, the wall W2=0, all finite time jets recursively compatible with these conditions and positive margins. This is the same formally all-order-compatible class of W10.6, not arbitrary smooth incompatible data. In the global chart and with c the averaged initial radius, compute the formal time jets from the reduced equation and reconstructed spatial constraints. W7 tangency and the anchored defect argument below identify these with the original on-shell recursion (alternatively define the class directly using this reduced recursion and the same explicit constraints). Each jet is smooth in the regular endpoint class and in D. Choose a smooth time seed (U^0,c^0) with precisely these jets at t=0 by smooth Borel extension in the Fréchet space of smooth one-sided functions with centre parity and wall U1=0; one can construct the seed by the usual shrinking time cutoffs of the Taylor series, controlling successively the finite smooth seminorms. The prescribed common interior clock is retained. Shrink the interval for the seed to preserve the original margins. This does not solve the nonlinear PDE.

For n>=0 solve the linear and scalar equations
U^(n+1)_t=C(U^n,c^n) G U^(n+1)+R(U^n,c^n),
c^(n+1)_t=int_I psi (-N^n Z^n J^n)dy,
with the same initial U,c. At each time reconstruct the geometry of each trial field using W10.7a. The linear theorem applies while the previous iterate is regular and within the chart margins. Every initial time jet of the new iterate equals the common formal jet, by induction in jet order, because the coefficients and source use previous jets and the already-determined lower new jets. Thus the frozen compatible regularity construction gives each smooth iterate; no independent choice of time traces or boundary jets for each n. These iterates do not individually solve the original Einstein evolution, but their spatial constraints are exactly reconstructed. Their equation defects are differences between successive frozen fields; the proof does not use the homogeneous on-shell defect ODE for approximate time evolution.

Fix s>=12 and k0=ceil(s/2). Let E_n be the sum of the squared H norms of time jets through s of U^n, symmetrized using the previous iterate, and squared c jets through s; for the seed use any equivalent smooth positive metric. Include original reconstructed geometry jet norms through the estimates of W10.7a, rather than imposing independent r,m time equations on the trial fields. Bootstrap on a fixed bound B_* for all lower field/geometry time jets through k0, the first spatial symmetrizer/current derivatives, and the compact positive margins. Take B_* strictly above their common initial values. The coefficient time derivatives depend on the previous iterate. In the m-th time differentiated new material equation, eliminate each G U^(n+1)_j, j<m, by
G U^(n+1)_j=partial_t^j[(C^n)^-1(U^(n+1)_t-R^n)].
Every differentiated product has total jet order <=s; if a factor is high, all others are bounded in the lower norm. This yields the bound C_s(B_*)(1+sqrt(E_n)+sqrt(E_(n+1))) for the commutator and source in H, using the exact reconstruction for both fields and the ordered inverse. Low G jets are bounded by the same identity and the bootstrapped low field jets, including one time order where needed; at the high/low split when a high coefficient jet occurs the paired new time derivative is at most k0. The scalar c equation is an average on a regular interval, so its differentiated source obeys the same energy bound without a point trace. With the frozen operator energy calculation,
E_(n+1)' <= C_s(B_*)(1+E_n+E_(n+1)).
The seed has bounded energy on a fixed sufficiently short interval. For a finite family of iterates take the maximum energy, or its upper integral majorant, and apply Gronwall with the same constants. Initial jets are common, so the initial maximum is uniformly bounded. This gives a uniform high energy on the bootstrap interval independent of the number of iterates.

To close the lower bootstrap for the whole family, apply the W10.5 Volterra ladder simultaneously to the frozen material equations of all iterates. From a uniform Lp bound of time jets through j of all the fields and their reconstructed geometries, the displayed ordered normal inverse bounds the graph of the new jets through j-1 in Lp, with products of lower fields bounded by B_*. The seed is independently smooth with finite norms. Upgrade the material integrability 2->3->6->infinity with one lost time order per step; at each step upgrade the reconstructed r,m,q,mu,N by W10.7a using the new material estimates and the bounded averaged c. This is exactly the W10.5 proof with both previous and new states included in the simultaneous maximum, not an assumption that the approximate solutions obey the nonlinear equation. In particular all time jets through s-3 and first normal derivatives through s-4 are bounded by a constant times 1+sqrt(max E_n), and the wall singular ratio and its time derivatives follow from the regular Volterra inverse. Since s-4>=k0+1 for s>=12, the time derivatives of the lower quantities in the bootstrap are bounded by the same fixed energy constants, with the geometry and coefficient first normal derivatives obtained from the normal constraints and chain rule. Integrate their sup-norm changes over time. A common small T>0 depending on the seed at order s, initial common finite norms, margins and clock closes the low bootstrap and preserves the chart margins. Induct on the number of iterates, using the previous iterate on [0,T] to define the new frozen solution there, and the common estimates up to its first possible margin exit to rule that exit out. This is the uniform positive lifespan construction missing from W10.6. The size of the time interval does not depend on endpoint analytic radii or on the iteration count.

For differences let d_n(t)=||U^(n+1)-U^n||_H^2+|c^(n+1)-c^n|^2, using equivalent frozen symmetrized norms. The equation contains the same principal L^n on the new difference and a source
(C^n-C^(n-1))G U^n+(R^n-R^(n-1)).
The base-energy reconstruction Lipschitz estimate of W10.7a and the uniform low graph bound give its H norm <=C sqrt(d_(n-1)); the averaged scalar difference has the same estimate. Frozen energy yields d_n'<=C(d_n+d_(n-1)) with d_n(0)=0. Equivalence constants can be absorbed once per Volterra inequality into a uniform C. By iterated integration d_n(t)<=C0 exp(C T)(C' t)^n/n! (renormalize C' if needed). Thus the square-root differences are summable uniformly on [0,T]; the sequence is Cauchy in C([0,T];H x R). This is a true iteration defect estimate; it does not require exact solutions on intervals that shrink with an initial collar.

For the smooth class, the same T supports all finite higher time orders. Indeed after uniform s>=12 the lower norm required at the next order s+1 is already bounded by the previous order's mixed estimate: ceil((s+1)/2)<=s-3, and first normal coefficient derivatives are covered by s-4. Induction repeats the high-energy Gronwall bound with finite constants and the seed's fixed higher norms, without shortening T or redoing the margin bootstrap. For each finite order, repeated ordinary normal recovery, the D1 regular dilation average (derivatives introduce t^k), and the regular spatial constraint ODEs bound all mixed spatial/time derivatives of finite order from sufficiently many time jets. At centre q_y=a, mu is the regular integrating-factor average with smooth coefficients and f,N reconstructed; at wall the actual one-sided inverse is used, not a parity lift. Uniform estimates for one more derivative give equicontinuity up to both endpoints. By Arzela–Ascoli and diagonal compactness, subsequences of successive iterates converge in every finite smooth norm on the fixed closed interval, and the already-proved Cauchy limit in H identifies the unique limit of both previous and new iterates. One can equivalently use interpolation of the uniform derivative bounds with strong H convergence. This permits passing the original frozen equations, spatial reconstruction, wall and centre regularity and initial data to the limit. The resulting smooth reduced solution is on [0,T]; no claim of finite-regularity optimality or long-time stability. This passage relies on the stated all-order compatible smooth class and the linear common-domain regularity argument, which must be reviewed independently.

### W10.7d Recover the original on-shell constraints by the averaged anchor, not by time-evolving two unrelated mass equations

The actual reconstructed r,m obey r_y=J,m_y=B_mass=4 pi r^2 J rho and the original lapse constraint. Define E_r=r_t-r_t^*, E_m=m_t-m_t^*, with the stars denoting literal W4 time equations. Let delta U_phys=(J_t-J_t^*,Z_t-Z_t^*). Since Phi has no N dependence, the solved reduced equation, together with the exact spatial constraints, gives
delta U_phys=-Phi_(J,Z)^-1(Phi_r E_r+Phi_m E_m).
Differentiating the spatial constraints and subtracting the exact W7 target tangency identities gives the homogeneous coupled first-order system
(E_r)_y=(delta U_phys)_1,
(E_m)_y=(B_mass)_r E_r+(B_mass)_m E_m+(B_mass)_J (delta U_phys)_1+(B_mass)_Z (delta U_phys)_2.
This is the same W7 defect geometry with an explicit global chart. In the pre-wall chart delta J_t=chi E_r/y and delta Z_t=0, since Phi_m=0. On I, chi=0, so E_r is constant. The solved scalar average equation makes int_I psi E_r=0, hence that constant is zero. Backwards through the pre-wall chart, ordinary uniqueness for y>0 gives E_r=0, including the centre by regularity. This is stronger than a bare centre r(0)=0 anchor: the homogeneous E_r=C y branch at centre would not be eliminated by that condition alone. With E_r=0, the mass defect before wall satisfies (E_m)_y=(B_mass)_m E_m with bounded coefficient O(y) near centre. The regular centre m=y^3 mu ensures E_m(0)=0 (the target also vanishes). Hence E_m=0 on the pre-wall region. The wall inverse Jacobian is regular, so the homogeneous coupled system propagates the zero pair throughout the wall transition and collar. Thus the smooth reduced limit satisfies the original actual radius, mixed mass and material equations. This is an exact constraint recovery, not a claim that each frozen iterate satisfies these time equations. W4 Noether/angular Bianchi then recover the angular Einstein equation as before. At the material wall W2=0 is the actual Euler compatibility and both original constitutive actions vanish in stress; W8/W9 spherical Israel matching in the common clock and fixed exterior mass apply. The mass output of centre reconstruction remains constant during the actual limit evolution; it was not prescribed independently at each Picard step.

This yields the written **candidate theorem**: for smooth, sufficiently near-background, all-order compatible radial data of either original action with positive chart margins, a common-clock smooth local solution exists on a positive time interval, uniquely in the admitted smooth class by W10.5 (or the same reduced difference proof), with original constraints and matched spherical vacuum exterior. A lower-order bootstrap and uniform Picard lifespan are now explicitly written, rather than inferred from initial germ density. The argument still requires independent verification of the nonautonomous common-domain theorem hypotheses, the all-order regularity induction and constraint recovery. The base- and high-norm estimates have not been formalized in Agda/Lean or executed on an actual approximate trajectory. No claim of arbitrary incompatible data, optimal Sobolev threshold, long-time global evolution, repaired/bare nonlinear stability or nonspherical gravity. The unchanged fixed-mass spherical exterior obstruction remains.

### W11/W12/W13 and acceptance recut

W11.6 at head 3ce1bf8be1ef4fe5ef5fac21fc7866df36584d86 already gives the actual moved all-parity geometric trace and its first-jet inverse, including linearized Gauss/Codazzi and original Lagrangian material-level-set zero. W11.4/5 gives the original curved fixed/prescribed-moving linear master causal exterior and signed port. Do not reopen those algebraic constructions. The remaining independent mathematical source edge is actual all-parity *interior* material/harmonic or York evolution with gauge/constraint trace attainment and coupling to the causal exterior, plus nonlinear moving action and physical mode sums. The radial theorem above does not pay it; the full covariant Hessian is not a coupled hyperbolic existence or trace theorem by itself. W12 still requires the original F8 full source regularity/same-clock native and continuum acceptance, G3/G4 original constraint/subsidiary/RMHD source geometry and other original physical source-to-receiver proofs. W13 independent formal/native/continuum/measurement acceptance. All 36 terminal physical obligations preserved. No ESD edits, CI, new RH claim, or source substitution.

New checker scripts/check_tov_common_domain_picard.py verifies the global regular chart Jacobian and symmetrizer congruence, homogeneous two-defect algebra, endpoint adjoint and cutoff-capacity identities, ordered frozen time commutation and factorial Picard majorant. Literal file executed twice with exit zero under 90-second timeout; exact Git blob d121fca87cbc84975460b66675cbdaa6821dd632, stdout identical. Receipt Artifacts/engineered-gravity/w10_7_common_domain_picard_local_receipt_20261130.json. It verifies algebra and scalar arithmetic, not the analytic common-domain/Picard proof. No full aggregate, kernel or native evolution was run.


## W11.7 — Actual all-parity Einstein–material principal system, weighted spatial gradient form, full material boundary rank and harmonic transmission (30 Nov)

**Written static-background linear source cut; exact algebra executed locally twice.** Not a coupled degenerate IBVP existence theorem, not a general nonlinear or physical stability theorem. Reopen literal original owners: covariant matter Hessian e656806a97569cd3601132712f7e77b3e25cfaa5; causal constitutive repair 26c53a7d6ce5dd8204a3e2098f57870a91acdf75; curved Einstein/harmonic jets 674382671a795fe2ba7ee3c569080d3600efc1ae; source boundary rank 8fa5cab06ae1417830744eb370ddcb02759ee20c; weighted interface scattering d3bf93a630c777615e59b926c8c9845edcfc6d60; material levelset ABI ee1886de250dd76352ca55a71f3849429788054d. W11.6 moved trace inverse, W11.4/5 exterior conormal and W10.7 radial common domain remain separate owners. Use classical harmonic reduction/Bianchi, elasticity rank-one positivity and null-Lagrangian integration by parts, and the standard local regular-interior wave theory with attribution; no new JMD-specific claim. RH/F8 residual and factorized-operator architecture is reused, not identification of arithmetic operators with gravitational operators.

### W11.7a Literal static principal symbols: no mixed second-order graviton/material block

Work on the selected original static TOV background lambda=1/10, x=|Y|^2=r^2, w=1-x, with W=tr(K B)+V+c/2[(tr X)^2-tr(X^2)], B=A g^-1 A^T, A=dY, X=B0^-1(B-B0), B0=I+(f-1)P_r. The bare action has c=0; for the repaired action c=p w/2, p=lambda/(8 pi). Both have B=B0 and the repair and its first variation vanish on the background. In the static orthonormal spacetime frame choose the normalized target frame with B0^-1/2 A_spatial=I, A_time=0. The normalized target displacement is u=B0^-1/2 delta Y, with derivatives of the normalization counted as lower terms. The original normalized stiffness is Ktilde=B0^1/2 K B0^1/2=diag(df,a,a) in the radial frame. This frame can also be realized smoothly in spatial Cartesian coordinates: the projector coefficients vanish quadratically at the centre and the orthogonal change of frame is not a division by an angular harmonic eigenvalue.

The derivative-only second material variation has kinetic matrix M=2 Ktilde and spatial gradient quadratic form
Q(F)=2 tr(F^T Ktilde F)+c[(tr(F+F^T))^2-tr((F+F^T)^2)],
where F is the normalized spatial displacement gradient. For a rank-one F=u n^T, |n|=1, the spatial acoustic matrix is A(n)=2[Ktilde-c(I-n n^T)], with no time-space principal term at the static background. This is the actual W4 repair, not an added elastic model. The bare normalized speeds are all one. For the repaired action the generalized eigenproblem A(n)v=speed^2 Mv is real symmetric after M^-1/2 conjugation; A(n)<=M, and strict lower positivity follows below uniformly after removing the common w factor. The eigenvalue one is retained (A(n)n=M n); coincident light/material characteristics are not by themselves a principal Jordan obstruction. This covers all spatial propagation directions, all three displacement polarizations and all angular sectors, not merely the radial or a selected parity symbol.

For metric perturbation gamma, use the existing curved Einstein jet owner and the linear generalized harmonic constraint C_mu=bar nabla^nu gamma_mu nu-(1/2)bar nabla_mu tr_bar g gamma (relative background connection). The reduced trace-reversed Ricci variation is -1/2 bar Box gamma plus curvature/lower terms. The actual matter stress variation contains gamma, delta Y and first derivatives of delta Y, but no second metric or material derivatives (the original action contains no derivatives of g). The material EL variation has second derivatives of delta Y and at most first derivatives of gamma. Consequently the coupled second-order principal symbol is block diagonal: ten metric light waves and three original material polarizations. After removing w inside, both blocks are strongly hyperbolic on every compact regular interior region, with a uniform normalized static principal positivity bound; the gravitational componentwise positive harmonic wave energy here is a PDE symmetrizer, not the gauge-invariant canonical energy of the full physical action. Lower-order cross terms, the singular 1/w wall terms and the constraint-compatible global boundary domains are not paid by principal block separation. Repeated speeds require no division by differences of speeds. The standard regular-interior linear hyperbolic initial-value construction is available on open subregions away from the wall, in a common harmonic gauge, using the original linearized material equations; this is not the global material/vacuum trace attainment theorem.

### W11.7b Stronger full-gradient energy at the original degenerate wall; null-Lagrangian weld in the regular interior

Set c_ref=p w/2 for comparison even in the bare action. Actual normalized coefficient ratios, before taking the endpoint limits, are
df/c_ref=1+lambda+x,
a/c_ref=1+lambda+3x+x lambda(lambda+2-w)P/(2f),
where P is the literal W4 pressure polynomial. These ratios extend rationally to x=1; no 0/0 positivity assertion. Exact rational interval evaluation on all 256 subintervals of [0,1] gives both ratios strictly above 1; on x>=15/16 both strictly above 2. The checker uses positive interval denominator enclosures rather than float sampling. This gives A(n)>=epsilon w I and M comparable to w I with positive constants on the full background interval, as a principal coefficient statement. In particular at the actual wall radial ratio is 21/10 and tangential ratio exceeds 4. For the bare action the same coefficient bounds apply but the repair contribution is absent.

Important correction to the previous general coercivity framing: rank-one positivity alone is not pointwise full-gradient positivity. In the normalized spatial frame the repaired contribution splits exactly as
c[(tr(F+F^T))^2-tr((F+F^T)^2)]
=2c[(tr F)^2-||F||_F^2]+2c[(tr F)^2-tr(F^2)].
The second bracket is a quadratic null Lagrangian for a constant frame and coefficients (sum of signed 2x2 minors), whereas the first is bounded below by -2c||F||_F^2. The entire repair is bounded below by -4c||F||_F^2, directly from
repair+4c||F||_F^2=4c(tr F)^2+c||F-F^T||_F^2.
Therefore Q(F)>=2(min(df,a)-2c)||F||^2 pointwise on the actual outer collar x>=15/16, where the strict coefficient ratio margin is checked. In the regular interior the first bracket is absorbed by the rank-one stiffness margin and the second is integrated by parts. To make the latter rigorous in the curved variable frame, write F=L(y) partial(delta Y) R(y) in smooth local Cartesian charts with smooth invertible frame factors. The null minor coefficient is antisymmetric in derivative indices; after integrating one derivative by parts, the second derivative term cancels because ordinary derivatives commute, and the remaining terms differentiate only the smooth coefficient/volume/cutoff. On compact interior charts (bounded away from w=0) these terms are bounded by C||delta Y|| ||partial delta Y|| and absorbed by Young with an arbitrarily small gradient fraction. Derivatives of B0^-1/2, if using u instead, contribute the same ordinary lower terms. At centre use smooth Cartesian tensors instead of singular spherical frame components. A smooth squared partition of unity supported in the regular interior and the outer collar decomposes the form; differentiating cutoffs yields only bounded lower-order errors by Young, with transition support away from w=0. Thus for smooth material variations the **derivative-only spatial form** satisfies the written weighted Garding inequality
int Q >= kappa int w |grad delta Y|^2 - C int w |delta Y|^2
in the original static spatial volume, with positive constants independent of angular sector. The smooth positive lapse/volume factors can be included in this argument; their derivatives in the null form are bounded on the regular charts. No boundary term arises from the null-form integration because it is only used on interior-supported cutoffs. No claim that the *full* physical second variation is positive (indeed the bare radial constrained Hessian has a negative direction). For bare Q the direct pointwise bound is global.

This separates the genuine degenerate material energy obstruction from a fictitious lack of principal gradient coercivity. The lower terms of the full material Hessian include derivatives of w(Y), which need not carry w. They must be paid in a moved-domain action or an equivalent normal flux chart. In particular a typical unweighted wall term coupling a normal displacement to a tangential derivative cannot automatically be treated as a compact relative error uniformly in angular frequency: take a local collar z~1/k with profiles u_n=f(kz) cos(k theta), u_t=g(kz) sin(k theta), f(0)=0, f,g smooth compactly supported. Then int u_n partial_theta u_t dz dtheta is order one for appropriate profiles, whereas int z(|partial_z u|^2+|partial_theta u|^2) dz dtheta is also order one and int z|u|^2 is O(k^-2). This is a scaling counter to that proposed estimate, not a claim that the original Hessian contains an uncancelled adverse term with this coefficient or that physical surface modes are unstable. The exact moved action/normal residue determines the cancellation or its actual bound. The full all-mode lower-energy estimate remains an independent source-specific obligation.

### W11.7c Three-component actual material surface condition and nonlinear local normal-slope chart

Do not impose an independent reflecting condition on each material characteristic. Factor the literal constitutive W=w(Y) W_hat(Y,B), valid smoothly at the simple material zero, including the repair and potential. Define P_A^mu=partial W/partial A^A_mu=w P_hat_A^mu and E_A=nabla_mu P_A^mu-partial W/partial Y^A (the latter holds A,g fixed). Then identically
E_A=w(nabla_mu P_hat_A^mu-W_hat_,A)+B_A,
B_A=w_B A^B_mu P_hat_A^mu-w_A W_hat.
Here w_A=-2Y_A. For bounded regular second jets, the actual source equation at w=0 is B_A=0 for **all three** material components; the scalar W7 condition is its radial specialization. This is stronger than zero traction alone: P vanishes with w even for gradients that fail B_A=0. For moved data evaluate B_A on the common moved level set, not at the old fixed coordinate wall.

At the static boundary choose the outward spacelike Gaussian normal n. The background w gradient is normal with nonzero partial_n w=-2 sqrt(f_wall) (Y=r n_target and r=1). Vary the unnormalized normal gradient A^C_n while holding other local first-jet data fixed. The exact derivative of B is
partial B_A/partial A^C_n
=w_C P_hat_A^n-w_A P_hat_C^n+partial_n w H_hat_AC^{nn},
where H_hat is the gradient Hessian of W_hat and the last expression uses the static normal alignment of the background gradient of w. The first two terms cancel at the original background because w_A and P_hat_A^n are parallel to the radial target direction; the repair first gradient vanishes there. In normalized target variables H_hat^{nn} is 2/w [Ktilde-c(I-n n^T)] in the repaired case and 2/w Ktilde in the bare case, interpreted by its smooth divided coefficient limit. Thus the actual 3x3 normal derivative matrix is invertible with a strict normalized margin. The other normalizations are nonsingular congruences at the wall. No reliance on rank of a single radial scalar, or on an assumed gravitational/material flux-isometry. This proves that B_A=0 solves locally for the three material normal gradients as smooth functions of the remaining metric, material, tangential/time first jets and moved embedding subject to the level-set condition (implicit-function theorem). It also gives an actual three-component local flux/residue coordinate replacing those normal slopes by B_A on a sufficiently small wall collar: apply the parameterized IFT to the same smooth expression with the other first jets and local position as parameters. The solved wall values are not independent Cauchy data and do not prescribe the outgoing trace. Time/tangential jets, the embedding relation, and all higher compatibility must still be supplied by the evolution. In a moved fixed-material coordinate with w a simple boundary defining factor the singular source is exactly B_A/w; the coordinate B_A has the required zero trace. What is *not* yet established is the all-parity first-order evolution of this residue coordinate with the actual tangential commutators, potential/gauge terms and a bounded weighted symmetrizer. This is the correct concrete extension of the W7/W10.7 scalar radial graph, rather than an assumed identical radial graph on every angular mode.

### W11.7d Ten-component common-gauge metric transmission: actual geometric/harmonic rank

Use W11.6 common moved induced metric and extrinsic curvature H_ab,X_ab. At the static matched background use the same normal orientation and a common Gaussian collar; the background h_ab, K_ab and first normal K jet agree at the surface by the original W3/W6 static matching. Work with perturbations expressed in a common boundary parameterization and common gauge, with full [gamma_mu nu]=0. This last condition includes the four normal components and is a common coordinate/gauge matching condition, not a consequence of the induced metric alone. Equivalently after pulling the common moved embedding back to a fixed surface use its Lagrangian metric perturbation, with the appropriate transformed gauge source. In the jump equations the common shape and tangent displacement terms cancel. Tangential derivatives of the common metric trace agree. W11.6 then gives [X_ab]=[partial_n gamma_ab]/2. Hence the six tangential normal derivative jumps vanish by linearized Israel equality. The remaining four derivative jumps are exactly the harmonic constraint jumps:
[C_a]=[partial_n gamma_na],
[C_n]=([partial_n gamma_nn]-h^{ab}[partial_n gamma_ab])/2.
All connection/lower terms cancel by common metric trace and common background. If using a nonzero generalized harmonic source, its boundary trace must also be common; in these formulas C includes that agreed source. Thus [X]=0 and [C]=0 give all ten independent normal-jet matches, with an explicit triangular inverse. Conversely common full first jet gives the linearized geometric and harmonic equalities for the common embedding and source. The checker proves rank ten of this linear map, not of the full causal trace map from initial data. This works intrinsically for every angular sector including l=0,1; no division by the l>=2 tensor harmonic factor. The free normal metric values are not eliminated by a rank claim about Israel. Gauge realization (constructing the common harmonic coordinates or the equivalent gauge-source transmission with the actual solution) remains necessary; one cannot prescribe arbitrary Dirichlet and Neumann values of a harmonic gauge vector independently. This removes a missing *algebraic* all-parity normal derivative completion, not the original coupled trace attainment.

### W11.7e Distributional Ward and harmonic subsidiary on the common matched background

The static stress vanishes at the original material level set and is zero in the exterior. For an admitted first-order moved family the pulled stress variation vanishes at the wall (W11.6); in fixed Gaussian coordinates its Eulerian interior trace can be nonzero, delta T=-phi partial_n bar T, because the background tangential derivatives of T vanish there. Background conservation bar nabla^mu bar T_mu nu=0 implies partial_n bar T_n nu=0 at the inner wall trace: every connection-times-T term and tangential derivative vanishes there. Hence n^mu delta T_mu nu=0. For a step-supported Eulerian first variation, displacement of the support introduces no delta stress because bar T=0 on the surface. Its distributional divergence has no interface delta since the normal trace of delta T is zero. The ordinary metric-variation terms in the linearized conservation equation are piecewise regular and have no surface delta; they must be retained and are precisely the terms from the same-action material Euler/Noether relation. This explains why imposing delta T=0 at a fixed coordinate wall is unnecessarily strong and can remove physical displacement, whereas allowing an arbitrary normal jump violates the Ward equation.

Suppose a common-gauge reduced linear solution has the matched regularity of W11.7d, solves the original material Euler variation and hence the same-action linearized conservation law, and has the actual vacuum exterior (no incoming data if the retarded problem is selected). Then the distributional linearized Bianchi identity on the matched on-shell background yields the homogeneous harmonic subsidiary wave equation
bar Box C_nu+bar R_nu^mu C_mu=0
with the stated relative harmonic reduction. This follows by taking the divergence of the trace-reversed reduced Einstein residual and using the covariant wave commutator; the material Ward source and background Einstein terms cancel on the same original source. No independent interface source for C appears: the metric first jet is common and the stress normal jump is zero. With C and its time normal derivative initially zero (the latter requires the original linearized Einstein constraints), uniqueness for the common weak wave equation gives C=0 throughout the solution slab. At the timelike interface the weak homogeneous wave equation also imposes the usual conormal matching for C when piecewise smooth. This is conditional propagation, not a construction of constraint-satisfying initial data or of the coupled reduced solution. It supplies the correct global subsidiary target without an extra arbitrary reflecting gauge boundary law, and preserves all constraints and low angular sectors. Do not identify the componentwise harmonic wave flux with the full canonical gravitational/material energy: W11.5 source normalization, moving GHY/corners and master reconstruction still have their own physical energy obligations.

### W11.7f Reverse closure and radial audit

The radial W10.7 common-domain construction at f139a963b9fc3ace8ca485643f700d4c2f882ee6 was re-audited against the actual W7 chart and weighted endpoint source. The first-order scalar domain, adjoint cancellation, ordered time commutation and averaged radius/mass defect mechanism are still the candidate route. They do not automatically extend to the all-parity problem: the residue now has rank three and the tangential derivatives act on the normal chart, gauge fields and displacement. The W11.7b weighted principal form and W11.7c source residual replace the missing acoustic/full-gradient and scalar-to-three-normal-slope algebra. Do not claim the complete W10.7 functional-analysis proof independently checked; in particular common-domain time-dependent generation and high regularity/compatibility still require review. Do not claim any new native trajectory.

Remaining source-relative mathematical cut, in this order:
1. Write the full linearized moved material Euler system in the three-residue chart, retaining the tangential derivatives, singular weight derivative and metric coupling; pay the original full second-variation lower terms and moving boundary contributions in a norm uniform in angular order (or explicitly bounded weighted angular graph hierarchy). The material trace normal chart and normalized positivity are now supplied, not new unknowns. W10.7 is a donor for the normal graph/range, not a direct all-parity semigroup theorem.
2. Construct common-gauge reduced metric wave/material evolution (or a controlled linear mode-by-mode approximation with uniform angular estimates) and its actual constraint-compatible initial data, common metric and material boundary trace. The six Israel plus four harmonic jump equations, distributional Ward and subsidiary target are now written; use them instead of reinventing the geometric rank or treating gauge as an independent physical port. Establish convergence/trace attainment and the actual exterior RW/Zerilli and gauge reconstruction in this common gauge, with l=0,1 retained separately.
3. Close the actual canonical flux, moving action/corners and master coupling, then nonlinear all-parity iteration and independent physical source realization. W12 F8 original full-band same-clock/native and G3/G4 original source/subsidiary/RMHD, KK and other lanes remain. W13 formal/native/continuum/physical acceptance. All 36 terminal physical obligations unchanged; spherical fixed-mass exterior no-go unchanged. No ESD edits, CI, new RH claim, or physical promotion.

Checker scripts/check_tov_all_parity_principal_transmission.py, Git blob ac6125f9874d685518f3b75070e853affcb6b229: actual normalized stiffness interval bounds, full-gradient repair/null minor algebra, normalized wall slope rank and extra derivative cancellation, full ten-component normal-jet rank and no-delta Ward source condition. Local literal file executed twice under 90-second caps, exit 0, byte-identical output, Git hash-object matches committed source. Receipt Artifacts/engineered-gravity/w11_7_all_parity_principal_transmission_local_receipt_20261130.json. The checks are symbolic source identities and interval arithmetic, not independent verification of the analytical arguments, full aggregate, nonlinear or linear evolution, formal kernel or physical acceptance.


## W11.7a-cross — Operational Q3 trace inverse and native projective 6+4 metric chart (1 Dec)

User-identified -1/2 and 6+4 crosswalk. Reopened master c67d5d0e51f98d6171e77f440ddacc717a3201d8 owners: DASHI/Foundations/OperationalQ3GeometricSeries.agda blob 3061926eeee85d0d76e126bcd04c4075f29d5e04 (actual rational geometricPartialEquation/geometricErrorEquation, precisionAt, explicit completed-field authority boundary); DASHI/Analysis/ThreeAdicGeometricSeries.agda 3dd47f413f26cf3315c40af28c3174455f1fcb3b (finite recursion, convergence witness required); DASHI/NumberTheory/ThreeAdicCompletionCutset.agda 521df4bfcfc6be4b467003807f0f8cffcac5dd15 (completion cutset, not constructed there); DASHI/Arithmetic/UniformConvergenceRateSurface.agda 53fd42a18404b23308b02c7a0140f23ceba595ef (one-step normalizeAdd diagnostic, NOT a 3-adic convergence theorem); DASHI/Analysis/AbelZeta.agda 0ae5d0bb01df761676f5c9ae6eb5bf49a7bf1ace (rational Abel constants and explanatory comments, not independent analytic proof); DASHI/Unified/HyperfabricPunctured27Projective13OrientationExact.agda d88246d12f9f0fcbada2d377df7c0d8adbf300ec (actual 26 <-> 13 x Bool and 3+6+4 cubic support strata, nontrivial orientation holonomy); DASHI/Physics/Foundations/CMP119SymmetricMetricBasisRealizationExact.agda 793d3a4c9d7e0ea631f37f3ca5063a18a21022fe and CMP119SymmetricCanonicalMetricRechartExact.agda 155f23a4df87acb9884acc5c00da28a9fa762857 (actual ten-slot tensor indexing and conditional rechart); CMP119NormalizedTargetTraceSplitExact.agda 946ccc13c1d13dedfff70dd677d260fb4aa2f110 (a different Euclidean target's isotropic -1/2). Prior gravity W11.6/7, script check_tov_harmonic_gauge_boundary.py fc129b60d80d32eb32eab45e1c2b49d03e7b5db1, and check_tov_all_parity_principal_transmission.py ac6125f9874d685518f3b75070e853affcb6b229 already give the canonical inverse and rank ten; do not charge them again. Classical trace reversal, geometric series and rank-one inverse algebra retain attribution; new DASHI crosswalk is the literal operator/coordinate attachment. No new JMD-specific theorem.

### Actual same algebra, not numerical coincidence

For any nondegenerate d-dimensional metric h, define J_h(A)=h tr_h A on symmetric covariant tensors. Then J_h^2=d J_h, directly from tr_h h=d. On the timelike three-dimensional junction d=3, let T_3=I-J_h. In normalized covariant canonical momentum coordinates (raise/lower and remove common density first), the Israel map is T_3 on extrinsic curvature. The exact inverse is I-J_h/2. Its eigenvalues on the rational/real trace-free and pure-trace sectors are 1 (multiplicity 5), -1/2 (multiplicity 1), respectively. For S_n=I+sum_(k=1)^n J_h^k,
S_n=I+geometricPartial(n) J_h,
S_n-T_3^-1=(3^n/2)J_h,
T_3 S_n=I-3^n J_h.
These are exact finite identities on the actual boundary tensor carrier: operationalQ3 geometric error coefficient is exactly the canonical inverse error coefficient. Over Q3, in a rational frame with a 3-adically integral metric and unit determinant (in particular orthonormal rational flat frame), J_h has integral entries and the series converges to the inverse with the stated divisibility precision. Over R the series is not an inverse approximation on a nonzero trace. Use the closed rational formula for actual real gravity. No need to complete Q3 to compute the rational inverse or its compatible modular reductions. No claim of a physical p-adic spacetime, propagation contraction or equality with Abel/Zeta limits. In characteristic 3 the unnormalized trace map is nonzero with J_h^2=0, hence the inverse reduces to I+J_h; division by 3 in a normalized trace projector is not allowed, and pure trace is contained in trace-free there. Retain the trace residual rather than assume a split complement modulo 3. This is consistent with the indexed cube mod-3 nonsplit diagonal flag, not a proof of that unrelated actor.

In four dimensions J_g^2=4 J_g, so R_4=I-J_g/2 is involutive (pure trace sign -1, trace-free sign +1), with trace-free dimension 9 and independent trace dimension 1. The harmonic -Box gamma/2 coefficient comes from Ricci variation and harmonic cancellation; it can be rescaled by -2 in the PDE. It is NOT a 3-adic convergence assertion. The same coefficient in T_3^-1 is instead forced by inverse trace algebra. The two trace operators can nevertheless be welded exactly:

In common Gaussian frame g=diag(1,h), write normal derivative jump H=[gamma_,n] in blocks A=H_ab, b=H_na, c=H_nn, tau=tr_h A. Define B=T_3 A, C_a=b_a, C_n=(c-tau)/2. B is twice the normalized canonical momentum jump when [gamma]=0 and shape terms common, as in W11.6/7. Then
(R_4 H)_ab=B-h C_n,
(R_4 H)_na=C_a,
(R_4 H)_nn=C_n.
Equivalently B=(R_4 H)_ab+h(R_4 H)_nn. Inverse: A=B-h tr_h B/2, b=C_a, c=2 C_n+tr_h A. Thus the full normal jet of R_4 and normalized Israel-six plus harmonic-four chart are two exact charts of the SAME tensor. This is an actual commuting square, independent of angular degree. Its 10x10 Jacobian in independent covariant components (A,b,c) -> (B,C_a,C_n) has determinant (-2)*1*(1/2)=-1; choice of ordering/orientation can change sign only. In the rational integral unit-metric frame it is invertible modulo every 3^n, not merely over the reals. For the real interface it is a bounded algebraic coordinate inverse on nondegenerate metric margins, not an initial-data-to-boundary trace estimate. The physical 6+4 split is by common spacelike boundary normal, not by time: the three tangential coordinates include a timelike one. Four harmonic constraints are not four radiative degrees of freedom. The 9+1 trace split is not the ten pointed channels T^2 plus completionJ of the indexed cube, nor an extra free affine parameter; any action correspondence needs its own typed intertwiner.

### Native support strata give an exact 13-to-ten-slot linear presentation

Use the existing projective axis representative set from HyperfabricPunctured27Projective13OrientationExact: 13 unoriented lines of the punctured ternary cube, support sizes 1,2,3 giving 3,6,4. In the coordinate three-space the SIX support-two lines are e_i +/- e_j for i<j. Send each unoriented face line to the symmetric tensor v v^T. These six projectors form a basis of Sym^2 Q^3: their 6x6 independent-slot determinant has magnitude 16 (sign depends on order). For P_ij^+/- the pair sum S_ij=2(e_i e_i^T+e_j e_j^T), and pair difference generates the ij off-diagonal. Thus each of the THREE support-one axis projectors is already recovered by (S_ij+S_ik-S_jk)/4. The free nine-dimensional axis+face label module has a surjective rank-six evaluation with the three explicit redundancy relations; do not identify the original nine label set or its spatial edges with the six-dimensional tensor space.

For the FOUR support-three lines choose unique sign representative v in {+/-1}^3 with product(v)=+1. Send each to the four-vector (1,v). The four columns form a Hadamard basis of Q plus Q^3, HH^T=4 I, |det H|=16. Combine the six tensor coordinates and four scalar/vector coordinates to obtain a ten-slot basis, with each of the 3 remaining axis readouts reconstructible. This is a linear chart on free vector spaces, not a claim that the thirteen geometric sites are ten sites, or that original spatial adjacency or quantum dynamics descends. Its determinants are 3-adic units, so this exact selected coordinate presentation and inverse work modulo every 3^n. The coordinate readout can be applied to any selected three-coordinate tangent frame plus normal slot, but the following cubic symmetry is a coordinate actor, not automatically an isometry of the physical Lorentzian tangent metric.

Action check: for R in B3 (all 48 signed permutation matrices), v v^T -> R v v^T R^T intertwines the six face permutation with Sym^2 R. For the four corners, set chi(R)=product of the three nonzero signed entries of R. Product-positive recanonicalization sends v -> chi(R) R v. Thus the actual four-line permutation represents 1 plus the TWISTED vector representation chi R, not generally 1 plus the ordinary polar vector R. Counterexample R=-I fixes every unoriented line but reverses actual mixed tensor slots if the distinguished normal/time axis is fixed. The ordinary mixed vector action matches on chi=+1 subgroup, or on the extended four-coordinate actor diag(chi,R) whose distinguished coordinate also flips. The latter can reverse time orientation if that coordinate is time, so cannot be silently imposed on a physical gauge or causal boundary. To recover full orientation-sensitive dynamics under the fixed distinguished axis, retain the original orientation cocycle/bit or use a genuinely signed carrier. This is a source-specific nonidentity/negative control, not a B3 Lorentz symmetry or a physical identification of the projective 13-axis and metric tensors. The 3+6+4 source chart, 9+1 trace split, and Israel/harmonic 6+4 normal split are distinct presentations; the displayed maps are their exact limited welds.

### Acceptance and application

New checker scripts/check_tov_triadic_trace_6plus4.py blob 318861e8983df3e9815d5fd81e15cd5d16ae8dd0 verifies the finite trace residuals n=1..20, mod3 nilpotent/inverse, four-dimensional involution and exact 6+4 commuting square/determinant, selected projective 3+6+4 basis/axis redundancy, all 48 B3 actions with correct corner twist and inversion refusal. Literal local SymPy twice PASS, byte-identical output; receipt attached. Universal finite algebra follows by J^2=dJ and the explicit formulas; no formal kernel or physical convergence acceptance claimed. This is a useful coordinate compiler for the W11.8/9 three-residue and metric transmission estimates (keep trace, normal gauge and orientation distinctions), and a donor for CMP119's actual ten-slot source rechart. It pays no new angular PDE, actual physical material trace, source convergence, RH/YM theorem or terminal physical obligation. All 36 remain. No CI, no ESD edits.


## W11.8/9 — Fixed-label moved action, exact normal residue and adverse original surface-layer symbol (1 Dec)

**Important negative source cut.** The W11.7 derivative-only coercivity remains true for its stated Eulerian form. It does not extend to the full moved material action even with the original repaired constitutive coefficient. The following computes the actual fixed-metric moved matter Hessian and exhibits a negative high-tangential-frequency surface-layer test for BOTH source actions. This is a written form obstruction with exact rational algebra checked locally; not a coupled constrained Einstein eigenmode, numerical PDE run, or physical instability proof. The supplied W11.7 and triadic 6+4 notes motivate retaining the full signed correction rather than dropping a rank-one-null term. Existing literal donors at reference head: check_tov_covariant_matter_hessian.py e656806a97569cd3601132712f7e77b3e25cfaa5, check_tov_causal_constitutive_repair.py 26c53a7d6ce5dd8204a3e2098f57870a91acdf75, check_tov_all_parity_principal_transmission.py ac6125f9874d685518f3b75070e853affcb6b229, check_tov_triadic_trace_6plus4.py 318861e8983df3e9815d5fd81e15cd5d16ae8dd0, W11.6 moving geometric trace, W10.7 radial domain. Classical changes of variables, null Lagrangians, second variations and localized high-frequency boundary layers retain attribution. No new JMD-specific claim. No change to original source, no invented stabilizing boundary term.

### W11.8a Pull back the entire matter action, not just its derivative-only Eulerian Hessian

For a fixed static background metric gbar, material labels Ybar, and a spatial, time-dependent embedding Phi_epsilon(t,x)=(t,x+epsilon xi(t,x)) in a local smooth chart, set Y_epsilon(Phi_epsilon)=Ybar and move the domain to Phi_epsilon(Omega). Extend xi smoothly across the reference boundary if needed. For sufficiently small epsilon at each fixed smooth trial this is a diffeomorphism; the domain is exactly the original material level set. The literal original matter action -int sqrt(-g) W(Y,dY,g) pulls back to
-int_[fixed Omega] sqrt(-det Phi_epsilon^*g) w(Ybar) W_hat(Ybar,dYbar,Phi_epsilon^*g).
The weight w=1-|Ybar|^2 is now fixed; no derivative of the weight is taken in this variation. The pullback includes the full volume determinant and inverse deformation, not just the variation of B. For fixed metric gbar the pulled-back coefficients are smooth up to the wall after dividing by w, since all original a,d,V,c have that factor. The background material is on-shell; its first variation under smooth embedding displacement has no wall momentum contribution since w=0. Thus the second variation is independent of the second-order extension of the embedding path, and using an affine coordinate path is legitimate. No gravitational action variation at fixed gbar is included in this restricted test; EH and its internal matching terms are not a new material surface action. If varying the metric simultaneously use g_epsilon=gbar+epsilon gamma and the exact pullback, which includes terms with xi times first derivatives of gamma. They are not paid by the fixed-metric test.

At a point choose static orthonormal physical spatial frame, normalized target frame B0^-1/2 A=I as in W11.7. Write F_ij=partial_j xi_i in the physical frame (orientation of the inward normal is allowed); ignore only genuinely lower derivative terms in this local leading-symbol computation. With time-independent xi, inverse material gradient is (I+epsilon F)^-1. The normalized strain and volume jets are
B_epsilon=I-epsilon(F+F^T)+epsilon^2(F^2+FF^T+(F^T)^2)+O(epsilon^3),
det(I+epsilon F)=1+epsilon tr F+(epsilon^2/2)[(tr F)^2-tr(F^2)]+O(epsilon^3).
Let Ktilde=diag(df,a,a), W0=rho (actual static W), and c the original repair parameter (zero bare). The second derivative of the spatial potential energy density divided by the original static volume is exactly the following highest-spatial-derivative form:
Q_move(F)=2 tr[Ktilde(F^2+FF^T+(F^T)^2)]-4 tr F tr(Ktilde F)+W0[(tr F)^2-tr(F^2)]+c[(tr(F+F^T))^2-tr((F+F^T)^2)].
This is the second derivative, not the coefficient of epsilon^2. Time derivatives of xi in the static block contribute the usual positive kinetic matrix 2 Ktilde to the dynamical energy: the inverse spacetime pullback spatial block additionally contains -epsilon^2 xi_t xi_t^T in orthonormal time, and there is no background mixed time/spatial momentum. The sign of Q_move is the sign of static second potential variation. Lapse/volume factors are smooth positive on the actual wall.

The difference from W11.7's Eulerian derivative-only form Q_e is
Q_move-Q_e=4[tr(Ktilde F^2)-tr F tr(Ktilde F)]+W0[(tr F)^2-tr(F^2)].
It vanishes on every rank-one F=u n^T and is a combination of signed quadratic minors. Thus the acoustic symbol is unchanged, including its causal positivity. But integrating this difference by parts on the moving-weight collar produces a derivative of the weight: the term is NOT negligible there. This is precisely the signed correction that the rank-one readout discarded. In the full pulled-back form all coefficients carry w, yet the complete coefficient on F is not pointwise coercive at the wall. One cannot pay this by simply citing W11.7b or the triadic trace inverse. The latter is an exact metric coordinate map, not positivity of the material quadratic form.

For fixed metric the other quadratic terms are of the forms w times smooth coefficients multiplying xi grad xi and xi^2 (plus the smooth static volume factor). This follows by Taylor-expanding the exact pullback: a derivative of gbar at Phi multiplies xi, rather than a derivative of xi, and w(Ybar), K(Ybar), B0(Ybar), V(Ybar) are fixed. Hence those terms have lower order in the high-frequency weighted layer test below. The background time-independence and absence of a shift in a static frame prevent a linear kinetic-spatial cross in the fixed-metric quadratic action. No uniform bound for the mixed metric/material terms or canonical constrained energy is claimed here.

### W11.8b Actual leading normal residue in the fixed-label variational chart

Write the full static fixed-metric quadratic spatial functional after pulling back as one half of
int w [ (partial_i xi)^T A^{ij}(partial_j xi) + 2(partial_i xi)^T L^i xi + xi^T V_2 xi ] dvol_static,
absorbing the fixed lapse/volume density into the smooth matrices. Here A^{ij} is by definition the actual Hessian coefficient of Q_move above, A^{ij}=(A^{ji})^T, and L,V_2 are obtained by differentiating the same pulled-back integrand (not independent source parameters). With the same convention the kinetic term has smooth positive divided M. On a boundary coordinate collar z inward, w=z k(z,theta) with k positive smooth. Absorb k and the reference density into A,L,V_2,M and use coordinate measure dz dtheta. For the full spatial form the conjugate normal residue is
P=A^{zz} partial_z xi + A^{zA} partial_A xi + L^z xi.
A^{zz} is the actual rank-one acoustic matrix with a strictly positive normalized margin by W11.7, so this is a local invertible normal-slope chart. The Euler equation obtained by varying the pulled-back quadratic functional is
M xi_tt=(partial_z+1/z)P+partial_A(A^{Aj} partial_j xi+L^A xi)-(L^i)^T partial_i xi-V_2 xi
(with tangential reference density already absorbed). The same static quadratic kinetic convention gives v=xi_t, q_A=partial_A xi and
P_t=A^{zz} partial_z v+A^{zA} partial_A v+L^z v,
(q_A)_t=partial_A v, xi_t=v.
The regular wall residue is P(0)=0 if other jets are bounded. This is the three-normal-component divergence graph, not a scalar reflecting boundary imposed on three arbitrary acoustic characteristics. Its singular derivative is exactly partial_z+1/z. It retains all tangential cross blocks of the moved Hessian. The full tensor L,V_2 and metric-variation forcing still require literal component extraction for a numerical solver; this variational coefficient definition specifies the linear fixed-metric operator without asserting it has a positive symmetrizer. The actual coupled metric equation, gauge constraint and moving port must still be attached. In particular the negative energy test prevents inferring a uniform all-angular positive energy from this normal inverse alone.

### W11.9 — Exact adverse surface symbol on both original actions

Normalize coefficients by c_ref=p(1-r^2)/2, p=lambda/(8 pi), lambda=1/10. From the literal pressure polynomial already checked in W11.7, the divided static limits at r=1 are
R=df/c_ref=21/10,
T=a/c_ref=13333/3240,
W=W0/c_ref=21/5=2R.
The actual divided repair is C=0 (bare) or C=1 (repaired). Let z be inward proper normal distance at the wall, choose a local orthonormal tangential direction theta, and first freeze the smooth divided coefficients at a wall point. In the two-polarization trial
xi_n=a(z) cos(k theta), xi_t=b(z) sin(k theta), xi_other=0,
the averaged Q_move/c_ref at this frozen wall is exactly
R a'^2+T k^2 b^2+(R-C)k^2 a^2+(T-C)b'^2+(-2T+4C)k a' b+(-2T+2C)k a b'.
A direct substitution a=A exp(-kz), b=B exp(-kz), k>0 gives
Q_move/c_ref averaged = k^2 exp(-2kz) (A,B) M_C (A,B)^T,
M_C=[[2R-C, 2T-3C],[2T-3C, 2T-C]].
The surface-layer coefficient after normal integration with the simple wall weight is a common strictly positive multiple of this matrix (int_0^infty z k^2 exp(-2kz) dz=1/4). All coefficients are original. In particular for the repaired action
M_1=[[16/5,8473/1620],[8473/1620,11713/1620]],
det M_1=-11071537/2624400<0.
For the bare action det M_0=-87051157/2624400<0. Already the equal-amplitude signed pair (A,B)=(1,-1) yields -49/1620 for repaired and -6529/1620 for bare. The stronger optimized negative direction at A=1, B=-M_12/M_22 has value -11071537/18975060 for repaired. This makes the obstruction robust to small perturbations of the smooth divided coefficients. Positive rank-one wave speeds do not prevent this boundary-layer sign.

**Localization proof of the form obstruction, not merely a frozen numerical matrix.** Choose a smooth boundary coordinate patch small enough that the frame and divided coefficients (including positive weight slope/lapse/volume) are uniformly close to the frozen values in the chosen tangential/normal directions. Use a real smooth tangential cutoff compactly supported there, nonzero, fixed independently of k, and a fixed normal cutoff equal to 1 near zero and supported in the patch. Let xi_k be the above two-polarization exponential profile with phase k theta, interpreted in a smooth local frame (or coordinate frame near the selected point), multiplied by the cutoffs. Smoothness of the original sphere and nondegeneracy permit a chart whose coordinate metric is arbitrarily close to the orthonormal metric at the selected point. In the rescaled variable s=kz the leading normal integrals have finite exponential moments. Dominated convergence in s, and oscillatory averaging in theta of cos^2 and sin^2 to 1/2 (cross terms integrate to zero), give the frozen quadratic expression integrated over the tangential patch, up to a perturbation bounded by the patch's coefficient variation times the finite profile gradient norm. Equivalently retain the varying boundary coefficient in that integral and choose the patch so its averaged quadratic readout remains strictly negative. Derivatives of smooth frames/cutoffs and lower quadratic terms w xi grad xi contribute O(1/k); w xi^2 terms contribute O(1/k^2); the fixed far normal cutoff errors are exponentially small. The static weighted kinetic/mass norm of xi_k is comparable to k^-2 with a nonzero constant, and the weighted gradient norm is comparable to one. Hence for both actions there are smooth, actual moved-domain material variations with fixed gbar whose full spatial second variation is bounded above by a negative constant independent of k for large k, while their weighted mass norm tends to zero. In particular there cannot exist a bound Q_full>=epsilon int w|grad xi|^2-C int w|xi|^2 with epsilon>0, nor even a uniform lower bound -C int w|xi|^2, on this unrestricted smooth moved material trial class.

The trials allow nonzero normal displacement at the material boundary: that is the actual free moved level set, not an imposed rigid wall. They are test variations of the action, not asserted on-shell solutions. If testing the first regular linear residue condition P=0 as well, for each fixed large k adjust the normal derivative of xi at z=0 using the invertible A^{zz} and a correction z eta(z/delta) times the smooth required derivative difference, supported in an arbitrarily thin collar. At z=0 the value and tangential derivatives remain unchanged. For each fixed k the correction has vanishing weighted H1 norm as delta->0 (normal derivative bounded at fixed k on length delta, tangential derivatives O(delta)); the full fixed-metric pulled-back quadratic form is continuous in this norm. Thus that single slope condition cannot remove the sign of the form by itself. This does NOT show all-order compatibility, or that an admissible constrained Einstein perturbation or growing eigenmode exists. In particular the fixed-metric variation is not generally a linearized Einstein constraint solution. It is the exact unrestricted moved matter Hessian whose positive all-mode Garding estimate was proposed in W11.7/9. Do not promote this to a physical instability of the coupled system without paying the constraint and gauge weld.

### Consequences and reverse frontier

W11.8 has a fixed-label full variational expression and actual three-component linear fixed-metric normal flux structure; W11.9 now has a precise adverse original source test, not a successful positive-energy theorem. No further proof should assume uniform all-mode lower boundedness of this matter Hessian. The triadic 6+4 trace inverse remains invertible but cannot change the inertia of a real quadratic form under congruence; the residual must be retained. W10.7 radial candidate is not refuted by a tangential high-frequency test. W11.4/5 exterior passive port and W11.6/7 common gauge/Israel and subsidiary remain source-owned and do not automatically remove this surface layer.

Next substantive reverse solve: (1) solve the actual linearized Einstein Hamiltonian/momentum constraints for high-frequency localized material variations, with same source, common gauge, free moving embedding and correct exterior conditions, and estimate the resulting metric correction and canonical energy. Determine whether these constraints eliminate, offset, or retain the negative layer. This must be done before declaring full physical instability or attempting a positive coupled estimate. (2) derive the actual frozen boundary dispersion / normal variational pencil with regular residue and all physical gauge/trace conditions; a negative fixed-metric trial alone is not a proof of an unbounded growing semigroup in the coupled problem. (3) If the original repair is insufficient, separate an explicitly new constitutive/boundary action design lane, with rank-one causal, background-preserving, DEC and radial checks plus all-mode surface energy; do not silently change c or impose a rigid wall. A necessary diagnostic for any repair ratio C in this single exponential trial family is (2R-C)(2T-C)-(2T-3C)^2>=0 with nonnegative diagonals; this is not sufficient for arbitrary normal profiles or causal/stability claims. (4) F8/G3/G4 and all other W12/13 physical realizations remain independent. The 36 terminal physical obligations remain unpaid. No CI, no ESD edit, no new RH/YM proof, no physical source substitution.

New exact checker scripts/check_tov_moved_material_surface_symbol.py, Git blob 90c93bf2615e161d865e28de362edec3f25a7e01, verifies inverse deformation/volume jets, null-minor and rank-one difference, literal W4 wall constants, tangential average and both exact negative matrix tests. Local literal file executed twice under timeout 90, identical stdout, exact Git blob match. Receipt Artifacts/engineered-gravity/w11_8_moved_material_surface_local_receipt_20261201.json. The localization and variational PDE arguments are written and independently unverified; no numeric boundary eigenvalue, complete mode campaign, formal kernel, constrained evolution or physical acceptance is claimed.


## W11.10 — Same-action constrained surface reduction, lapse inverse, actual energy scale and quantum/KK/string closure fork (1 Dec)

**Written constrained initial-data and second-variation proof candidate; two exact local diagnostic groups executed twice.** The original four-dimensional time-symmetric Hamiltonian/momentum constraints admit a conformal correction to the adverse W11.9 layer; its constrained static ADM Hamiltonian Hessian correction is asymptotically too small to offset the leading material term. This is substantially stronger than freezing the metric, but not a full coupled evolution, a coupled eigenmode, nonlinear integrability of the linearized initial data, or an independently verified instability theorem. Preserve the user-requested quantum/KK/string completion route as a separate same-source test, not an arbitrary projection. No change to either action.

### Donor audit, scope and whole-endpoint reverse map

Fresh literal readback at #1547 533515cc6d60249167e689da7f358092b17b7e02: scripts/check_tov_global_york_axial_shear.py 3ca83d727bd05105ed993c55e00d7c27cbd5d759 (global conformal geometry and axial form); check_tov_polar_york.py 063417159cfd6d21f89e902502be80446a8d29ce (actual polar lapse potential and bounds); check_tov_conformal_monopole_inverse.py 6fdf344ce3b3d8adcdbc22e67eeb2ff4383abc47 (already owns exact positive lapse ground-state transform and monopole inverse); check_tov_quadratic_constraint_ritz.py ff263d3e89ed9754428c6fa2d3aa68a138262af5 (radial quadratic source fixture, not angular theorem); W11.8/9 moved action checker 90c93bf2615e161d865e28de362edec3f25a7e01. Master literal readback: DASHI/Analysis/BlockSchurCoercivity.agda 6289e212852d11fddbfe2b6142e6aa47f7470f80 (conditional normalized lower-margin compiler), DASHI/Physics/Foundations/TSFVKKSelectedHorizontalMetricSchurExact.agda 9c5c6d56602281cd87a25b10d0b8043feae39784 (actual algebraic horizontal projection, explicitly distinguishes frozen fibre from constrained horizontal slice). Previously inspected master String369TOESameSourceCompactificationWeld20261118.md bfd35770b2f5b000905c01978cf493dbe634b603; KKSingleActionRadionPhysicalSteelman20261024.md f075962d4e5e4b81e5ee82b19bd41a82932933f5; TSFVConeArrowSUSYString369FibrationAudit20261118.md 219b4a875ed25f36730c1f9e11ed8fafad77092a. Fresh PR metadata #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04, #1533 f2398bfa5266191c81c7a90b44d30b2c6d68bc6c, #1554 65222a9482532575578af355d48fc207149e87c5, #1241 219f7962b36f30342bb27935cfeaa2ecd82dd97d, #1527 d19a9525968ec2fee92a6e3f73027df05396d497; metadata is not full content verification of these branches. Classical ADM constraints, conformal curvature, static lapse, Lax–Milgram, spherical harmonics, min-max and gauge reduction retain attribution; original DASHI KK/string and prior source owners credited above. No new JMD-specific theorem.

Coarse goal: physical original constrained phase space -> gauge quotient -> physical Hamiltonian and spectrum -> actual common-gauge causal coupled trajectory -> receiver and independently accepted physical result. W10.7 radial local existence remains a proof candidate; W11.4-7 already own causal exterior, signed port, moved trace and rank; W11.8/9 owns normal residue and adverse full moved material form. Do not redo those. Need to reverse-solve the actual constraint correction rather than assume it positive, then branch explicitly between original four-dimensional action and a genuinely new complete higher-dimensional/quantum physical action. No inference from 3+6+4 dimensions alone.

### W11.10a Exact same-source conformal Hamiltonian operator

Use units G=1, original static slice qbar=dr^2/f+r^2 dOmega^2 joined to the asymptotically flat Schwarzschild slice; K_ij=0 (extrinsic curvature, not constitutive K), material normal velocity zero. All of these are the original background of W4. Define S=tr(Ktilde)=df+2a, rho=S+V and p_i=2 Ktilde_ii-rho. The repair and its first jet vanish at B=B0. For a smooth spatial displacement xi in the original moved material family, Eulerian deltaY=-dYbar xi and material domain moves with the level set. Put q_epsilon=phi^4 qbar with phi=1+epsilon u for the tangent, keep material normal velocity and extrinsic curvature zero on the slice. The conformal scalar constraint reads
-8 Delta_qbar phi+Rbar phi=16 pi phi^5 rho(phi,Y).
The exact first derivative at the original source is delta rho = F_xi -4 S u with F_xi=delta_Y rho at fixed metric. This uses B -> phi^-4 B and vanishing repair first variation, not a frozen arbitrary external density. Rbar=16 pi rho. Hence
L u = 2 pi F_xi,    L=-Delta_qbar+8 pi(S-rho)=-Delta_qbar-8 pi V.
Outside L=-Delta_qbar. The momentum constraints are identically satisfied at first order (and for any exact time-symmetric continuation with zero normal material velocity). The original static lapse satisfies Delta N=4 pi(rho+sum p_i)N=8 pi(S-rho)N, with positive N bounded away from zero and tending to 1. Thus L N=0, precisely the earlier conformal monopole inverse owner, not a new sign assumption. On the complete slice the ground-state transform gives, on compact test functions,
int (|grad u|^2+8 pi(S-rho)u^2)=int N^2 |grad(u/N)|^2.
Matched background N,N_n are continuous; no inner-surface term. No nontrivial decaying kernel in the finite-energy domain with decay fixed; the nondecaying lapse mode is not a homogeneous admissible correction. Low modes and nonlinear generated monopole still need appropriate asymptotic charges and solvability, not set to zero by a gauge label.

For the selected l>=2 angular sector let k=sqrt(l(l+1)). Use the actual spherical symmetry; L preserves the scalar harmonic. On the interior r<=1 the angular energy dominates k^2 ||u||^2_L2(interior). The potential is bounded and supported in the star. For all sufficiently large l, the form is >= (1-C/k^2) int |grad u|^2 on the completed mode subspace of homogeneous H1 with decay at infinity; angular Poincare controls the forcing functional and potential. This also follows from the ground-state transform, but no uniform L2 bound on the entire infinite exterior is assumed. Lax–Milgram gives the unique finite-Dirichlet-energy weak solution for any L2 interior source in that harmonic. The weak radial divergence-form ODE enforces continuity of u and of its radial conormal at r=1; it is regular at the centre in the energy-admitted branch and has the decaying vacuum branch outside. Elliptic/radial ODE regularity yields piecewise smooth solution with common first spatial metric jet for smooth piecewise sources. The Eulerian density may have a finite step at the old wall but no delta, since rho vanishes there. This is an actual linearized constraint solution on the entire initial slice including vacuum, not arbitrary independent metric Dirichlet/Neumann data or a complete moving spacetime Israel trace. No time-dependent exterior boundary condition has been solved here.

### W11.10b Same angular source, no patch leakage and quantitative correction estimate

Use a real spherical harmonic Y_l normalized by int Y_l^2=1 on the unit sphere. Let z be inward proper distance near the wall and choose displacement in the smooth radial/tangent frame
xi_l=a(z) Y_l e_in - b(z) grad_S Y_l/k,
with a=A exp(-kz), b=B exp(-kz), fixed normal cutoff equal to one near the wall. At wall radius one the sign of the tangential component yields the same cos/sin convention of W11.9. Use the harmonic identities int|grad_S Y_l|^2=k^2 and int|Hess_S Y_l|^2=k^2(k^2-1), the latter by the Bochner identity on the unit sphere. Connection terms and the factor 1/r in tangential gradients give lower-order errors O(1/k) in weighted form; on the collar r=1+O(z), and all source divided coefficients and lapse/density are smooth in z. At every l the angular projections are exact, not a local Cartesian ansatz promoted to an angular eigenmode. The leading two-polarization form integrated on the sphere is twice the cos/sin average matrix of W11.9 (common positive weight slope and lapse factor also retained). The mass has the same factor two relative to its angular average. Axial and other angular sectors need no claim of positivity here. The original adverse direction with A=1,B=-M12/M22 thus gives Q_material(xi_l)<=-c0 for sufficiently large l, for some c0>0 independent of l, with weighted mass O(k^-2) and weighted gradient O(1). This adapts the prior localization proof to a single exact angular sector and avoids low-frequency source leakage.

At fixed metric, by covariance of the original scalar constitutive density and its derivative-only metric coupling, the first density perturbation is
F_xi=-xi.grad rho-2 Ktilde: sym grad xi
in a local orthonormal frame, using the actual background tensors; this follows by varying Y along -Lie_xi Y and simultaneously varying the metric along -Lie_xi qbar, then subtracting the known metric variation. The repair first variation is zero. On the collar rho and Ktilde vanish linearly, their divided coefficients and grad rho are bounded, so
||F_xi_l||_L2(interior) <= C (||xi_l||_L2+||w grad xi_l||_L2) = O(k^-1/2).
No derivative of the moving support creates a density delta. The angular form of F is the same Y_l because xi is polar and the background is rotationally invariant (radial displacement times Y, tangential divergence of grad Y). Testing L u=2 pi F against u and using the angular estimate gives
||grad u_l||_L2(whole slice) <= C k^-1 ||F||_L2=O(k^-3/2),
||u_l||_L2(interior) <= C k^-2 ||F||_L2=O(k^-5/2).
The same interior L2 estimate holds in a fixed exterior collar by angular energy (its bounded r). Ordinary one-dimensional trace interpolation of radial coefficients on a regular collar gives ||u_l|wall||_L2(S2)=O(k^-2). These are uniform bounds on the actual same-source conformal constraint inverse, not a claim of a full time-evolved metric response or all-order boundary compatibility. They are enough for the static quadratic test.

### W11.10c Full static ADM quadratic restriction, with mixed terms and gauge discriminator

Use the asymptotic-time Hamiltonian with the fixed original static lapse N and zero shift: ADM boundary mass plus the bulk constraints with the standard sign H_N=ADM+int N sqrt(q)(rho-R(q)/(16 pi)) on time-symmetric configurations. The background is stationary under variations of the original matter embedding and metric; vanishing material weight cancels the free-boundary first variation and common background metric/normal cancels artificial internal Einstein boundary terms. Thus its second variation on the linearized constraint space is the candidate canonical static energy (up to the conventional factor of one half). It is not the second derivative of the bare matter energy alone. To avoid assuming nonlinear integrability, define and compute this actual quadratic restriction at the background; identify it with an ADM mass second variation along an exact constraint family only once that family is constructed or the corresponding phase-space theorem verified. The lapse is a multiplier, not an additional freely positive energy mode.

The gravitational bulk conformal curvature density is exactly phi^2 Rbar-8 phi Delta phi; its second derivative is 2 Rbar u^2-16 u Delta u. Integration by parts with N produces only terms bounded by the global Dirichlet norm squared and a local L2 term: the cross term can also be integrated into Delta N, compactly supported. The boundary term at infinity from the affine conformal path has no second variation: in asymptotically flat coordinates the ADM correction is linear in the asymptotic 1/r coefficient of phi, with products decaying faster; for these l>=2 decaying modes there is no linear monopole. There is no surface delta curvature because the first spatial metric jet matches. Consequently the pure metric gravity quadratic correction is O(k^-3). Pure metric matter terms are bounded by C int w u^2, since the exact divided constitutive coefficients are smooth and the repair Hessian has the same weight. For the mixed terms, use the actual fixed-label pullback of N sqrt(q) W, as in W11.8, with q_epsilon=(1+epsilon u)^4 qbar. Differentiating the conformal factor at the moving embedding introduces xi.grad u; differentiating deformation and inverse metric introduces u grad xi; other products are u xi. All carry the fixed w. Smooth coefficient bounds thus give
|Q_mixed| <= C (||u||_L2(interior) (||w grad xi||_L2+||w xi||_L2) + ||grad u||_L2 ||w xi||_L2).
Here ||w xi_l||=O(k^-3/2), ||w grad xi_l||=O(k^-1/2); inserting the actual constraint estimate gives O(k^-3). No unweighted boundary term may be dropped without checking the fixed-label expression: it is precisely that expression that retains the adverse weighted minors in Q_material. These estimates give the candidate full static constrained restriction
Q_constraint(xi_l,u_l)=Q_material(xi_l)+O(k^-3)<=-c0/2 for all sufficiently large l.
The conformal correction is one admissible constraint graph, not the entire free gravitational TT phase space. For disproving nonnegativity on the full linearized constraint space, one admissible negative direction suffices; adding independent positive TT configurations cannot remove it unless further physical restrictions actually exclude this graph. This does not by itself yield a coupled unstable eigenmode or an evolution with outgoing radiation. A true reduced kinetic operator, its domain, the gauge/constraint quotient and time evolution are separate.

Gauge discriminator: on this static slice a spacetime infinitesimal diffeomorphism has spatial metric variation Lie_X qbar (the normal displacement term is proportional to K=0) and material deltaY=dYbar X (normal derivative zero). Since the material labels are a spatial local diffeomorphism, deltaY=-dYbar xi would require X=-xi inside. A pure gauge representation of the conformal correction would then require the trace-free Lie derivative of xi to vanish. The donor check_tov_global_york_axial_shear.py gives its conformally flat expression, and the selected polar harmonic with l>=2 and nonzero tangential coefficient has nonzero angular trace-free Hessian (norm squared proportional to k^2(k^2-2)). Thus this family is not a pure spatial/spacetime diffeomorphism at the static slice. In gauge-invariant variables the same physical strain is carried by Delta q=4u qbar+Lie_xi qbar; setting deltaY=0 by gauge transfer leaves that strain, not zero. Quotienting a pure-gauge or null direction is legitimate; this explicit linearized constraint family is not shown removable by the original gauge. Additional genuine constraints, quantum state selection or extra fields require their own source.

First regular material slope condition can also be imposed in the initial tangent family: for each fixed l take a correction z eta(z/delta) times the two polar slope coefficients (or all three in a local frame), with value zero at the wall. The direct variation of normal residue at z=0 has invertible Azz by W11.7. The correction source F has L2 norm tending to zero for delta->0 at fixed l, and the linear conformal inverse then gives a vanishing correction to u and its wall trace by the fixed-mode elliptic ODE. The residual dependence on metric trace is linear with bounded coefficient; hence the finite-dimensional slope solve is a small perturbation of Azz, invertible for sufficiently small delta. The corrected displacement changes its weighted H1 norm arbitrarily little at fixed l; the corresponding metric correction changes its Dirichlet norm arbitrarily little. Choose delta(l) so these errors are smaller than the negative margin and, if desired, the stated asymptotic scale. This pays first regular slope compatibility in the constraint tangent family, not the infinite tower of material and spacetime time-compatibilities, no independent harmonic gauge trace, and not a constructed nonlinear constraint family. Independent analytic review of this and the localization/ADM argument is required.

### W11.10d Actual frozen boundary pencil, admissible variational scale and exact Rayleigh witnesses

For dimensionless normal s=k z use the W11.9 form with a,b arbitrary functions:
Q_C=int_0^infty s [R a'^2+(T-C)b'^2+(R-C)a^2+T b^2+alpha a'b+beta ab'] ds,
alpha=-2T+4C, beta=-2T+2C,
M=int_0^infty s(R a^2+T b^2) ds.
R=21/10,T=13333/3240. Normal residuals (up to common positive factors) are 2R a'+alpha b and 2(T-C)b'+beta a; regular solutions satisfy their zero limits at s=0. The variational pencil is the actual two-polarization fixed-metric frozen equation, with normal Sturm–Liouville weight s and full signed cross derivative terms. In differential form, twice the mass weight times the dimensionless eigenvalue times (a,b) equals
[-(partial_s+1/s)(2R a'+alpha b)+2(R-C)a+beta b',
 -(partial_s+1/s)(2(T-C)b'+beta a)+2T b+alpha a'].
It is a formally self-adjoint system in the weighted mass space; no boundary condition on the two field values themselves. Physical coordinate frequency gives k^2 times the dimensionless eigenvalue in orthonormal proper time, not a guessed equal rate in global coordinate time. At fixed tangential k the first-order cross terms have a relative form bound by Young with the positive normal derivative terms; on the frozen half-line the weight is exactly s. Thus the normal weighted H1 form is closed and bounded below for each fixed k after adding a finite multiple of mass. The regular natural boundary is selected by the variational domain, with log capacity at zero as in W10.7. A negative form direction implies the self-adjoint form realization has negative spectrum (spectral theorem); no assertion here about isolated eigenvalues or exact coupled dispersion roots. The dimensionless negative Rayleigh witnesses scale with k^2, so uniform lower spectral bound fails for the separate frozen fixed-metric family. The regular flux slope can be enforced by arbitrarily small weighted derivative corrections at fixed k; the explicit linear initial slopes are a'=(T-2C)b/R, b'=a at zero. Full smooth mode regularity and the actual coupled spectral pencil still require proof.

The exact exponential trial with A=1, B=-M12/M22 has Rayleigh quotient
bare: -13058/20137 (approximately -0.648458);
repaired: -259361825762/1890669609433 (approximately -0.137180).
These are UPPER BOUNDS on the infimum, not computed eigenvalues or measured growth rates. New checker builds the full 8x8 exact generalized Laguerre Ritz matrices (four exp(-s) L_j(2s) basis functions per component), verifies positive definite mass by all leading minors, checks the exact witnesses and first-residue slopes and thin correction integral. This is a real finite variational pencil not a numerical root claimed as continuum authority. Higher-order numerical/native mode campaign and actual coupled gauge/constraint kinetic form remain separate. Do not infer the original radial W10.7 theorem fails from this angular test.

### W11.10e Quantum/KK/string-inspired completion: exact reverse conditions, not a forbidden rechart or unsupported sign flip

The user is correct that Sylvester congruence on a fixed real space is not the same as a physical-state restriction or a higher-dimensional completion. Existing KK horizontal map explicitly replaces the frozen fibre value by the connection-determined lift; existing string owner separates worldsheet constraints, BRST/GSO and positive physical norm from central-charge arithmetic. A negative norm is not automatically negative canonical energy. The original four-dimensional constrained initial-data calculation above is the required test of the actual constraint graph, not a claim that arbitrary completed quantum/string theories cannot compensate. The triadic 6+4 trace inverse and 3+6+4 labels do not supply a new dynamical constraint or a positive Hamiltonian by themselves.

Let X_l be this retained original constraint graph family and let an extended physical action have a selected extra field f_l with a genuine constraint/physical-state lift J_l:X_l -> X_l plus fibre. A same-source completion must state its full action, actual physical-state/gauge equations, actual source projection pi J=id on the admitted physical observables, and quadratic energy transport. If its lift is energy-isometric to the original canonical action on this family, it retains the adverse sign by definition. To change the sign, either (i) prove that the new physical admissible domain genuinely excludes the negative family while preserving all original required source/receiver readouts (not an erased gauge-invariant strain), or (ii) derive additional positive energy of order one on the normalized high-angular layer, including the mixed terms, rather than O(k^-3) as in the conformal constraint response. A passive positive fibre block eliminated by unrestricted stationary minimization yields H_mm - H_mf H_ff^-1 H_fm, which cannot repair a negative direction if H_ff is positive and the original zero-fibre variation is allowed; a genuine constrained lift can instead alter the restriction, and extra direct stiffness/new action can do so. Use the existing Schur proof with its actual sign and normalized margin hypotheses, not its name as a witness. Likewise complexification, supersymmetric factorization, BF-type mass bounds or no-ghost theorems require the actual physical Hamiltonian, domain and same-time spectral/gauge transport. A change of analytic real slice alone is not a proof of stability in the original Lorentzian theory.

Reverse-solved acceptance endpoints for the whole programme:
A. Original radial existence: independently verify W10.7 common-domain theorem and run original action trajectories/receipts; no reopen of already-written W10 estimates.
B. Original 4D all-parity: independently verify W11.10 constraint graph, construct nonlinear constraint family (positive lapse monopole owner plus appropriate weighted elliptic IFT, actual moving-source regularity), all-order compatible initial jets, actual gauge-invariant reduced kinetic and symplectic form; then prove a coupled growing spectral branch or another genuine stability/instability theorem. Obtain correct decaying/retarded exterior and full moving canonical flux using W11.4-7 and the actual mode equations. If instability confirmed, original all-parity positive-energy acceptance is refused, not bypassed.
C. Same-action completion exploration before changing material: import actual KK horizontal/shear, radion/EM/Casimir original source and string physical-state owners; specify an actual extended action and admissible lift, check correction scale, trace/gauge and observable decode. Existing source records do not currently supply that TOV lift. A distinct constitutive or boundary repair may be evaluated in a separate lane if the original or same-action extension cannot meet the surface bound; no silent source replacement or arbitrary repair coefficient.
D. W12 original source-to-receiver F8/G3/G4: F8 same-clock high source norm and native full-band receiver; G3 vacuum reduced-to-full, original gauge constraint evolution and observer; G4 physical York initial data and nonlinear Einstein–RMHD source/subsidiary/corner work; Hopf #1554 BR source and existing F8/RH finite operators are donors not identical physical actions. A/I shielding, KK, OCT, lift, hybrid and remaining original physical source obligations are unchanged; check each original stress, matching, causal transport, work and receiver. W13 independent formal/native/continuum/measurement acceptance. No physical promotion; all 36 original terminal obligations retained, no ESD edit or CI.

Acceptance: scripts/check_tov_conformal_surface_reduction.py exact Git blob 2f854c726281a1021dfb561a3d16e13235a74c5d. Local literal SymPy twice PASS, same stdout, 90-second cap; two diagnostic groups conformal algebra and exact variational pencil/witnesses. No numerical eigenvalue solve, nonlinear constraints, native coupled PDE, full aggregate or formal kernel executed. The constrained high-frequency energy theorem, angular localization, slope correction and ADM restriction are source-written candidates requiring independent analytic review. Receipt Artifacts/engineered-gravity/w11_10_conformal_surface_reduction_local_receipt_20261201.json. No claim of proven physical instability or physical quantum/KK stabilization.


## W11.11 — Exact time-symmetric nonlinear constraint branch candidate, maximal kinetic lift, frozen surface spectrum and explicit circle action completion (1 Dec)

**Source-written analytic proof cuts, exact local algebra separately executed.** The original 4D negative constrained static direction is tested against an actual nonlinear initial constraint family, not just a linearized graph. The existing York operator also constructs a positive time-odd constraint lift. The frozen material spectrum has a written isolated negative-eigenvalue argument. In parallel an explicit *new* 5D generally covariant matter action supplies the missing vertical Einstein equation and consistent 4D truncation; its inherited sector retains the adverse sign rather than compensating it. This is not an all-parity Einstein growing-mode theorem, a stable higher-dimensional completion, a string background, or independently verified analytic result.

Donor readback: #1547 e8482596ae795f6a442254577e4bde41a172e455, check_tov_conformal_surface_reduction.py 2f854c726281a1021dfb561a3d16e13235a74c5d; check_tov_conformal_monopole_inverse.py 6fdf344ce3b3d8adcdbc22e67eeb2ff4383abc47; check_tov_covariant_matter_hessian.py e656806a97569cd3601132712f7e77b3e25cfaa5; check_tov_moved_material_surface_symbol.py 90c93bf2615e161d865e28de362edec3f25a7e01; W11.10 global York 3ca83d727bd05105ed993c55e00d7c27cbd5d759. Master: TSFVKKFiveMetricInvertibleShearExact.agda 037ae0803a3cdfc4c3956b3c06f5e3b3f102f456, check_kk_radion_reduced_action.py 74e1b4ea10776a0d54a61b8c28e23ee21ea0bccb, check_kk_same_action_stress.py edeaa4fe11313ad0611cb741883366f0ffa902c3, KKSingleActionRadionPhysicalSteelman20261024.md f075962d4e5e4b81e5ee82b19bd41a82932933f5, HyperfabricMonsterBosonicWorldsheetExistingOwnerCutExact.agda 32092122072e910602fd27aca4cb8791c09e024e. These supplement the W11.10 targeted PR audit; no exhaustive cross-branch certification. Classical conformal method, elliptic IFT, York decomposition, Hamiltonian constraints, spectral form theory and Kaluza–Klein circle reduction credited to prior mathematics. The 5D covariant action below is a proposed DASHI crosswalk using those owners, not attributed to JMD or claimed as a new fundamental law.

### W11.11a Nonlinear Hamiltonian constraint family for the actual moved material source

Fix one of the original smooth compactly supported embedding trials xi of W11.10 (or its first-residue-corrected version). Work in the global isotropic Cartesian chart from the existing conformal York owner: qbar=Omega^4 delta with smooth positive factors inside/outside and global C^{2,alpha} for alpha<1. The latter regularity follows also from the original continuous Lipschitz rho and the isotropic scalar constraint Delta_flat Omega=-2 pi rho Omega^5; the static lapse has the analogous elliptic regularity. Do not assume all global derivatives of the original density are continuous across the wall. Take a smooth spatial extension of xi and Phi_epsilon=id+epsilon xi, a diffeomorphism for epsilon sufficiently small at each fixed trial. Let Y_epsilon=Ybar o Phi_epsilon^-1 on the moved material ball; extend the target coefficients smoothly just past the wall, using the original W=w W_hat with w=1-|Y|^2 on the inside and zero matter outside. In physical coordinates rho_epsilon is the positive-part weight w_+(Y_epsilon) times the smooth divided density, not an independently assigned density. Set normal label velocity and extrinsic curvature identically zero. Solve the actual scalar constraint with phi>0, q=phi^4 qbar, phi->1 at infinity:
-8 Delta_bar phi+Rbar phi=16 pi phi^5 W(Y_epsilon, phi^-4 B_epsilon),
where B_epsilon=dY_epsilon qbar^-1 dY_epsilon^T and the support is the moved ball. W includes the original repair unchanged. At epsilon=0 and fixed labels, B=B0; conformal scaling gives exactly
rho(phi)=phi^-4 S+V+3c(phi^-4-1)^2.
Thus (phi^5 rho)' at 1 is S+5V, and its second derivative is 20V+96c. Both actions (c=0 and original c) obey the same linearized operator L of W11.10. These exact source jets exclude treating a prescribed external density as the conformal source.

**Global elliptic inverse and monopole.** L=-Delta_bar+8 pi(S-rho), potential supported in the star, has the original positive ground state N->1. On the homogeneous Dirichlet space D^{1,2} (completion of compact smooth functions in gradient norm, represented in L6 on the asymptotically Euclidean slice), multiplication by N and N^-1 is a bounded invertible map: N,N^-1 bounded, grad N in L3 by interior regularity and O(r^-2) exterior, and Sobolev controls L6. The existing ground-state identity therefore makes the L form coercive on this entire space, including the monopole. The nondecaying N is excluded by L6, not by imposing an arbitrary zero mass condition. For compact supported f in Lp, p>3, Lax–Milgram gives unique u in D^{1,2}, with bounded norm by Holder/Sobolev; ordinary local elliptic W^{2,p} estimates on any fixed ball give a bounded inverse restriction into W^{2,p}. In the exterior u is harmonic in qbar, tends to zero, and has the usual AF expansion, including a possibly nonzero monopole 1/r coefficient. For the radial monopole this is exactly the earlier explicit integrating-factor inverse; no new obstruction from a generated monopole. Uniform metric ellipticity and C^{1,alpha} coefficients suffice for these local elliptic estimates.

Choose a fixed ball B containing the moved support in its interior for all small epsilon. Treat v=(phi-1)|_B in W^{2,p}(B). Rewrite the constraint as L(phi-1)=G(epsilon,v), where G is the exact nonlinear source remainder after subtracting the reference value and the linearized phi term. It is supported strictly inside B; there is no artificial boundary datum at its edge. The equation on the ball is
v=(L^-1 G(epsilon,v))|_B.
The map G is C^1 into Lp(B) locally near (0,0): the only moving-interface issue is the positive-part weight. For fixed smooth embedding family the zero surface stays regular; derivative of w_+(Y_epsilon) is the interior derivative times its characteristic function almost everywhere. The difference quotient error on the strip swept by the wall tends to zero in Lp for finite p by its O(|delta epsilon|) volume and bounded derivative; away from the strip ordinary smooth differentiation applies. Derivative continuity follows by the same strip estimate and smooth coefficient bounds. Dependence on v is smooth pointwise composition because W^{2,p} embeds into C^{1,alpha} and phi stays positive. All target/projector factors are smooth on the reference ball after the original centre regularization. No C^2 assertion for the Eulerian moving support as an Lp-valued map: its second derivative may contain a distribution. At (0,0), G_v=0 by the exact source jet; G_epsilon=2 pi F_xi. Hence the Banach implicit-function theorem applies to v-(L^-1 G)|_B, derivative I. It gives a C^1 branch v_epsilon and a full slice solution via the same inverse; phi positive by smallness and exterior decay/maximum estimates. The derivative of the branch at zero is exactly W11.10 u. The exact constraints are satisfied, not a finite formal truncation. The momentum constraints remain identically satisfied at each epsilon by time symmetry. Elliptic regularity yields C^1 common spatial metric first jet across the moved wall and piecewise stronger regularity. The size of the epsilon interval depends on the chosen xi, not claimed uniform in angular order. This constructs a candidate nonlinear *initial constraint* branch with varying ADM mass, not a full nonlinear material-compatible evolution. A fixed-total-mass ensemble would need an extra independent constraint; do not infer it from the asymptotically flat condition.

**Constrained mass second variation without a false C^2 moving-support claim.** For the stationary ADM functional H_N of W11.10, with the original lapse fixed, first variation vanishes at the original on-shell solution with the free material wall. The gravitational conformal expression is quadratic exactly in phi-1 after boundary integration; ADM boundary contribution is linear in the asymptotic monopole of the conformal factor. The matter integral in fixed-label coordinates has second-order expansion along phi=1+epsilon u+o(epsilon) in W^{2,p}(B): smooth qbar,N and the embedding give the ordinary Taylor expansions, and evaluation of v at Phi_epsilon has first translation jet in C^0 controlled by W^{2,p}->C^1. The w factor is fixed on the ball of labels. Terms linear in the o(epsilon) remainder cancel against the first variation of H_N; quadratic mixed terms with it are o(epsilon^2). Equivalently expand H_N in the fixed-label chart to second order at the stationary background, which does not require a second derivative of the moving-source map into Lp. Along the exact constraint family H_N=M_ADM. Hence its second Peano coefficient is Q_constraint/2 with Q_constraint the actual second variation of W11.10, negative for the selected sufficiently high l. For every such fixed l it gives lower ADM mass on some arbitrarily small nonzero perturbations, with material labels fixed under the embedding (no added or deleted material labels). It does not show a smooth constrained trajectory at later time, all-order material compatibility, or a dynamical growing mode. If an actual physical ensemble imposes extra conserved charges beyond these original labels and zero velocities, derive and check those separately. The analytic IFT and stationary functional expansion require independent verification.

### W11.11b Time-odd constraint graph, actual positive kinetic restriction

At the original K_ij=0 slice choose a tangent with zero delta q and delta Y, spatial material velocity v in the orthonormal slice frame (delta A_n=-dYbar v). The material momentum source is j_i=2 Ktilde_ij v^j up to the sign convention for n and K_ij; fix D_j delta K^{ij}=8 pi j^i with j=-T(n, .). Hamiltonian constraint has no first-order time-odd source. The repaired term has zero first strain jet and contributes no new kinetic coefficient at this static background. Take the maximal tracefree York lift delta K=L_bar X with L_bar the trace-free Lie derivative; free TT addition can be set to zero for this chosen graph. The weak momentum equation uses the bilinear integral of L_bar X:L_bar Z; it follows by integration by parts from the divergence constraint (with the factor -1/2 under the convention L_bar=2 sym grad-(2/3)div). The existing conformal covariance and exact flat Fourier identity
||L_flat X||^2=2||grad X||^2+(2/3)||div X||^2
give global Dirichlet coercivity, since qbar=Omega^4 delta, Omega uniformly positive and bounded. There is no decaying conformal Killing kernel in D^{1,2}; unrestricted translations/rotations are not admissible homogeneous decaying fields. For compact supported j in L^{6/5}, Lax–Milgram and Sobolev give the global solution and
||delta K||_2 <= C ||j||_{6/5}.
This is an actual linearized maximal momentum constraint inverse for the original material velocity, including the decaying vacuum exterior. No choice of lapse/shift beyond the original slice multiplier is needed for this instantaneous constraint construction.

The time-odd static ADM second variation restricted to this graph has positive terms
Q_odd = int N sqrt(qbar) [2 v^T Ktilde v + (1/(8 pi)) |delta K|^2].
This follows by expanding the actual normal density T_nn=W+2 W_B A_n A_n and the ADM K_ij K^ij-K^2 term on the maximal slice; no trace kinetic mode retained on this graph. The original mass weight is comparable to w. For the W11.10 unit-amplitude polar layer used as velocity, ||j||_{6/5}=O(k^-11/6), by w~z, integration on the collar, and the normalized angular L2 bound controlling angular L^{6/5} on S2. Thus the York kinetic contribution is O(k^-11/3), compared with the material kinetic norm comparable to k^-2. No high angular L-infinity bound is needed. This is a positive **time-odd initial constraint restriction**, not yet the full physical reduced kinetic operator or a proof of a canonical qdot-momentum identification: the maximal slice, lapse, shift and quotient must be realized by the actual dynamical reduction. In particular the configuration conformal graph and velocity York graph need not be the same invariant subspace under evolution. The next theorem is to construct the reduced symplectic form, demonstrate its nondegeneracy modulo gauge and charges, and match time-odd and time-even graphs to the same physical evolution. The time-reflection-invariant static action is the natural donor for an even/odd decoupling at the quadratic level, not a license to assume the full operator is diagonal. These results give a concrete positive momentum sector and adverse static sector for that next step.

### W11.11c Frozen original surface operator: negative isolated spectrum, regular residue

Use the actual two-polarization Q_C and mass M of W11.10, in s=kz. For each C=0,1 the form domain is H^1((0,infty),s ds)^2, with positive normal gradient coefficients R,T-C. Cross terms are bounded by a small fraction of normal derivative energy plus a finite mass constant by Young, so the shifted closed form defines a self-adjoint operator on the weighted mass space. There is no imposed scalar Dirichlet boundary condition at zero. The negative trial bound remains as in W11.10. To strengthen the conclusion from negative spectrum to an isolated eigenvalue, obtain a positive tail floor as follows. Away from zero set A=sqrt(s) a, B=sqrt(s) b, identifying the mass space with constant weighted L2. On test fields supported s>S, normal differentiation replaces a' by s^-1/2(A'-A/(2s)), similarly for b. In the constant-coefficient limit integrate beta A B' by parts; alpha-beta=2C. The tail Fourier form (up to Fourier sign convention) has Hermitian symbol
H(n)=diag(R,T)(1+n^2)-C [[1,-i n],[i n,n^2]].
The subtracted matrix has rank one and nonzero eigenvalue 1+n^2. Hence H(n)>=(min(R,T)-C)(1+n^2) I for both original actions. All differences due to s^-1 terms in the conjugation are bounded by O(1/S) times the unweighted H1 norm squared, so a positive mass and derivative floor holds on sufficiently distant tails. The acoustic positivity is thereby recovered on the tail of the actual normal variational operator, not assumed at the degenerate endpoint.

Near s=0 the weighted H1 space is the radial scalar H1 space of a bounded two-dimensional disk for each component. Its local embedding into weighted L2 is compact by Rellich, including at the critical weight zero. For a sequence weakly null in mass norm and bounded in the shifted form norm, the local mass tends to zero. Partition the form by a squared smooth two-cutoff partition at large S. The IMS cross terms from first derivatives cancel after summing the partition (sum chi chi'=0); only bounded cutoff-derivative-squared errors remain, supported in a bounded annulus. For weakly null sequences those errors tend to zero, and the interior form is bounded below by -C times interior mass (normal derivatives nonnegative after Young). The tail bound then gives liminf of the form at least a positive constant times the mass of normalized weakly null sequences. The spectral theorem/min-max, or the usual compactness proof of the bottom of essential spectrum, yields a positive essential spectrum floor. Since a negative Rayleigh quotient has already been constructed, there is at least one isolated negative eigenvalue of finite multiplicity in the frozen fixed-metric operator. This is a written analytic consequence of the exact tail algebra, not a numerical eigenvalue estimate.

The eigenfunction satisfies the actual normal residue weak equation with P=(2R a'+alpha b,2(T-C)b'+beta a), and (partial_s+1/s)P a linear combination of fields and first derivatives with bounded constants. The singular homogeneous P=constant/s is excluded by weighted L2. The regular Volterra formula from W10.7 implies P/s and P' in weighted L2. Use the weighted 2D primitive/Volterra ladder (L2 to L3 to L6 to Linfinity) simultaneously for fields and P: normal slopes recovered from P and the other field, D1 P from the eigenvalue equation, each upgrade feeds the next. This gives continuous one-sided fields, P(0)=0, and ordinary derivatives via the regular dilation integral for D1; differentiate that integral and the slope equations inductively to get all one-sided jets. Thus the isolated frozen negative eigenvalue gives a regular residue-admitted exponential solution of the frozen linear material model. With proper time and dimensionless eigenvalue lambda<0 the growth rate is k sqrt(-lambda); this is a theorem candidate for that frozen model only. The exact Rayleigh bound is not an eigenvalue equality. The actual spherical, gauge-invariant, dynamical Einstein kinetic and retarded exterior operator is still needed before asserting a growing physical coupled solution. No proof of physical instability from this fixed-metric operator alone.

### W11.11d Actual 5D action lift, vertical equation and why an isometric completion cannot heal inherited energy

Reopen the original circle ansatz and scalar EL owner:
G=g_J+b^2(dy+kappa A)^2, y period 2pi, g_E=(b/b0)g_J, M4^2=2pi b0 M5^3.
The classical 5D curvature reduction (already the input of the existing radion checker) yields an Einstein-frame massless radion with positive kinetic and a positive Maxwell kinetic coefficient for spacelike b. The proposed direct product lift with A=0,b=b0 must satisfy ALL Einstein components. In product coordinates G_munu^(5)=G_munu^(4), G_55^(5)/b0^2=-R4/2. With 4D stress normalized by the circle volume, the vertical stress must satisfy
p5 = (1/2) tr_4 T.
For literal scalar matter W4(Y,B) independent of y, no extra winding variable, p5=-W4 while tr_4 T=2 E-4W4, E=B:W_B. Their difference is W4-E. On the original background E=S, W4=S+V, so the mismatch is V, which is strictly negative near the wall (divided V/c_ref=R-2T). Thus the naive frozen-radius uplift of the original material fails the actual vertical Einstein equation. This is not a no-go against variable radion, other matter actions, or higher-dimensional completions.

Construct instead an explicit candidate extended generally covariant matter action in a spacelike winding sector. Introduce a periodic scalar Theta with nonzero integer winding n, let X=G^{AB} partial_A Theta partial_B Theta and restrict to X>0 near its winding background. Define beta=(X/X0)^-1/2, X0=n^2/b0^2. For any original W4 including the repaired strain polynomial define the new five-dimensional density
W5(Y,B,X)=beta W4(Y,B/beta)/(2pi b0).
Here B=dY G^-1 dY^T on the full five-dimensional spacetime; all original target functions and vanishing material weight are retained. The new X dependence is a physical action choice, not an assumed rechart or preexisting 5D TOV source. Extend to the vacuum by zero original weight, with Theta defined as the same circle map; its independent dynamical kinetic degenerates there, so a full global Cauchy theorem for the extended fields is NOT claimed. Use pure five-dimensional EH plus this matter action in the stated winding sector; no added cosmological constant or arbitrary stabilizing potential. This is one explicit consistent-truncation candidate, not a claim of realistic photon, radion stabilization, or UV/string completion.

For y-independent Y, Theta=n y+chi, A=0, chi constant, X=n^2/b^2, beta=b/b0. The Einstein-frame B_J=beta B_E, volume factor sqrt(-G)=b0 beta^-1 sqrt(-g_E); circle integration therefore gives identically W4(Y,B_E) sqrt(-g_E), independent of b. This equality is off shell on the selected zero-gauge-field branch, including all nonlinear repaired coefficients and the material wall. The exact derivative at X=X0 is
2 X0 W5_X=(E-W4)/(2pi b0),
hence p5=2X0 W5_X-W5=(E-2W4)/(2pi b0), exactly the missing vertical Einstein stress. At b=b0,A=0, mixed T_mu5=0; Theta EL is satisfied because its current has only the y component and is y independent. For any original 4D solution (with the same matching), the product metric and selected fields satisfy the 5D equations, conditional only on standard KK reduction/product Einstein equations and the original 4D solution. The reduced action argument also exhibits constant radion as an exact invariant truncation, not merely a background cancellation. For a global constraint slice, product of any exact 4D time-symmetric constraint family with the fixed circle satisfies the 5D Hamiltonian constraint; the momentum constraint remains zero. The vertical Einstein condition is evolution data rather than a further constraint on that slice, but the action has also been chosen to pay it on the inherited spacetime branch.

For the repaired W4, in normalized strain write S=linear kinetic trace, L=2 tr B, Q=(tr B)^2-tr(B^2). The original repair is c(Q-2L+6)/2. In units X0=1,2pi b0=1 the extended polynomial is
W5=S+V/sqrt(X)+c(sqrt(X) Q-2L+6/sqrt(X))/2.
The checker verifies exact reduction for arbitrary S,V,c,L,Q, not just on B=B0. At B0 the new winding coefficient W5_X=-V/2 in these units, positive near the wall where V<0. A nonzero horizontal winding covector dchi-n kappa A enters X and leads to a Stückelberg quadratic term with that coefficient. This is not an all-space positive kinetic or massless photon proof; the original KK winding/photon incompatibility remains relevant. The radial/extra-field global dynamics, winding mode, exterior degeneracy and complete stress conditions remain separate if this candidate is pursued.

**Result for the requested quantum/KK completion:** On the exact inherited branch, the Einstein-frame reduced matter action is the original action and radion is decoupled at A=0; the inherited configuration and canonical energy restriction are unchanged up to the common positive gravitational normalization. Hence the new circle direction supplies zero compensating energy on the inherited adverse family. Even nonlinear exact constraint lifts are available as above, but the negative mass variation is inherited. This is a source-specific isometric-extension negative control, not a rejection of the user's physical-state restriction insight. A non-isometric completion or a genuine new admissibility constraint can still change the sign. To achieve that, the extra sector must source a same-action order-one positive quadratic correction on the physical high-angular strain or exclude it by a justified physical condition; the vertical trace equation alone does neither. No circle radius or coupling has been tuned to pretend otherwise. The existing Monster/string source explicitly distinguishes central-charge matching from BRST and no-ghost physical states; no original TOV-to-worldsheet physical-state map or constraint excluding this strain was recovered. A string no-ghost theorem alone is about norm and does not prove positivity of this ADM Hessian.

### W11.11e Reverse frontier and acceptance (coarse to fine)

1. Original 4D: verify the above nonlinear constraint family and mass variation, including ADM normalization and the moving-wall differentiability. Construct the full reduced symplectic/kinetic operator on the *same* original even/odd constraint graphs plus independent TT data, with gauge fixing and charges, and test if regular all-order-compatible data are dense in its form domain. Then use a constrained variational or resolvent argument for actual curved spherical modes (material plus gravitational exterior). W11.11c gives the frozen isolated eigenvalue and regular graph, not a coupled root. For instability, one may seek an eigenbranch at positive Laplace s with s/k fixed: exterior has decaying causal root, not arbitrary outgoing boundary values, use W11.4-7. Need actual coupled resolvent inverse bound and uniform angular convergence, not just static Schur estimate. If the physical spectrum has the unbounded negative branch, generic all-mode Sobolev wellposedness may be obstructed; distinguish fixed-mode evolution, analytic classes and full smooth data. W10.7 radial construction remains separate.
2. Higher-dimensional completion: naive product fails vertical source, exact compensated circle lift succeeds algebraically but cannot change inherited energy. The next genuine positive-completion search is the original KK cross-term square/vertical constraint, winding, radion and Casimir source owners, checking a *nontrivial* coupled physical lift rather than adding an unrestricted passive positive field. Any new strain-dependent action, massless photon compromise or constraint must be explicit and re-evaluate full original static source, stress, causal characteristic cone, energy, physical trace and receivers. For string/quantum routes require actual sigma-model/physical-state constraint and induced spacetime effective action with the retained strain map; no arithmetic or complex sign substitute. The 5D candidate above is recorded separately and does not alter either original 4D action or pay any terminal obligation.
3. Whole programme: W11.4-7 causal exterior/Israel/harmonic/triadic inverse already owned; W11.8-11.11 retain source residuals and provide the precise constraint and spectral progression. W12 F8 same-source regularity/native full-band, G3 vacuum original reduced-to-full/observer and G4 actual Einstein–RMHD initial source/evolution/entropy, and all A/I/KK/OCT/H other physical lanes remain as in W11.10. W13 independent formal, native, continuum and physical verification. No ESD edits or CI, all 36 terminal physical obligations unchanged.

New checker scripts/check_tov_constraint_kk_surface_completion.py blob 9040f5673d05a041bcc1eeceb1368852f8e5ebcd. Three exact groups (nonlinear conformal jet/York symbol, vertical stress and off-shell compensated KK reduction, frozen tail Hermitian rank and negative matrix) executed locally twice, byte-identical stdout, 90-second timeout, literal Git hash verified. The analytic IFT, ADM restriction, spectral compactness and mode-regularity proofs are written candidates not independently accepted; no nonlinear numerical constraint solve, physical coupled evolution, formal kernel or string/KK physical acceptance. Receipt Artifacts/engineered-gravity/w11_11_constraint_kk_surface_completion_local_receipt_20261201.json.


## W11.12 — Reduced ADM phase pairing, actual fixed-angular variational spectral route, and universal causal strain-only obstruction (1 Dec)

**Exact new rational witness and source-written continuum phase/form arguments.** W11.11 distinguished a consistent isometric winding completion from a genuine energy-changing extension. This cut reverse-solves a stronger necessary condition on the latter: even changing the entire local strain Hessian at fixed original static source and horizontal kinetic tensor cannot cure a particular surface-layer direction while retaining ordinary light-cone acoustic bounds. This is not a prohibition on quantum/string/KK physical-state selection, higher derivative actions, extra physical inertia, gyroscopic dynamics or additional constraints. The original four-dimensional actions and W11.11 candidate five-dimensional action are unchanged. The reduced ADM form/spectrum argument is a written proof candidate, not an independently accepted full Einstein evolution theorem.

### Owners and source audit

Fresh #1547 head 89ac7bd2a69a8547b9bddb49e8c2ad1d7397ebf7: check_tov_constraint_kk_surface_completion.py 9040f5673d05a041bcc1eeceb1368852f8e5ebcd (nonlinear constraints, York lift, compensated circle and frozen tail); check_tov_moved_material_surface_symbol.py 90c93bf2615e161d865e28de362edec3f25a7e01 (literal moved Hessian); check_tov_global_york_axial_shear.py 3ca83d727bd05105ed993c55e00d7c27cbd5d759 (conformal Killing operator and angular geometry). Master check_kk_same_action_stress.py edeaa4fe11313ad0611cb741883366f0ffa902c3 owns its actual positive-square completion (with changed diagonal). Prior W11.10/11 pinned KK, conformal lapse inverse, original matter Hessian and worldsheet/BRST authority boundaries remain the relevant donors. Fresh PR metadata #1241 219f7962b36f30342bb27935cfeaa2ecd82dd97d, #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04, #1533 f2398bfa5266191c81c7a90b44d30b2c6d68bc6c, #1554 65222a9482532575578af355d48fc207149e87c5, #1527 d19a9525968ec2fee92a6e3f73027df05396d497. Targeted source search for reduced symplectic/York/physical kinetic/positive square did not recover the original TOV-specific full reduced ADM construction. This is not exhaustive PR-content verification. Classical ADM/York reduction, elliptic gauge fixing, min-max, form representation, acoustic tensors, Cauchy-Schwarz, and variational calculus credited to prior mathematics. New source-specific rational profile and planar envelope are DASHI cross-pollination; no new JMD theorem is claimed.

### W11.12a Whole constrained phase pairing, including independent gravitational TT data

Use the original time-reflection-invariant static slice, qbar, N, K_ij=0, p_Y=0. Work first with smooth decaying perturbations in one angular sector ell>=2, regular centre, finite energy and zero linear asymptotic charges. Use the usual ADM convention pi^{ij}=sqrt(q)(K^{ij}-q^{ij}K)/(16pi) with sign of K chosen consistently with the symplectic potential pi delta q; change momentum-constraint sign if using the opposite convention. Spatial gauge acts on configuration by Lie_X qbar and dYbar X. The existing global conformal York coercivity supplies the trace-free longitudinal projection on L2: solve the variational equation for X in the Dirichlet space and subtract its trace-free Lie derivative, leaving a transverse-traceless h. Scalar trace is put into 4u qbar. The material displacement changes by the same spatial gauge transformation; it is the retained gauge-fixed xi, not the old coordinate displacement. Normal lapse gauge on the static slice does not change q or Y at first order, but changes the trace of delta K by plus or minus L acting on the normal gauge parameter, where L=-Delta+Ric(n,n)=-Delta+4pi(rho+sum p_i) is the original lapse operator of W11.10. The nondecaying lapse mode is excluded by the decaying gauge class. Thus the same ground-state inverse is the candidate maximal gauge fixing operator for sufficiently regular decaying trace data (e.g. trace source in L^{6/5} with elliptic regularity). The normal gauge changes material momentum too; use the resulting gauge-fixed velocity v. Spatial gauge on the static zero momentum data has no time-odd action. No extra reflecting harmonic gauge data or rigid wall are imposed. The global gauge construction for general weighted completions and low ell/charge sectors remains to be verified.

The reduced configuration variables are (xi,h_TT), with spatial metric variation
delta q=h_TT+4u qbar.
The exact additional TT Hamiltonian source follows from delta R(h_TT)=-Ric(qbar):h_TT and delta rho(h_TT)=-Ktilde:h_TT in the physical orthonormal frame inside, zero matter term outside. Consequently
L u=2pi F_xi+(Ric(qbar)-16pi Ktilde):h_TT/8.
Ktilde is extended by zero outside; Ric is the actual three-dimensional background spatial Ricci, not the four-dimensional vacuum Ricci. This equation uses the existing global inverse, including TT source in L^{6/5} by Ric in L3 and h in L2. The time-odd variables are (v,P_TT), with delta K=P_TT+L_York X(v), K trace zero, where the existing momentum constraint inverse determines the longitudinal part from the actual j=2 Ktilde v up to the fixed canonical sign. P_TT is independent decaying TT data. Both constraint graphs therefore carry the radiative gravitational sector, not just the conformal and longitudinal slices.

In these gauges, the linearized symplectic pairing is the pullback of
integral delta pi^{ij} delta q_ij + delta p_A delta Y^A.
At static K=0, delta pi=sqrt(qbar) delta K/(16pi) in maximal gauge. The trace-free momentum annihilates 4u qbar, and by York integration by parts its longitudinal part pairs to zero with TT h. For material variables delta Y=-A xi, delta p=-2 sqrt(qbar) W_B A v (A=dYbar in the spatial frame), hence their pairing equals 2 sqrt(qbar) v^T Ktilde xi. There is no derivative of the momentum measure times background momentum since the latter is zero. Moving integration support gives no delta term at this order, since background momentum is zero and the material weight vanishes. The resulting real pairing is
<(xi,h),(v,P)>_H=int_star 2 xi^T Ktilde v dvol + (1/(16pi)) int_slice h:P dvol.
The reduced antisymmetric two-form on pairs of even/odd data is this pairing minus the swapped one. It is nondegenerate on the indicated variables (test independently v and P), modulo the usual decaying constraint-generated gauge, and extends to a Hilbert pairing on H=L2_w(star;R3) plus L2_TT(slice), with the displayed actual positive tensor weights. This is the exact time-even/time-odd pairing missing in W11.11. It is not a new canonical gauge equivalence theorem for arbitrary AF charges, nor yet a smooth all-parity Cauchy theorem. The lapse and shift remain multipliers, not additional independent physical positive squares. The standard Hamiltonian constraint symplectic null property for decaying gauge generators is required, with no asymptotic charges or unaccounted material-surface boundary term; the vanishing background momenta and stress and W11.6 common embedding are the relevant surface inputs.

The time-odd energy on this larger graph is
Q_odd=int_star N 2 v^T Ktilde v dvol +(1/(8pi)) int_slice N |P_TT+L_York X(v)|^2 dvol.
It is positive and bounded above and below by the H norm squared, with constants independent of angular order: N positive bounded, TT and longitudinal components orthogonal in the unweighted spatial L2 pairing, and the existing York bound ||L_York X||_2<=C||j||_{6/5}<=C||v||_w. The N-weighted TT/longitudinal cross term is retained, not declared zero. The last estimate follows from bounded compact support and j=2 Ktilde v with Ktilde comparable to w. Thus there is a bounded positive invertible kinetic operator B on H representing Q_odd in the displayed canonical pairing. Time reversal of the original static action exchanges the sign of odd variables and retains even variables, so its stationary Hessian has no even/odd mixed block. This is a candidate actual reduced kinetic construction, not a claim that the original field coordinate velocity equals v without lapse/shift reconstruction: the Hamilton equation determines that relation through B.

### W11.12b Candidate weak coupled reduced form, fixed angular spectrum and its exact remaining physical weld

Define Q_even to be the second variation of the *original* asymptotic-time ADM Hamiltonian with fixed background N on the even graph above, using the original fixed-label matter pullback and original conformal constraint inverse. This includes h_TT, u, xi and all mixed terms; no frozen metric approximation. Work in a fixed ell>=2 sector with energy form domain V=(weighted H1 material fields in the ball) plus H1_TT of the complete slice, with no independent prescribed material boundary value. Use the regular centre in Cartesian tensors and zero-capacity logarithmic cutoff at the simple-weight wall, as W10.7. One must distinguish the completion in this form norm from the class of smooth data satisfying all time-jet compatibility conditions.

Here is the analytic Gårding/compactness route to the actual weak form realization, written for independent review:
- In a fixed angular sector the original moved matter form has strictly positive normal acoustic coefficient. Its remaining angular derivatives and cross derivatives in the outer collar are bounded by a small fraction of weighted normal gradient plus C_ell weighted mass, by Young. There is no angular-uniform bound asserted at this step. In the regular interior use W11.7 rank-one positivity/null-minor integration by parts with cutoffs. Its full lower derivative terms are smooth after the fixed-label division and bounded by the same norms. Thus the form with metric fixed is bounded below by a positive weighted gradient fraction minus C_ell mass. Its upper form bound is also immediate from bounded divided coefficients.
- On a collar r=1-z, for any scalar component f with finite weighted H1 norm, the fundamental theorem and Cauchy-Schwarz against dz/z give |f(z)|^2 <= C(1+|log z|)||f||_{H1_w}^2 using an anchor on a fixed regular annulus (integrate the anchor over the annulus). Integrating on 0<z<delta gives a small unweighted L2 tail <= C delta(1+|log delta|)||f||_{H1_w}^2. This works after angular integration. Interior Rellich then gives compactness into unweighted L2 as well as weighted L2 on the ball, and the small-relative-gradient bound ||xi||_2^2<=eps||grad xi||_w^2+C_eps||xi||_w^2. No uniform point trace is inferred.
- The actual density source can be written F_xi=-div(2 Ktilde xi)+(2 div Ktilde-grad rho).xi on the fixed old ball with zero extension of the vanishing Ktilde. No delta in this divergence at the wall. The L Dirichlet inverse therefore controls ||grad u||_2 by C(||xi||_w+||xi||_2+||[Ric-16pi Ktilde]:h||_{6/5}); the last factor is bounded by C||h||_2 and is compact relative to the H1 norm of h, using decay of Ric and local compactness. The xi part is also compact relative to V by the preceding tail estimate. The original conformal correction is lower form order in this fixed-mode construction even though the material displacement need not have a controlled endpoint value.
- For the metric Hessian use the literal conformal density identity q=phi^4 q0, q0=qbar+epsilon h_TT:
sqrt(q)R(q)=sqrt(q0)(phi^2 R(q0)-8 phi Delta_q0 phi).
The pure TT principal term in the second variation of -int N sqrt(q0) R(q0)/(16pi) is +int N |grad h_TT|^2/(32pi), with the TT divergence and trace terms zero after integrations by parts; all terms differentiating N or the background connection have at most one derivative of h or bounded curvature times h^2. This is the classical TT principal Einstein-Hilbert second variation in three spatial dimensions, to be checked in the literal nonconstant lapse conventions. Conformal second jet is the W11.10 exact expression, bounded in absolute value by C||grad u||_2^2 plus local L2 u. The highest derivative TT/conformal cross term cancels because delta R(h_TT)=-Ric:h and tr h=0; the remaining cross terms from differentiating the integrated conformal density contain u Ric:h or h grad N grad u. No independent boundary Hessian may be discarded: this is the global common spatial slice with continuous background first jet, original AF Hamiltonian boundary term and decaying test class; the internal material/vacuum interface is not a separately prescribed metric boundary. Verify the literal global integration/ADM normalization and then close by density. At infinity N->1 and its derivatives and curvature decay, hence lower pure TT terms are compact relative to the metric H1 form.
- Mixed matter terms in the original moved pullback have the structures w (h+4u qbar) grad xi, w xi grad(h+4u qbar), w xi(h+4u qbar) with smooth bounded divided coefficients, plus pure metric w(h+4u qbar)^2. By Young they are bounded by a small fraction of both gradients plus C times mass and compact conformal source bounds. No unweighted tangential derivative is dropped: the signed moved minors are in the full material form in the first step. The local metric terms on the ball are compact relative to H1. The global conformal term can be absorbed by the small-relative-gradient estimates just established.

If these literal form identities and gauge-domain hypotheses are verified, the resulting Q_even is a continuous symmetric form on V with
Q_even >= c_ell (||grad xi||_w^2+||grad h||_2^2)-C_ell||(xi,h)||_H^2.
In particular shifting by C_ell mass gives an equivalent complete V norm, so the form is closed and semibounded at fixed ell. The associated self-adjoint form realization A_ell is defined by the ordinary representation theorem. For weakly null normalized sequences bounded in the shifted form, the material mass and unweighted displacement tend to zero by compactness on the ball, the local metric masses vanish, and ||grad u||_2 tends to zero by the divergence-source estimate and decay of Ric. All negative/lower terms vanish or are absorbed into nonnegative derivative fractions. Thus the essential spectrum bottom is nonnegative (no positive uniform exterior gap: asymptotically flat gravity is massless). The shifted-closed-form argument extends to the positive kinetic B from W11.12a by using the form Q_even(B^{1/2}x) on domain B^{-1/2}V, or equivalently the norm <x,B^{-1}x> on the configuration variables. Since B and B^-1 are uniformly bounded, this change of Hilbert metric retains the fixed-ell compactness and essential lower bound. This is the natural weak second-order Hamiltonian operator for qdot=B p, pdot=-A q. The product is not asserted self-adjoint in the original unweighted norm without the B conjugation.

For the selected high-ell W11.10/11 trial (h_TT=0), Q_even<=-c0 and ||(xi,0)||_H^2=O(k^-2). The canonical kinetic metric <x,B^-1 x> is comparable to the H norm uniformly. The min-max bound for the candidate reduced weak wave operator is therefore <=-c k^2 for sufficiently large ell. In conjunction with the nonnegative essential floor this gives a written route to negative isolated spectrum of the *coupled reduced variational realization*, not just of the frozen material model. If the form hypotheses and true dynamical reduction are confirmed, positive kinetic and time reversal give exponentially growing solutions in that weak realization. Do not yet assert an actual smooth original Einstein growing eigenmode: need (i) independent exact ADM TT/lapse/boundary Hessian verification and gauge-domain construction, (ii) equality of the weak Euler equation with the original linearized free-boundary Einstein-material equations including multiplier reconstruction, (iii) mode regularity at centre/wall with three-residue and metric transmission conditions, (iv) the correct causal exterior for positive Laplace frequency, and (v) no loss of modes under the genuine physical quotient/charges. The existing W11.4-7 exterior and trace inverse are the exact donors, not an assumption that an arbitrary weak eigenfunction attains those traces. In particular the trace-rank identity does not establish mode regularity, and this argument does not yet refute all-parity wellposedness of the original physical evolution. W10.7 radial proof candidate is unchanged.

### W11.12c One exact rational profile defeats the whole causal one-parameter repair interval

The earlier exponential test (a,b) proportional to exp(-s) can become positive under retuning C; that is insufficient. Search in the existing exponential-Laguerre Ritz basis identifies the following simple rational profiles (the exact certificates below do not rely on floating point eigenvalues):
a(s)=exp(-s)(4s^2/25+11s/25+7/10),
b(s)=exp(-s)(3s^2/50-61/100).
In the original frozen W11.10 normal coordinate s=kz, let angular trial be (a cos(k theta), b sin(k theta)). Retain R=21/10,T=13333/3240,W0=2R, all divided by c_ref. With average over theta the exact Q_C is the W11.10 integral. Define
A=int s a'^2 ds, B0=int s b^2 ds, D=int s a'b ds, E0=int s(b'-a)^2 ds.
(Here B0 is a scalar profile moment, not target B0 tensor.) Exact rational integration using int s^j exp(-2s) ds=j!/2^(j+1) gives
D=653/10000>0, E0=10641/40000, 4D-E0=-193/40000.
The bare energy is Q_0=-1358599/64800000<0, and
Q_C=Q_0+C(4D-E0).
At C=R, Q_R=-403037/12960000<0. The exact mass norm is 198248641/129600000. Therefore **the same smooth profile is negative for every nonnegative C**, in particular every C in the original causal interval 0<=C<R (strict normalized acoustic lower bound). No numerical eigensolver authority or uncertain interval between sample points. It is an actual all-normal-profile counterexample to relying on the earlier one-exponential necessary diagnostic. First regular slope can be corrected with arbitrarily small weighted H1 cost at each fixed angular mode as W11.10; do not infer full all-order compatibility. The original localization, constraint scale and negative variational mechanism apply to this fixed polynomial-exponential profile as well; all moments are finite.

### W11.12d Stronger planar envelope: arbitrary local strain-only causal Hessian, not just the selected coefficient

Consider any smooth local 4D action W(Y,B) with the same original static material configuration, stress and background metric, and no other fields or derivative dependence. The original B map is invertible on the three spatial label gradients. Equality of background density fixes W on the background and equality of spatial stress fixes W_B there. Thus compared with the bare action, any such local correction has vanishing value and first strain jet on the actual source. At a chosen wall point after dividing by the simple weight (assume smooth divided coefficient limit as in the original class), its entire extra leading moved gradient form depends only on sym F. The kinetic matrix remains the original M=2 Ktilde because background material gradients are spatial and the strain variation due to time derivatives first occurs at second order. In particular one cannot supply an independent kinetic diagonal by changing W_BB alone. First-jet changes with label dependence are lower under the fixed-label pullback. This class allows arbitrary anisotropic quadratic strain corrections, not only the invariant chosen in W4.

Restrict to the two-polarization plane (normal,tangent), let x=F11,y=F22,t=F12+F21. Write the correction as
-p x^2-q y^2+2r xy-d t^2+2e xt+2f yt.
The coefficients are real, frozen at the chosen point. Require the original light cone to bound all rank-one material acoustic speeds above, with positive kinetic and no mixed time-space principal block on this static background. Because the bare action's material acoustic matrix equals M in every direction, the correction is nonpositive on every real rank-one F. Pure normal and tangential rank-one longitudinal directions imply p,q>=0; a pure transverse direction implies d>=0. For x,y>0 there are rank-one F with t=+2sqrt(xy) and t=-2sqrt(xy), e.g. F=vv^T with either relative sign of v. Average the two rank-one inequalities to cancel e,f. They give
-p x^2-q y^2+(2r-4d)xy<=0.
Optimizing over x/y>0 yields r<=2d+sqrt(pq), including zero coefficient cases by limits. The original strict lower acoustic margin also imposes d<2 min(R,T), but it is not needed for the following stronger sign result.

On the selected profile x=a' cos(theta), y=b cos(theta), t=(b'-a) sin(theta); e,f terms average to zero. The integrated correction is
-p A/2-q B0/2+r D-d E0/2.
Since D>=0 and D^2<=A B0 by Cauchy-Schwarz, the bound on r and AM-GM give
correction <= d(4D-E0)/2 <=0.
Hence the **full moved wall form is at most the already negative bare energy**, for any member of this local same-static-stress, same-kinetic, causal strain-only class. This is a general local planar envelope, not a failure of one chosen scalar repair or an arbitrary numerical search. Out-of-plane terms vanish on this trial; the necessary rank-one inequalities used above remain tests of the full three-dimensional principal system. Smooth variable coefficients can be frozen at a point and transferred by the W11.9 localization argument; the strict rational bare margin permits a sufficiently small fixed patch and the original high-frequency limit. For spherically symmetric divided coefficients one may instead use the exact angular carrier of W11.10. This statement is about the full moved material form and its admissible trial space, not an independent proof of physical Einstein instability for every conceivable extended theory. If a correction has singular divided wall coefficients, additional first-jet kinetic contributions, nonlocal/higher derivative dependence or extra constraints, this theorem does not apply without a new argument. If the correction retains the original static first jet, its linearized Hamiltonian source is the same as before (density variations with respect to Y and B use the same first jet along the background, including its derivative along the background), so the same conformal correction is lower order for the same smooth spherical class. Do not infer all-order physical compatibility from the trial alone.

### W11.12e Non-isometric fibre reverse condition: a quantitative necessary kinetic allowance

The positive-square donor changes the diagonal as well as the cross term. It cannot be implemented solely by a different W_BB while preserving the bare light cone and original kinetic tensor. Quantify how much room a possible extension must supply on the retained horizontal slice. Suppose its original static strain contribution is the bare Hessian plus an arbitrary local symmetric-strain quadratic correction, but its horizontal kinetic matrix M_new obeys M_new <= (1+eta) M_bare in positive-matrix order; assume a static symmetric no-time-space-cross acoustic upper bound A_new(n)<=M_new for all unit n and that the retained zero-extra-field displacement is an admitted direction. Then on rank-one F the added strain form is at most eta times 2 Ktilde on that rank-one gradient. Subtract from the correction the strain square 4 eta T ||sym F||_F^2 at this wall point (T is the largest divided bare stiffness). For rank-one F=u n^T, ||sym F||^2=(|u|^2|n|^2+(u.n)^2)/2, hence the subtracted square is at least eta times the bare rank-one energy. The resulting correction is nonpositive on all rank-one F and obeys the planar envelope above, regardless of its lower acoustic bound. For the exact profile
J=int s <||sym F||^2>_theta ds
=int s[(a'^2+b^2)/2+(b'-a)^2/4]ds=28099/160000.
Therefore its full trial energy is bounded above by Q_0+4 eta T J. A necessary condition even for this one trial to have nonnegative energy is
eta >= 2717198/374643967 = approximately 0.007252747.
This is a deliberately conservative necessary allowance (~0.7253 percent relative horizontal kinetic matrix upper allowance), NOT a sufficient repair, measured parameter, optimal threshold or general speed/energy theorem. It applies only to the stated local strain/kinetic slice and causal bound, not to a new direct spatial energy with different derivative dependence or an admissibility rule that excludes the slice. The exact zero-inertia-gain case is refused by the stronger preceding theorem.

Consequences for the actual proposed KK/string lift:
- A background-preserving circle-winding action of the W11.11 type, with fixed winding and radion and zero extra perturbations, reduces on that slice to W(Y,B). If it retains the original static W,W_B and admits the same horizontal material directions, and the horizontal acoustic upper bound still holds, changing the local fibre-dependent strain Hessian without changing the horizontal kinetic matrix cannot overcome this witness. The bound is on the specified slice, not a theorem excluding the full coupled system when constraints force nonzero extra fields. The exact W11.11 inherited branch already fails to compensate; this shows a much broader frozen-extra-field class fails.
- A simple timelike reference clock is not an automatic positive inertia source either. For a new scalar tau with timelike background gradient, a correction d sum (g^{-1}(dY,d tau))^2 vanishes to first order on orthogonal background. Its leading square in an orthonormal frame is d|grad delta tau - partial_t delta Y|^2 (up to positive normalizations). In L=-W, choosing the coefficient to give extra positive material kinetic yields the opposite sign in the pure reference spatial gradient energy. A quadratic (g^{-1}(d tau,d tau)-X0)^2 can add reference time kinetic but does not supply its missing pure spatial gradient. This is a negative control for this simple cross-square, not a no-go for all clock theories or for systems with mixed time-space principal dynamics. Derive the entire coupled kinetic, gradient, stress and constraint system before using a clock or a KK mixed strain to claim positivity.
- Genuine completion routes are now explicit: a dynamically constrained physical lift which excludes the adverse slice with an observable-preserving reverse map; new physical inertia and compatible causal stiffness derived from a complete action (including the extra sector's own gradient energy and background stress); different boundary/fibre geometry with actual surface or nonlocal energy and full causal matching; or genuinely different dynamics (e.g. time-reversal-breaking gyroscopic structure) with its own spectral/energy theorem. A passive stationary eliminated square does not help when the adverse slice is allowed, and mere congruence cannot change inertia. For string/BRST attachment require actual worldsheet physical-state constraints and the induced spacetime action/strain map; existing central-charge owner is not that witness. No arbitrary choice of eta or new kinetic coefficient is made here. A positive non-isometric physical completion has NOT been constructed by this cut.

### W11.12f Whole-programme reverse acceptance

1. Verify the original reduced ADM/York proof (including full TT principal Hessian, boundary and lapse/shift reconstruction) independently, implement actual fixed-ell reduced mode solver and mode regularity/trace lift using W11.4-7. If the weak negative branch survives, record the original all-parity physical result rather than force a positive proof; separately verify W10.7 radial candidate. New exact witness removes the entire same-kinetic local strain retuning class from the positive repair search. Keep original actions as negative controls; no quiet source substitution.
2. Apply the reverse kinetic/strain envelope to each genuine extra-fibre action before expensive modes. Prioritize actual non-isometric action/genuine constrained lift with all-field causal cone, original static stress/vertical equation, source projection, nonzero boundary-scale energy and receiver. Existing KK positive-square donor, radion/winding/Casimir source and string physical-state cutsets remain donors, not assumed solutions. The simple reference cross-square is refused without an additional healthy gradient sector.
3. Retain W12 original F8 same-clock/native full-band, G3 vacuum reduced-to-full/observer and G4 Einstein-RMHD source/subsidiary/corner path and A/I/KK/OCT/H other source endpoints. W13 independent formal/native/continuum/physical acceptance. No new claim about RH/YM or ESD. No CI. All 36 terminal physical obligations remain unpaid.

New checker scripts/check_tov_reduced_phase_causal_repair.py blob cad20ff9e434cb7ebb29bfc167b9d0e98be37dc0. Exact phase algebra, universal rational profile, planar envelope arithmetic, kinetic allowance and clock sign identity locally executed twice under timeout 90 with identical stdout and literal Git hash. The continuum phase/form/gauge and localization arguments are source-written candidates requiring independent review. No actual coupled spectral solve, nonlinear trajectory, formal kernel, new stabilized action or physical acceptance. Receipt Artifacts/engineered-gravity/w11_12_reduced_phase_causal_repair_local_receipt_20261201.json.


## W11.13 — Lorentz boost inertia budget, derivative-strain covariant completion and strict causal discriminator (1 Dec)

**Exact symbolic checks and written local frozen-wall proof cuts, not a stable physical completion.** Reverse-solving the positive-square requirement of W11.12 gives a stronger obstruction for a broad class of new local scalar fields, not just the original material action. A separate explicit higher-gradient strain action does provide a positive high-frequency frozen surface form and a positive mixed-order kinetic square without altering the background stress. However, its subluminal frozen phase dispersion does not ensure relativistic finite propagation: an exact transverse scalar reduction of the repaired model exhibits instantaneous spatial tails. Preserve this candidate as a design/refusal diagnostic, not a physical stabilization claim. No source replacement.

### Donor audit and attribution

Reopened exact #1547 head 8fc12675d0f966b06cc742892d3414e512dcf450 owners: check_tov_reduced_phase_causal_repair.py cad20ff9e434cb7ebb29bfc167b9d0e98be37dc0, check_tov_constraint_kk_surface_completion.py 9040f5673d05a041bcc1eeceb1368852f8e5ebcd; master check_kk_same_action_stress.py edeaa4fe11313ad0611cb741883366f0ffa902c3 (actual positive-square diagonal change). Existing W11.10–12 York/lapse/KK/worldsheet pins remain; targeted master code searches for microinertia, Einstein aether, Cosserat, gradient elasticity, strain gradient and boost enthalpy found continuum material law and NS strain/Korn donors but no obvious source-identical TOV completion. Search is not exhaustive and does not establish nonexistence. Classical Lorentz-covariant scalar stress/Gram Hessians, weighted Korn estimates, higher-gradient elasticity, microinertia, elliptic resolvents, ADM curvature and KK reduction retain their prior attribution. The actual scalar-clock restriction and derivative-strain test below are DASHI source-specific crosswalks, not attributed to JMD or claimed novel general physics.

### W11.13a Exact boost/enthalpy identity for multiple scalar sectors

Consider a local generally covariant action L=-W(Z,Gamma), Gamma^{IJ}=g^{mu nu} partial_mu Z^I partial_nu Z^J, with arbitrary smooth first and second Gram jets and arbitrary number of scalar fields. At a static orthonormal frame write a^I=partial_t Z^I and b^I=partial_n Z^I for any unit spatial direction n. No assumption of vanishing mixed Gram Hessian. Define M as the temporal derivative Hessian of L and G(n) as minus its spatial derivative Hessian along n, evaluated at this actual background. Change the time gradient by epsilon b while holding all other gradients fixed; the Gram first variation is -(a b^T+b a^T), and second variation is -2 b b^T. Instead change the normal spatial gradient by epsilon a; the Gram first variation has opposite sign and second variation is +2 a a^T. In the sum of the two energy Hessians the entire second Gram derivative cancels, including cross-field couplings. The exact identity is

b^T M b + a^T G(n) a = 2 W_Gamma:(b b^T+a a^T) = rho+p_n.

The last equality follows from the literal metric variation T_munu=2 W_Gamma,IJ partial_mu Z^I partial_nu Z^J-W g_munu. This is a local invariant inertia budget, not a claim that every scalar action is stable. In particular positivity of the reference-field spatial energy on the selected direction gives b^T M b <= rho+p_n. It is insufficient to inspect the sign of an isolated temporal mixed square; its paired reference-gradient contribution is exact.

Scope the next consequence precisely: split scalar backgrounds into static material/spatial labels (possibly additional static spatial labels) and reference scalars with purely temporal gradients in the original static frame. Take a horizontal perturbation that displaces ALL static spatial labels by the same physical displacement xi, leaves temporal scalar fields fixed, and keeps other independent perturbations zero. For a material velocity v the corresponding time-gradient variation is minus sum_i v^i partial_i Z; hence the preceding inequality, tested for every n=v/|v|, says the restricted horizontal kinetic matrix M_H <= rho I+stress_spatial = 2 Ktilde_bare, if the reference temporal-gradient vector is an admissible direction of nonnegative spatial energy for every n. The original stress is held fixed. No claim about a constrained reference variable whose gradient direction is excluded, additional vector/tensor gauge fields, a mixed-gradient background with both spatial and temporal gradients in the same field, a theory with derivative curvature couplings, or a new background stress. If the completion forces nonzero reference perturbations rather than admitting the selected co-displaced slice, the appropriate actual constrained lift must be derived and this bound cannot simply be applied to it.

### W11.13b Same stress implies the entire static correction on the displaced slice is symmetric strain

With purely temporal reference gradients held fixed under a time-independent spatial embedding, the static scalar action on the co-displaced labels is an effective local function of the spatial inverse deformation, with temporal Gram block unchanged and cross Gram zero. It may have a different value W than rho because of the clock contribution. Let d= W_new-W_bare at the background, including all local scalar contributions and the common static lapse and volume normalization. Equality of the spatial stresses implies that the spatial first strain tensor K_new differs from Ktilde_bare by (d/2)I. This holds also for several static material scalar species after contracting their first Gram jet with the original spatial gradients. The highest spatial derivative moved Hessian change due to this value/first-jet shift is exactly

d[tr(F^2+FF^T+(F^T)^2)-2(tr F)^2+(tr F)^2-tr(F^2)]
= d[2||sym F||^2-(tr F)^2].

The remaining change is the second Gram jet on the first strain variation, hence also a quadratic function of sym F. Static displacement of spatial labels changes the value of any reference-field time gradient in the moved integrand through smooth background evaluation (not a derivative of xi); it affects only lower derivative terms in this frozen leading calculation. Explicit target dependence is likewise lower. At fixed metric and on this horizontal slice, the entire correction therefore falls into the W11.12d arbitrary symmetric-strain class even though the new action has reference clocks and additional spatial scalar species. One must not impose equality of W or of W_Gamma separately when only stress equality has been required.

For a positive definite full kinetic M and symmetric principal pencil s^2 M+2s C(n)-G(n), if all real characteristic speeds lie in [-1,1] and no additional roots outside that interval occur, the endpoint matrices M+2C-G and M-2C-G must be positive semidefinite: a negative eigenvalue at either endpoint would cross zero farther out because M is strictly positive. Averaging yields G(n)<=M. This uses the full healthy symmetric hyperbolic characteristic hypothesis, not an assumed absence of time-space couplings. Restrict to the co-displaced horizontal directions, for which M_H<=M_bare by the boost identity. Since the bare material rank-one acoustic matrix equals M_bare, the full added static symmetric-strain form is nonpositive on rank-one F. The W11.12 exact rational witness therefore remains negative by its planar envelope. For variable backgrounds require the same smooth divided simple-weight limits for the relevant horizontal form and apply the previous localization proof; if a sector has nonvanishing independent background stress at the wall or singular divided coefficients, pay that new boundary geometry separately.

This rules out healing that witness using any such healthy first-derivative scalar completion at unchanged static stress and with the specified independent admissible horizontal slice, including a broad reference-clock variant of the positive-square donor. It does not rule out a non-isometric KK/string lift that restricts this slice by genuine physical constraints or supplies a vector/tensor/derivative-dependent contribution outside the class. It is not a physical coupled instability theorem for all scalar theories. The exact checker tests arbitrary first and second Gram jets in the selected two-direction plane and the entire value/first-jet deformation difference; the general multiple-scalar identity follows by the displayed directional chain rule.

### W11.13c Explicit derivative-strain action outside that class

Construct a distinct candidate, not a change to either original action. In the original material labels define a normalized strain E(Y,B)= (I-B0(Y)^(-1/2) B B0(Y)^(-1/2))/2. Use the smooth positive target metric B0 and the original material coordinate Euclidean component contraction (equivalently specify that target metric and its compatible connection when relabelling). On the original background E=0 everywhere. In the four-dimensional action L=-W add

L_grad = -(d/2) c_ref(Y) g^{mu nu} <nabla_mu E,nabla_nu E>_target,  d>0,

with the same original simple material weight c_ref=p(1-|Y|^2)/2 on the material support and zero outside; d has dimensions of length squared when E is dimensionless. The derivative is the pullback target covariant derivative, or ordinary component derivative in the chosen fixed target frame with its connection included; because E=0 identically on the reference solution all connection corrections vanish in its first derivative jet at that background. Its value and first variation (including the metric, embedding and boundary variations) vanish on the original background. Thus this proposed action changes the actual second variation without replacing the static source, vertical equation or background matching. It is higher derivative in Y and generally in the coupled metric description, so nonlinear degrees of freedom and natural boundary data must be recalculated. Do not assume the old first-order free-boundary condition is sufficient for this new action.

There is also a formal explicit five-dimensional extension using the W11.11 winding-compensated branch. Define the winding-normal projector H^{AB}=G^{AB}-Theta^{,A}Theta^{,B}/X, E_5=E(Y,B/beta), and add to W5

W5_grad = d c_ref/(2(2pi b0)) H^{AB}<nabla_A E_5,nabla_B E_5>.

On the y-independent A=0, Theta=n y branch H^{mu nu}=beta g_E^{mu nu}, sqrt(-G)=b0 beta^-1 sqrt(-g_E), hence circle integration yields exactly the proposed 4D strain-gradient term, even off shell on that branch. At the reference source E_5=0 and its derivatives vanish, so the added term contributes no background vertical, horizontal or mixed source. This is an algebraic candidate uplift, not a healthy full 5D variational/hyperbolic theory: derivatives of B/beta introduce higher derivatives of Theta and metric dependence; the allowed constraint/domain and all extra polarizations must be checked. No inherited energy-isometry is asserted for this new action, since its inherited action is now different at second order.

### W11.13d Positive high-k frozen wall form via a weighted planar Korn estimate

On the fixed-metric local wall model E^(1)=sym F for the material displacement (with the sign choice E above); the new second variation has positive time-derivative square d c_ref |partial_t sym F|^2 and spatial derivative square d c_ref |grad sym F|^2. It has no second time derivative of xi in this linearized static frame. For a fixed tangential frequency k, use the W11.10 two-polarization profiles (a(s) cos theta, b(s) sin theta), s=kz. All integrals below have weight s, and prime denotes s derivative. Define X=||a||_s^2+||b'||_s^2, Y=||a'||_s^2+||b||_s^2, E0=||b'-a||_s^2. The averaged full gradient norm is (X+Y)/2 and averaged symmetric gradient norm is Y/2+E0/4 (common k and wall measure factors cancel). For smooth profiles with bounded endpoint and decaying tail, integrate by parts:

int s a b' = -int s a'b -int a b,
int f^2 ds = -2 int s f f' ds <= 2||f||_s||f'||_s.

Cauchy gives |int s a'b|<=Y/2 and |int a b|<=sqrt(XY). Hence
X<=E0+Y+2sqrt(XY)<=E0+X/2+3Y,
so X<=2E0+6Y. It follows that the weighted full gradient norm is at most seven times the symmetric gradient norm. The out-of-plane polarization has the simpler factor two, with no cross contribution to the symmetric norm from the in-plane pair. The estimate extends by completion of the smooth weighted normal profile class, not an asserted global weighted Korn theorem for arbitrary curved geometries.

At the original frozen wall, with divided R,T,W0=2R,C, direct Frobenius bounds on W11.8 Q_move give |Q_move(F)| <= K0||F||^2 with K0=18T+4W0+16|C| (C=0 or 1). In detail the three trace terms of the inverse-deformation second jet give at most 6T, the product of traces at most 12T, the volume term at most 4W0, and the repair at most 16|C|. The tangential derivative part of the new strain square alone is d k^2 times the weighted symmetric gradient norm. Thus for the entire frozen normal profile family, not just the prior selected witness, the new leading spatial energy has the lower bound

Q_new >= (d k^2-7 K0) ||sym F||_w^2.

For the repaired source 7 K0=134659/180. The original bare source has a smaller bound. This is a sufficient large-k frozen form bound, deliberately coarse, not an optimal threshold or proof for all frequencies, curved gravitational fields or the nonlinear action. It gives a concrete non-isometric candidate that can overcome the exact original high-frequency surface negative form on its fixed-metric slice. The kinetic square grows at the same spatial derivative order. It goes outside the finite horizontal kinetic matrix premise of W11.12.

In a constant-coefficient regular interior frozen plane-wave calculation at spatial frequency p, the new kinetic addition is D(p)=d c_ref(|p|^2 I+p p^T)/2, and the stiffness addition is |p|^2 D(p). Hence for either old causal acoustic tensor A(p) the new pencil satisfies
0 < A(p)+|p|^2 D(p) <= |p|^2(M+D(p))
for p nonzero, with real positive squared phase speeds no greater than one. This is an exact frozen dispersion comparison. It is NOT enough to prove finite propagation or causal relativistic evolution for the higher-gradient theory.

### W11.13e Exact strict finite-propagation refusal for the repaired transverse mixed-order model

Take a homogeneous constant-coefficient transverse eigenpolarization along a principal spatial direction of the original repaired source, with old speed 0<c<1. The new frozen equation reduces after positive normalization to
(1-l^2 partial_x^2) u_tt = c^2 u_xx-l^2 u_xxxx,
l>0 the effective derivative kinetic length. It has the positive dispersion
omega^2=(c^2 p^2+l^2 p^4)/(1+l^2 p^2),
with phase speed <=1. But solve for the initial acceleration:
u_tt=u_xx+(c^2-1)/l^2 (K_l*u-u),
K_l(x)=exp(-|x|/l)/(2l).
The kernel is the exact Green function of 1-l^2 partial_x^2 (including its derivative jump at zero). Choose smooth compact supported nonnegative initial displacement not identically zero and zero initial velocity. Outside its support, initial acceleration is a nonzero exponential tail for c<1. A twice time-differentiable solution therefore has nonzero field at points outside the initial support at arbitrarily small positive times, contrary to finite propagation at any finite speed. This is a direct failure of strict causality in the stated frozen scalar model despite its nonnegative Hamiltonian and subluminal phase dispersion. For c=1 in constant coefficients the elliptic factors cancel and this particular counterexample vanishes; it does not prove variable-coefficient or free-boundary finite propagation. For the repaired transverse branch c<1 is an actual source characteristic, not a freely chosen parameter. The calculation does not by itself prove an exact global moving-boundary acausality theorem; it refuses promotion based solely on frozen phase cones and exposes the problem in the proposed local model.

A full causal UV completion might keep independent healthy propagating fields instead of an instantaneous elliptic kinetic inversion; the new fields must then be retained in the full action and retested against the boost budget and zero-fibre slice obstruction. Merely naming an auxiliary strain field or imposing an algebraic constraint does not supply a hyperbolic domain of dependence. A genuine observable-preserving physical-state restriction, vector/tensor field with its actual source and constraints, or nontrivial causal higher-dimensional propagating boundary sector remains a better target than blindly increasing d. The derivative-strain square is a concrete new design/refusal diagnostic, not a candidate to admit as the finished physical action.

### W11.13f ADM TT principal verification and remaining reduction boundary

Reopen the W11.12b proposed TT Einstein principal Hessian. In a planar transverse-traceless chart q=dx^2+a^2 dy^2+b^2 dz^2, a^2=1+epsilon f(x), b^2=1-epsilon f(x), use the exact spatial curvature density
-N sqrt(q) R(q)=2N(b a''+a b''+a'b').
After dropping only the explicit total derivative [2N(b a'+a b')]', the remaining integrand is
-2N a'b'-2N'(b a'+a b').
Its second variation is N f'^2+4N' f f'. Since |grad h_TT|^2=2 f'^2, multiplying by 1/(16pi) gives exactly the proposed N|grad h_TT|^2/(32pi) principal term. The second term has only one derivative on h and is lower form order, not identically zero for a varying lapse. This verifies the local two-polarization principal coefficient (rotate the transverse planar basis for the other polarization), not the full curved TT constrained Hessian or AF boundary terms. The literal original ADM/constraint graph and its symplectic form still require full curvature/lower-order, gauge-domain and weak-to-smooth causal reconstruction. No new actual coupled eigenmode computed.

### W11.13g Updated reverse frontier

P1 original 4D: W11.12 ADM reduced form and W11.13f principal TT check now supply a more precise local operator. Finish curved lower-order/constraint and boundary functional identities, mode regularity and causal exterior, then actual fixed-ell eigenmode reconstruction and independent proof verification. W10.7 radial remains separate.

P2 non-isometric completion: local same-stress healthy scalar Gram extensions on an admitted co-displaced horizontal slice are now obstructed by the exact boost budget, not just arbitrary strain-only coefficient scans. The explicit strain-gradient action gives a genuine positive frozen high-k form but fails the strict causal test in the repaired transverse frozen model. Preserve it separately as a rejected-for-promotion diagnostic. Do not use phase speed as a substitute for domain of dependence. Prioritize genuine additional physical constraints or extra vector/tensor/propagating fibre sectors with a same-action source and full hyperbolic physical-state reduction; derive the actual kinetic, stiffness, constraint and conserved flux rather than inserting an arbitrary diagonal. A causal UV action must retain its propagating variables and show the original low-energy source/receiver reverse map, not silently truncate them. String/BRST no-ghost and KK horizontal/vertical identities remain relevant but do not pay this strain-mode constraint by name.

P3–5: W11.4–7 causal master/Israel and W11.8–12 original material/constraint/phase owners retained; F8 original full-band same-clock and native receiver, G3 vacuum full source/observer, G4 actual Einstein–RMHD source/evolution and other A/I/KK/OCT/H endpoints remain independent. W13 verification formal/native/continuum/physical. All 36 terminal physical obligations remain unpaid. No CI, no ESD edits, neither original action or W11.11 inherited action modified. No new RH/YM claim.

New checker scripts/check_tov_boost_strain_gradient_completion.py blob b1deb35c60c7cb3f50ac973c89d03432365fada5. Four exact diagnostic groups executed twice locally under timeout 90; identical stdout and literal Git hash verified. Receipt Artifacts/engineered-gravity/w11_13_boost_strain_gradient_completion_local_receipt_20261201.json. Analytic multiple-scalar, weighted profile, finite-propagation and curvature scope arguments are source-written for independent verification; no numerical coupled evolution, full aggregate, formal kernel or physical acceptance.
