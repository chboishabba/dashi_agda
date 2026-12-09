

### 28 November — original F8 first-order H7 reverse construction, normal-graph caps and ACTUAL three-grid negative receipt

This tranche replaces the earlier statement that seven independent first-order H temporal derivative bounds are the one missing producer. They are *not* mathematically independent. On the actual original Gaussian-normal F8 wall a=sinh(asinh(t)-n), N=cosh(asinh(t)-n)/sqrt(1+t²), define A=a³/N, B=Na³, C=Na k², D=B_n. Exactly on n=0: A=B=t³, C=tk² and D=-t⁴/sqrt(1+t²)-3t²sqrt(1+t²). From the ORIGINAL characteristic solver boundary R-L=-12 c(k)bump(t), V=(R-L)/2=h_n=-6 Pi, including every t derivative. The original bulk linear TT scalar equation is Lh=-∂t(Ah_t)+∂n(Bh_n)-Ch. No new Gaussian-normal physics postulated.

New scripts/check_f8_characteristic_jet_reverse.py commit 5bd723856260e7258e74bdddf71877d92031a098 (blob 735e3f95f0e9bb48c6b1d08667fd6b633e5f4b90) supplies a complete OFF-SHELL recursive H2..H7 from H0,H1, first-normal N1_0..N1_5=-6Pi_0..Pi_5 plus signed first-Israel defect e_j when present, second-normal N2_0..N2_5, and true PDE residual F0..F5=d_t^j Lh. The recurrence retains all coefficient time derivatives and no k division. An independent manufactured bivariate noncommuting polynomial with genuine full warp was evaluated at t=21/20, k=7/3; all eight reconstructed jets equaled direct partial derivatives symbolically, including negative perturbations in N2, F and Israel e. Local source-equivalent SymPy test PASS. Committed-source blob differs from the tested local file and has not received exact-byte replay, so do not claim byte-parity for this file.

New scripts/check_f8_characteristic_jet_caps.py commit dea6cf74042983c35797d090f46b7b2fa3a3b4cf (blob c637dd0861be9854e0a59d6680dd356f2506dc66) generates explicit rational coefficient suprema on all t in [1,12] for A_j,B_j,C_j,D_j through order 7 by polynomial falling factorials and positive derivative recursions for g=sqrt(1+t²), g^-1, with g∈[1,13] and g>=1. The recursion bounds H0..H7 from two initial H caps, six N2 caps, six PDE residual caps and the ALREADY certified prescribed original Pi_j (using check_f8_original_pulse_derivative_bounds), with A0=t³>=1, no divisions by k. Exact rational coefficient checks and normal/residual/zero-mode negative controls passed locally; source blob equals executed git hash.

New scripts/check_f8_characteristic_to_ward_weld.py commit eff7253f9afb8793f17272a0668c08cf4e476b51 and correction b94b6252fedd6f5d24073c0044f7a7f379fb7461 (blob 542007acd0fefdfed9920f185233bbb004607e38) actually invokes the existing full ORIGINAL donor graph: normal source/residual envelopes -> H0..H7 -> retarded controller A2_0..A2_6 -> full T,C,R_0..R_6 -> certified five-point D1,D2 error allowances with separately proved Pi pulse bounds. Local run against the existing donor Python source bodies passed, with exact committed blob parity. It deliberately DOES NOT interpret positive-cutoff controller as the independent k0 homogeneous equation; the k0 characteristic input is handled without 1/k. The actual normal trace and residual envelopes have NOT been furnished: this is a fully constructed conditional chain, not an accepted original history.

New original numerical diagnostic scripts/check_f8_original_wall_normal_jet.py commit 2f879fe3a06242c1caa29f77e6a2fe86b98a79bb, refinements c15bf455910ca6b0b538b4db88a967e7370a8532, 5186d1164f0fa72441523a97f6484a03216be9ee, 97eebb9129b61e6e2dcb1a17b43c807497eb74bc (current blob 2a52e3e178d113927f4d9817a191b277c542783d equals executed local git hash). Uses the existing actual check_f8_characteristic_history.evolve with its documented sample_n state, no solver modifications. Three interior samples at dn,2dn,3dn plus existing wall H produce Hnn from H one-sided 4point, exact on cubic; independent V=(R-L)/2 normal derivative gives Hnn_from_V by 4point cubic-exact first derivative. Exact signed GN Bn/A acceleration reconstructs Htt; independent final-t one-sided time derivative of stored Ht supplies a separate consistency defect. The original source coefficient and smooth bump, plus k0 and nonzero k=5,10, are actually run at t=1.045. Runs on original 64,128,256 cell grids, OPENBLAS_NUM_THREADS=1, local <90s, no CI. The original donor source used locally was transcribed from current connector view; its byte parity with committed original donor is NOT proven. The new diagnostic's committed-source blob parity IS verified.

Original numerical results at k=10:
cells 64: Hnn_from_H=-.0010525320670443225; Hnn_from_V=-.0010509352190443365; Htt wave residual via H=-.00045142135972949557; via V=-.0004498245117295096; max interior |Hn-V|=5.396493628777133e-7.
cells 128: Hnn_from_H=-.0010795514659159393; Hnn_from_V=-.000875512755076596; Htt wave residual via H=-.0006427521848262018; via V=-.0004387134739868585; max interior |Hn-V|=1.1445403608949162e-7.
cells 256: Hnn_from_H=-.0009397680577786366; Hnn_from_V=-.0006194899781833803; Htt wave residual via H=-.0005551351764328749; via V=-.00023485709683761864; max interior |Hn-V|=5.913883890164588e-9.
The increasing then nonmonotone metric-Hessian Htt residual is a NEGATIVE acceptance, not a certified convergence rate; V-normal acceleration defects decrease on these three samples but that still is not an error enclosure. The discrepancy between normal reconstructions grows to 3.20e-4 at 256 cells even as the first-order interior Hn-V defect falls, evidencing derivative amplification/normal boundary layer or discretization sensitivity that requires independent analysis. The one-sided Hnn stencil requires a genuine fourth-normal derivative bound, with conservative error |D2-Hnn| <=(25/4)dn² sup|H_nnnn|; this sup remains UNPAID. The independent first-normal Vn stencil has its own fourth-normal regularity debt. Do not conclude full PDE positivity, seventh time derivative or physical receiver authority from these grids.

The unified scripts/check_f8_w1w2_source_current_maxcut.py was extended at 67c447f3e89e4f7a15a3291dc0c3f4bf4bb0c87b: default checks now include exact wall reverse, rational H7 caps, real donor W1/W3 graph and normal-stencil algebra; --original-normal runs the actual three-grid 64/128/256 original negative receipt as a separately opted-in local <=90s subprocess. The entire aggregated full PR checkout script remains UNEXECUTED, and so do --history and --original-jets modes. No native kernel or GitHub CI.

Revised narrow P0: (i) the mathematical H7 formulas and coefficient/compact source caps are DONE and tested locally; (ii) establish original finite-slab N2_0..N2_5 and true F0..F5 source-compatible residuals by an actual normal higher-graph energy or independent certified collocation/interval scheme, preserving first-order Israel defect; (iii) improve/independently certify the near-wall normal Hessian reconstruction and source/ODE time errors, not merely compare grids; (iv) feed certified caps through the now connected original controller and Ward C6 pipeline; (v) attach source-compatible Q5/Rnn Gauss and physical Schur, same-window receiver and native proof authority as previously recorded. Avoid duplicated generic H7 postulates.


### 28 November — W3 original normal-graph hierarchy and exact characteristic-to-GN weld

Implemented a connected, original-geometry, multi-order normal graph cut on F8 #1547. New source files, tested locally with SymPy 1.14 and source blob parity verified through git hash-object:
- scripts/check_f8_normal_graph_hierarchy.py commit 74fc62a988ab79d2764a85a33278b98f9e223d10, blob 3346509808467ba1265d39da8f0297d943adc13e.
- scripts/check_f8_characteristic_pde_weld.py commit c38d1677b6bdeb82461012bc8d4d3845fa985f39, blob bf5135027a057ad73143791eabe4e7a93868f6cb.
- scripts/check_f8_normal_graph_trace_socket.py commit 95a5f6d1c6cd4b0da15fcb19f5fef9925ed55e7d, blob 061a9c0c495fcdfcd7f1b120c35dee6eef54c826.
- scripts/check_f8_normal_graph_energy_hierarchy.py commit 5b4468c031c7f24aa2b1ed6efc7a5d574c7bed82, blob 3edcfaabf9aa6e0cba9f7d89533df5530f3006ab.
All four exact modules passed locally and current committed source bytes match those executed. Default combined check scripts/check_f8_w1w2_source_current_maxcut.py amended at 6fbaf07668b32e7a3efa9307f937e2c662316368 to include them. The combined PR-checkout runner and original --history/--original-jets remain unexecuted. No CI or native formal kernel.

The existing original characteristic solver uses R=W+V, L=W-V, H_t=N W, H_n=V. Its actual first-order dynamics are
 R_t=N R_n+S+N_n W,
 L_t=-N L_n+S-N_n W,
 W_t=N V_n+(N_n-3Nc/a)V-3N W/a-Nk² H/a²,
 V_t=(N W)_n,
where a=sinh(asinh(t)-n), c=cosh(asinh(t)-n), N=c/sqrt(1+t²). Thus ∂t(H_n-V)=0 for compatible H_t=N W and initial integrability, with original wall V=-6Pi. Independently eliminating W,V reproduces exactly L H=0, L=-∂t(A ∂t)+∂n(B ∂n)-C, A=a³/N, B=Na³, C=Na k². This is a source-to-GN mathematical identity, not an independent PDE residual or numerical propagation proof. Off-shell, if H_t=N W+G, H_n=V+D and W_t=W_t,expected+U, the exact wave residual is F= -A_t G -A G_t -A N U + B_n D+B D_n; all defects must be independently bounded, not assumed zero.

For m>=1, differentiating the original GN wave in n yields a true normal-hierarchy source
 L(∂n^m H)= ∂n^m F
 +sum_{j=1}^m binom(m,j)[∂t((∂n^j A) ∂t∂n^{m-j}H)
                         -∂n((∂n^j B)∂n^{m-j+1} H)
                         +(∂n^j C)∂n^{m-j} H].
Verified through m=4 against independent manufactured polynomial variable-coefficient examples, with the actual original GN m=1 coefficients also checked. Boundary values are NOT filled by differentiating the original Neumann V=-6Pi in n: a counterexample H=n+g(t)n² has the same wall H_n as H=n but different wall H_nn.

At every m=0..4, the exact scalar-principal energy of v=∂n^m H,
 E_m=1/2 int_0^{1/2}[A|v_t|²+B|v_n|²+C|v|²]dn,
satisfies
 E_m'=[B Re(conj(v_t) v_n)]outer-inner
      -Re int F_m conj(v_t) dn
      +1/2 int[-A_t|v_t|²+B_t|v_n|²+C_t|v|²]dn,
 F_m=∂n^m F+comm_m.
All normal differentiated boundary fluxes are independently signed (m>=1 cannot use the original Israel H_n boundary to drop them). Thus no fictional normal-boundary dissipation or positivity theorem is asserted.

For each j=0..5, define normal Sobolev graph X_j=1/2 int[A|∂t^j H_nn|²+B|∂t^j H_nnn|²]dn. The actual original collar bounds A>6/875,B>3/625 and FTC imply the exact conditional trace
 |∂t^j H_nn(t,0)|² <=(3500/3) X_j^{(A)}+(1250/3) X_j^{(B)},
where X_j^(A/B) denote the respective half-weighted pieces. These six X_j have NOT been certified for the original evolving solution: this is a precise norm to obtain, not a newly asserted bound. Higher source and initial compatibility plus higher differentiated wall/outgoing flux must be controlled.

The two actual original one-sided normal reconstructions have distinct unconditional Taylor-remainder interfaces: Dnn^H=(2H0-5H1+4H2-H3)/h² satisfies |Dnn^H-H_nn|<=(25/4)h² sup|H_nnnn|, whereas Dn^V=(-11V0+18V1-9V2+2V3)/(6h) satisfies |Dn^V-V_n|<=(9/4)h³ sup|V_nnnn|=(9/4)h³ sup|H_nnnnn| only if V=H_n is genuinely controlled. The apparently improved V-based empirical three-grid residual costs a FIFTH normal derivative, not a free fourth-normal bound. This is an important regularity tradeoff and prevents inappropriate promotion of the three-grid diagnostics to a rate certificate.

Next exact P0 max-cut should instantiate actual normal energies E_m and time-differentiated versions m=1..4,j=0..5 with existing original characteristic source, original C5/C6 compact bump, true initial/outer boundary data, off-shell residuals and named higher wall traces. Prove source and boundary admissibility and normal derivative regularity or produce an independently certified numerical enclosure. Only then can six X_j pay H_nn,t^0..5 and existing H7 -> retarded controller C6 -> complete Ward C6 -> scalar reciprocal Q,Q_t,Q_tt -> coupled Einstein/material/gauge receiver. Do not duplicate general normal commutators, and do not claim full physical endpoint acceptance from local symbolic PASS.


### 28 November — double-check correction: existing scalar normal inverse, unit-gain circularity and independent time-six route

Reopened the actual F8 source tree (PR #1547), notably scripts/check_f8_scalar_chart_trace.py, check_f8_characteristic_jet_reverse.py, check_f8_normal_graph_hierarchy.py, check_f8_normal_graph_energy_hierarchy.py, check_f8_scalar_codazzi_jet.py, check_f8_averaged_trace_inverse.py and the original characteristic solver. Important correction: the normal inverse was ALREADY PRESENT in scalar_chart_trace.py. The previous roadmap treated six H_nn,t^j traces as separately required data and referred vaguely to normal regularity; their algebraic inversion does not need another new theorem. We extended the existing exact GN scalar normal inverse through six time derivatives without claiming analytic regularity was thereby proved.

New and locally executed source-equivalent implementations on PR #1547:
- scripts/check_f8_wall_elliptic_jet_weld.py commit 04d2194739804fc9b22a5f89b1abf0af6c39965e, blob 73479a4e5356b87520c1e59a64d9a186913a3e12. Exact symbolic off-shell inversion of original L H=F and normal derivative d_n(LH)=F_n, reconstructing N2_j=∂t^j H_nn and N3_j=∂t^j H_nnn, j=0..5, from H0..H7, N1_0..7, F0..5,F_n0..5. Twelve manufactured polynomial comparisons and perturbation tests of F and F_n PASS. Full original wall a=t,N=1, B_n and A/B checked. This consumes, not replaces, scalar_chart_trace's existing geometric inversion; k=0 no division. The locally executed file differs in minor source bytes from the committed Git blob; literal committed-source execution not claimed.
- scripts/check_f8_wall_elliptic_jet_caps.py commit 61902eddab5cf120caae87e2331e42a2345ccb86, blob 91d3c919c35e35c134255844f545b515b486a79c. Actual GN wall coefficient families A=B=t³, At=3t², An=t⁴/g-3t²g, Bn=-t⁴/g-3t²g, Atn=∂tAn, Bnn=16t³+6t, C=tk², Cn=-k²(t²/g+g) (g=sqrt(1+t²)) receive explicit positive rational suprema via existing characteristic_jet_caps.sqrt_and_inverse_caps. Positive time-jet Leibniz recurrence produces N2_0..5 and N3_0..5 caps from tangential, Neumann and true source residual caps. Local exact sample/negative checks PASS; actual H0..7, N1_0..7 and F/F_n caps are still not certified by this algebra.
- scripts/check_f8_normal_jet_cycle_audit.py commit e5c3fdbba489553ef30c3cd4250ddac59a1c136f, blob 9b6ff68d4136884c35a9460ed7a31ddebea23098. CRITICAL exact no-go: with all lower jets/residuals zero on true original GN wall, the source inverse gives N2_5=H7 (coefficient A/B=1); passing this to the old characteristic_jet_reverse produces H7=N2_5 (B/A=1). The two supposedly complementary inverses have EXACT LOOP GAIN ONE. Local SymPy test PASS. Combining their outputs is a tautology, not an energy estimate or formal closure. No claim that N2 or H7 is independently bounded from these reciprocal identities.
- scripts/check_f8_time6_neumann_energy_bridge.py commit 805889ea8f61c54d2eefa81f65c53734851f2c1d, blob ec201e087bf9c7990bb46675ddb1b13bbc8691cf. Independently differentiates original L H=F SIX times in t and proves the variable coefficient commutator
 L(H_t^6)=∂t^6F+sum_{j=1}^6 binom(6,j)[∂t(A_t^j H_t^{7-j})-∂n(B_t^j H_{nt}^{6-j})+C_t^j H_t^{6-j}].
 A nonzero-coefficient manufactured polynomial test across m=1,2,3,6 PASS. At original wall, for v=H_t^6 and prescribed v_n=g6=∂t^6(-6Pi), the inner energy flux is -t³ v_t g6; exact reciprocal correction +∂t(t³ v g6) leaves v ∂t(t³ g6). The latter source is computable from prescribed Pi6 and Pi7, and existing original_pulse_derivative_bounds.fourier_source_bounds(K,7) supplies a rigorous (very loose) original pulse seventh derivative envelope. FTC trace for v uses existing E5 time energy (A|H_t^6|²) and E6 time energy (B|H_nt^6|²), constants 3500/3 and 1250/3 on the original half-collar; no H7 boundary trace or independent H_nn,t^5 postulate is required. Local exact checks PASS. Actual E5/E6 evolution, initial jets, outer signed flux, coupled source/commutator norm and continuum validity remain UNPROVEN. Source-equivalent local checks, not literal full checkout execution; no GitHub CI/native kernel.
- scripts/check_f8_w1w2_source_current_maxcut.py updated at f8919507a3911db7c983f5925f8c125f7f4dfd87 to cover all four exact/synthetic checks by default. Combined runner including original --history, --original-jets, --original-normal is NOT executed in a literal PR checkout. No physical continuum promotion.

Reconciled P0 alternatives: old direction N2_j -> H_{j+2} (characteristic_jet_reverse) and new direction H_{j+2} -> N2_j (scalar_chart_trace extension) are mutually inverse and not an estimate: never close the cycle by mutual substitution. The genuine noncircular producer is the original 5th+6th TIME differentiated energy, with its original prescribed Neumann data and seventh source derivative (already constructed), plus explicit full finite-slab initial/outer boundary and true coupled forcing acceptance. Once H0..H7 and first-normal N1_0..7 are bounded independently, the existing normal inverse yields six H_nn and H_nnn traces; then pass to existing retarded controller/complete Ward C6 and source-linked Q,Q_t,Q_tt. Other P0s still include original source-compatible Gauss/Ric_nn, constrained Einstein/gauge/material Schur, all-dimensional stable continuum and same-window receiver. The exact cycle no-go is a permanent negative acceptance. Do not reopen generic ADM, pressure, Bianchi, or normal inversion.


### 28 November — W3 substantive 5th/6th-time normal-route repair: BOTH physical walls, conormal closure and original initial jets

Double-checked the extant F8 characteristic solver scripts/check_f8_characteristic_history.py: its short causal slab 1<t<=1.2 has original inner R-L=-12 c(k)bump(t), i.e. H_n=-6Pi, and actual fixed outer n=1/2 incoming characteristic R=W+V=0. These are NOT hypothetical boundary conditions. The previous wave time-six identity and source Pi7 bound were constructed but did not pay the differentiated outer boundary flux, nor the mixed normal/time derivative in variable-coefficient commutator. Those are the genuinely remaining mathematical welds on this slab. The original characteristic solver explicitly refuses final>1.2, so this result alone cannot be extended to physical t<=12.

Six new implementation scripts, all locally executed source-equivalent SymPy/rational checks PASS, committed on PR #1547; no GitHub CI, no full PR-checkout integrated runner:
- scripts/check_f8_time6_two_boundary.py commit 3a029a92170225ec6d9cab2d8836374e9224ba28: exact original outgoing characteristic time derivatives and inner Pi6/Pi7 Neumann time reciprocal work.
- scripts/check_f8_time6_corrected_energy.py commit 7efc4d4fcf02ddf623ced317c281a25604f07311: paired fifth/sixth time source-corrected energy, physical inner correction E_m + t³ Re(conj(v_m)g_m), with Young trace/source debt and explicit negative control for unrestricted prescribed source.
- scripts/check_f8_outgoing_triangular_weld.py commit 9efbafa885549cd56cb2d1d072b1475fae02c9b1: exact normal lower-time jet elimination via outer R=0, verified on true F8 N(t,1/2)>3/5, with no independent normal trace or H7 wall trace.
- scripts/check_f8_outgoing_flux_caps.py commit 3fa87a8e53e8e2e1c1bb73cccd261f2736abecd0: exact positive rational coefficient matrix gamma_{m,j} for outgoing flux m=1..6 in the ACTUAL existing E0..E6 time graph, using recurrence for t/sqrt(1+t²), N0>=3/5, sinh(1/2)<8/15, a(t,1/2)<14, and FTC velocity traces at n=1/2. The high-m constants have enormous magnitudes (m6 log10 coefficient sizes approx 26,25,23,20,17,14,10 for E0..E6), so they are finite analytical sockets, NOT numerically useful convergence bounds.
- scripts/check_f8_characteristic_conormal_time6.py commit b89e0996228998bcbbd9c711f45177aa521d74e2: exact original R/L transport differentiated through order six, both ± characteristic signs and independent manufactured polynomial tests. For Y_t=sign N Y_n+S, the normal jet is N0 Y_{n,t^r}=sign(Y_{t^{r+1}}-S_{t^r})-sum_{j=1}^r binom(r,j) N_{t^j}Y_{n,t^{r-j}}. This removes an otherwise apparently uncontrolled mixed normal derivative from the time-six commutators (no division by k). Original source split S_R=S+N_n W, S_L=S-N_n W has NO first-normal unknown in S itself.
- scripts/check_f8_time6_initial_compatibility.py commit bb336a3bd4aca4f1f65315d08600721021055265: smooth homogeneous first-order characteristic initial data with original C∞ flat compact pulse at t=1 imply all formal initial time jets 0..7 vanish. Exact recursively differentiated formal Y'=M(t)Y+f(t) checks plus seven non-flat forcing negative controls PASS. Requires a smooth original solution satisfying the boundary compatibility; it is not existence for the IBVP.
- Unified scripts/check_f8_w1w2_source_current_maxcut.py amended at 69118f698eaaec5d3db7fec2e210daebe400b764 to run six new checks by default. No original full-History run or full checkout acceptance performed this tranche.

Exact outer boundary geometry and flux: original R=0 implies H_t+N H_n=0 at n=L=1/2; for v_m=∂t^m H,
 (v_m)_t+N(v_m)_n=g_m,
 g_m=-sum_{j=1}^m binom(m,j) (∂t^j N) ∂n∂t^{m-j}H.
The original positive scalar-principal flux J_m=B Re(conj((v_m)_t)(v_m)_n), B=Na³, satisfies
 J_m=-BN |(v_m)_n-g_m/(2N)|²+B|g_m|²/(4N).
At m=0 g0=0, outgoing is strictly nonpositive. m>0 has a source budget, NOT unconditional dissipativity. The triangular original outgoing derivative equations reconstruct every lower ∂n∂t^{r}H for r<=5 from tangential time jets ∂t^{1..6}H and lapse jets, so g_m is a finite linear combination of the existing lower time traces, with no H7 or second-normal wall trace. FTC controls those traces by already existing time energies E_(r-1), E_r, giving exact positive rational J_m<=sum_{j=0}^m gamma_{m,j} E_j for m<=6. This is conditional on true R=0 along the full original outer boundary and smoothness, not a new independent wall input.

At the original inner wall H_n=-6Pi and g_m=-6Pi_m (m=5,6), the domain energy derivative contributes -t³ Re(conj(v_m,t)g_m). Adding corrected energy D_m=t³ Re(conj(v_m)g_m) removes the dangerous high-order time trace and leaves Re(conj(v_m)∂t(t³g_m)), with explicit source Pi_m and Pi_{m+1} already bounded by original_pulse_derivative_bounds (to order seven). FTC for v_m=∂t^m H (m>=1) pays its inner trace using E_(m-1) and E_m; corrected energy positivity is only modulo the prescribed source magnitude and is not a free metric energy. BOTH boundaries now have explicit algebraic source/energy budgets for m5/m6, and initial formal jets are zero for the flat compact drive.

Critical next P0 is not another assumed outer normal boundary trace or another generic ADM theorem. The genuine remaining work is a closed symmetric-hyperbolic high-time CHARACTeristic energy estimate for the original R/L/H system, including variable N and source S, on the short causal slab; proof of lower time-level source/commutator norm absorption with useful (not astronomically loose) constants; original continuum existence, stability, and discretization residual estimates; and after source/history acceptance, attach to actual Ward C6, Gauss/Ric_nn, full Einstein/material physical Schur and same-window receiver. The differentiated second-order GN wave commutator in isolation appears to lose normal derivatives; the new conormal R/L transport inverse is the appropriate noncircular alternative. Never close H7 from the reciprocal H7<->N2_5 identity and never claim the six new algebraic checks prove H7 continuum bounds or original physical receiver.


### 28 November — W3 preferred closure: source-lifted maximally dissipative characteristic energy, explicit finite-band E0

The prior unlifted time-five/time-six scalar GN energy, outgoing flux square, outgoing triangular/reconstructed normal jets, exact initial compatibility and conormal R/L transport have all been implemented in this tranche. A STRONGER exact original-system owner now supersedes the crude unlifted high-time outgoing source bound for construction of physical characteristic energy: lift the prescribed incoming R/L boundary data into a smooth in-domain source, retain a k-weighted positive symmetrizer and exploit maximal dissipativity at BOTH boundaries.

New source scripts, each tested locally in equivalent source form (the literal complete PR checkout/combined runner was NOT executed):
- scripts/check_f8_characteristic_lift_symmetrizer.py commit b224ccdcd0b41fe05f3695ab71184c615cfd4560. Exact original W=(R+L)/2, V=(R-L)/2 source and boundary lift, complete R/L coefficients, exact leading k² cancellation and both signed wall flux controls PASS.
- scripts/check_f8_characteristic_lift_source6.py commit 6627ff31181292623eeb6f9979dc5a4ae449e43d. SymPy independent sixth-time source-jet expansion verifies that the lifted forcing needs original prescribed q0..q7 ONLY, with UNIQUE seventh derivative coefficient -chi q7 in the lifted L equation; there is no q8 input. Original q=12Pi, Pi_j already has existing exact source-bound owner; PASS.
- scripts/check_f8_characteristic_lift_energy_inequality.py commit ac185f9b653a3f521c8e78d18e38d511e9bf7d83. Exact symbolic source matrix and rational coefficient budget for actual short collar, conservative but K-independent homogeneous growth 80, and source Young increment +1, PASS.
- scripts/check_f8_characteristic_lift_source_envelope.py commit 8c23fc48203c3e4123228a11da06de3b6d6e8a5c. Exact rational exponential Taylor majorant and original C1 compact-source envelope P0,P1 owner from check_f8_original_pulse_derivative_bounds.py. Local test with a faithful minimal C1 donor reproduces prescribed Pi0 and Pi1 coefficients and gives positive finite E0 upper ~8.568783e7 for K=40. The literal connected original donor call in the committed repo was NOT run locally; bound is source-equivalent, not literal full checkout verified.
- The aggregate scripts/check_f8_w1w2_source_current_maxcut.py was updated at 95d15db22d4b4e10de419f28223444d72b611208 to cover these four, plus previous six new nonlifted time6/outer/initial/conormal checks. Combined full checkout, --history, --original-jets, --original-normal and native checks remain unexecuted; no GitHub CI.

**The exact original incoming boundary is L(t,0)-R(t,0)=q(t,k)=12c(k)bump(t)** from check_f8_characteristic_history.py and original outgoing boundary at n=1/2 is R(t,1/2)=0 for 1<t<=1.2. Choose the explicit, fixed spatial lift chi(n)=1-2n and ell=L-q chi. This DOES NOT change the physical prescribed source or initial value. It transforms both physical boundaries into homogeneous maximally-dissipative conditions
  ell(t,0)=R(t,0), R(t,1/2)=0
and, by repeated t differentiation, the SAME zero/negative flux for every high-time derivative of ell,R. Source q, q_t and derivatives enter the BULK only, where they can be bounded without an independent wall-normal trace.

Original principal first-order system:
 H_t=N(R+ell+qchi)/2,
 R_t=N R_n+S_R(H,R,ell+qchi),
 ell_t=-N ell_n+S_L(H,R,ell+qchi)-q_t chi-N q chi_n.
Here N=c/sqrt(1+t²), a=sinh(asinh(t)-n), c=cosh(asinh(t)-n); S=(N_n-3Nc/a)(R-L)/2-3N(R+L)/(2a)-N k²H/a², S_R=S+N_n(R+L)/2, S_L=S-N_n(R+L)/2. This is an algebraically invertible transformation of the EXISTING solver, not a replacement PDE or fabricated source.

Positive modal symmetrizer
  w(t,n,k)=1+2 k²/a²,
  E_k(t)=1/2 int_0^(1/2) (w |H|²+|R|²+|ell|²) dn.
Transport flux J=N(|R|²-|ell|²)/2, with [J]outer-inner =-N(t,1/2)|ell(t,1/2)|²/2 <=0 exactly. The original GN identity a_t=N gives w_t=-4k² N/a³ <=0. The w H H_t term supplies +Nk² H(R+ell)/a², canceling precisely the -Nk² H(R+ell)/a² terms in S_R,S_L. Homogeneous remaining H-R and H-ell coefficients are N/2, INDEPENDENT of k; no uncontrolled k² mixed bulk contribution. The lift source retains +Nk² H qchi/a² and all q_t terms explicitly, not dropped. Both complex/Hermitian Fourier polarizations obey the real-pair inequality.

On 1<=t<=6/5,0<=n<=1/2 use exact positive geometric collar rational bounds a>1/5,a<7/5,3/5<N<7/6,1<=c<8/5, |N_n|<7/5. The S_R and S_L homogeneous matrix coefficients are bounded (absolute) by alpha=483/20, beta=21/4, gamma=91/4, delta=133/20. Splitting mixed products by |xy|<=(|x|²+|y|²)/2 yields homogeneous volume work <=80 E_k and the w_t contribution is nonpositive. For physical q force and chi=1-2n: |fH|<=|q|,|fR|<=6|q|,|fell|<=9|q|+|q_t|, and w<=1+50K². Hence pointwise weighted source squared <=(199+50K²)|q|²+2|q_t|². Young adds +E and half the integrated source square; the half-collar length =1/2, giving the actual original MODAL differential inequality
  E_k'(t) <=81 E_k(t) +[(199+50K²)|q(t,k)|²+2|q_t(t,k)|²]/4.
This inequality is conditional on existence of a smooth exact solution to the source-owned characteristic IBVP (no continuum existence/kernel proof in the script) and holds only on the solver's original short slab 1<t<=1.2, NOT automatically on 1..12 or the coupled Einstein/Israel system.

Original homogeneous state at t=1 and C∞ compact pulse flat at the starting endpoint give E_k(1)=0. Defining P0,P1 as existing rigorous original Fourier prescribed Pi amplitude/time-derivative envelopes on |k|<=K, |q|<=12P0, |q_t|<=12P1, direct Gronwall and positive rational Taylor remainder yield for 1<=t<=6/5
 E_k(t) <= [exp(81/5)/20] * [(199+50K²)(12P0)²+2(12P1)²].
The new script uses an exact rational Taylor upper rather than treating floating exp as a rigorous interval. The exceedingly loose finite K=40 cap is ~8.568783e7. This is a valid *conditional mathematical scalar first-order energy* envelope using the original prescribed source, not practical numeric receiver accuracy nor H7. The source cap and energy proof need literal committed-source acceptance in complete checkout before promotion.

**High-order route corrected again:** For m<=6 the lifted boundary conditions R_m(t,L)=0 and ell_m(t,0)=R_m(t,0) eliminate ALL high-order boundary flux sources at the physical boundaries. Time differentiation of variable-speed characteristic terms introduces N_t^j ∂n R_{m-j}, N_t^j ∂n ell_{m-j}; the already implemented check_f8_characteristic_conormal_time6.py reconstructs these mixed jets from same/lower time-order transport data, without unknown normal traces or an H7<->N2_5 reciprocal loop. The time-six derivative of lifted bulk forcing needs q7, already certified as the original compact source. The genuinely open analytic weld is a **quantitative multi-level lifted-characteristic symmetrizer estimate for E0..E6**, including the resulting lower-order commutator matrix/source norms, followed by signed full source normals/Ward, full coupled Einstein/material gauge Schur, original numerical convergence and original receiver. Do not revert to the much larger unlifted scalar boundary estimates as if they were still the critical path. No new continuum endpoint, native theorem or independent physical calibration has been proved.


## 28 Nov 2026 — seven-level characteristic energy and trace constructor

Implementation: scripts/check_f8_characteristic_lift_hierarchy.py (4cc301e8fa1d); integrated W1/W2 local runner (34e8841e0681). These are written and committed, NOT yet executed or native certified.

Original U=(H,R,ell), A=diag(0,1,-1), U_t=N A U_n+M U+f. For time jets U_m, define V_m=A partial_n U_m. Recursively V_m=N^-1(U_(m+1)-sum_r B_mr U_r-b_m), and expand the differentiated principal operator via Leibniz. This gives all 28 lower-triangular blocks B_mr and seven b_m without inverting singular A or introducing independent mixed normal jets. Original q=12Pi, chi=1-2n, q0..q7 only. Exact replay fixture uses independent polynomial manufactured fields. Rational majorants use a'=c/g, c'=a/g, g²=1+t², original positive short-collar a,N bounds, reciprocal and product derivative recurrences; no free coefficient constants.

For G=diag(1+2k²/a²,1,1), weighted block norm bounded conservatively by (1+50K²) times entrywise absolute sum. G_t<=0, signed physical boundary flux <=0 at every level, |N_n|<7/5. Young yields nonnegative lower triangular Gamma and F with E'_m<=sum Gamma_mr E_r+F_m. These are conditional smooth original short-slab estimates, not a mesh-uniform infinite-band certificate. Use componentwise comparison E(t)<=integral exp(Gamma*(t-s)) F ds for flat initial data; keep huge exponentials symbolic.

Independent wall path: backward R characteristic goes to outer zero boundary or initial slice; backward ell goes to inner reflection ell=R or initial slice, then follows R; H vertical. At most one reflection for fixed collar and positive lapse. For all 21 scalar components a common sup majorant S<=J*(exp(L*(t-1))-1)/L, with L max total absolute row sum and J max forcing component, flat initial data. H7(t,0) then follows from sum_j binom(6,j) N_j*(R_(6-j)+q_(6-j)/2), bypassing the unit-gain H7=N2_5 loop. This trace argument needs explicit endpoint attachment and original smooth solution admission; do not substitute bulk L2 for pointwise trace.

Consolidated remaining endpoint cuts (not independent new theories):
- A/W1-W3: run the new script with literal original pulse donor, attach trace H7 and existing normal inverse/Ward C6, verify exact source identity and original full-band tail; establish smooth IBVP and continuation.
- B/W3-W4-W6: signature reconcile original Gauss/Israel/Ricci/Weyl/constraint and tensor angular norm owners against master and active PRs; construct physical intertwiner J with J*G_full J=G_red and P_full J-JP retained as signed defect unless exactly zero; establish actual nonlinear Einstein-material-gauge evolution, not root-system Weyl substitution.
- C/W5/receiver: original moving-domain long clock t=12, weighted exterior energy and holonomy, continuum causal-null (historical negative result preserved), same-clock signed receiver and native replay. Original short collar [1,6/5] does not establish this endpoint.

No source replacement, no CI, no physical detection claim, no native proof promotion. Master/cross-PR signature reconciliation still incomplete. Run integrated local checker with 90s cap; preserve existing prior-art attribution.


## 28 Nov — restore original engineering endpoint

See [EngineeredGravityShieldingEndpointBidiMaxCut20261128.md](EngineeredGravityShieldingEndpointBidiMaxCut20261128.md) for the cross-programme 1g, shielding, repulsion, focusing and metric-control max-cut, with master and PR owner reconciliation. F8 remains the original source-owned TT/retarded propagation candidate; the receiver-first weak/adjoint route and strong geometry route run in parallel. A signed TT/Weyl receiver is not a static 1g device: require the actual induced scalar/vector metric sector, reference congruence, acceleration/tidal and energy-budget weld. Preserve original causal-null negative acceptance. Common endpoint checker: scripts/check_engineered_gravity_endpoint_bidi.py. No native/physical promotion.
## Maximum-cut XXXI — full original tensor TT symbol versus discrete derivative mismatch

The original TT differential operator is NOT merely the scalar yy channel. For every 3-vector frequency `k=(a,b,c)`, `P_ij=|k|² delta_ij-k_i k_j`, and `Q=diag(0,1,-1)`, the **original** fourth-order generator is
```
T_ij(k) = (P Q P)_ij -(1/2) P_ij trace(P Q).
```
With precisely the **same derivative symbol** in both `P` and the divergence, exact rational polynomial identities prove:
```
k_i T_ij(k) = 0 (all three components), trace(T)=0,
T_ij=T_ji, P(k)k=0, P(k)^2=|k|² P(k).
```
These remain algebraically true if the same `k` is replaced by a common discrete Fourier derivative symbol, such as a compatible central difference `sin(k_i h)/h`. This does NOT show that the existing radial finite-volume scalar reduction has this exact tensor-compatible symbol.

**Crucial exact negative control:** Construct `T` with original symbol `k=(1,2,3)` and test divergence with a distinct symbol `k_tilde=(1,1,2)`. The resulting exact divergence is
```
T(1,2,3)*(1,1,2) = (-3/2, -24, 33/2),
```
even though `T(1,2,3)*(1,2,3)=0` and `trace T=0`. Thus source shell-mass coarsening, a noncommuting interpolation, or a mismatched radial operator **cannot be promoted automatically to discrete tensor TT conservation**. The earlier six-grid common source-mass additivity does not establish this claim.

**New source-owner:** `DASHI/Physics/Gravity/KSW668F8TTSymbolDiscreteCompatibilityExact.agda` proves the six polynomial statements for exact rational symbols, with four general identities (all transverse components and trace) and three specific incompatible-symbol counterexample values. New Python test `scripts/test_ksw668_f8_tt_symbol_discrete_compatibility.py` independently checks the full original 3x3 Fourier projector, all three constraints and the exact negative control (7/7 pass). All work is source-written, with Agda kernel **not run**.

**Next formal producer G1:** Construct the actual Cartesian discretization/transfer operators and their commuting diagram to the existing `d=3,7,11` radial FV carriers. Need an explicit map from the full tensor angular decomposition to all componentwise radial discretizations, not just `H_yy`. Then prove or measure discrete divergence/trace defects at the original receiver and source, with boundary and smoothness control. The new finite symbol theorem is a reusable prerequisite, not a replacement for the original simulation.

**Gate accounting:** G1 full original tensor discrete commutation OPEN; G2 original joint weak Israel SAT energy OPEN; G3 coupled SSPRK3 stability OPEN; G4 moving-domain high-Sobolev both-Weyl trace OPEN; G5 independent three-axis convergence OPEN; G6 original matter/FIO/detector OPEN. Original source and paper attributions remain in owners; new mathematics/negative controls remain separately documented. No ESD code changed.


### XXXI exact derivative-symbol mismatch defect and next G1 max-cut

For the same original 3-by-3 fourth-order tensor source symbol `T(k)`, and ANY independent rational discrete divergence symbol `q`, the newly source-written Agda owner proves three componentwise polynomial identities
```
q_i T_ij(k) = (q_i-k_i) T_ij(k),    j=x,y,z.
```
Thus pointwise symbol consistency yields a quantitative norm estimate
```
|T(k) q|_2 <= ||T(k)||_F |q-k|_2,
```
by ordinary Cauchy--Schwarz (the norm inequality is independently mathematical, NOT new Agda-checked code). This isolates the discrete TT leakage producer `q-k`. At matched symbols `q=k`, the divergence is algebraically zero; at original source `k=(1,2,3)` and mismatched `q=(1,1,2)`, leakage is `(-3/2,-24,33/2)`. Original scalar shell-mass coarsening does not give the requisite matching-symbol property.

**Next priority:** identify and prove the full tensor-to-existing F8 radial FV comparison map, then bound its symbol/commutator defect under nonperiodic origin and wall closures; this cannot be inferred from the periodic/constant-coefficient symbol alone. Only after that pursue a coupled G2/G3 stability estimate plus G4 high-regularity trace to promote these finite identities to G5 convergence. G6 remains physical and evidence-dependent.


### XXXI manufactured centered-difference symbol diagnostic (nonphysical)
For fixed `k=(1,2,3)` and mismatched centered-derivative symbol `q_i(h)=sin(k_i h)/h`, exact Taylor algebra gives `T(k)q(h)=(-105,21,21)h²+O(h⁴)` as `h→0`. The independent audit found Euclidean norm `4.2638967157, 1.0848419878, 0.2724004105, 0.0681746399` at `h=.2,.1,.05,.025`. This illustrates the quantitative symbol-defect criterion, **not** the nonuniform radial FV/SAT scheme or a physical Weyl convergence rate. The actual original operator's boundary-compatible symbol/commutator still requires proof.


## Maximum-cut XXXII — ORIGINAL radial shell FV exact Green proof and conjugation no-go

**Source reuse:** Read and matched `scripts/ksw668_f8_tt_multipole.py`, `scripts/ksw668_f8_fv_source_flux.py`, and `KSW668AdS5TTFiniteVolumeFirstCellRationalExact.agda` before adding any owner. The original F8 solver evolves *regularized scalar* `V_l` for `d=3,7,11` with exact radial shell weights, not independent discretized Cartesian TT components. Keep original source authorship and Caldwell–Langlois/Thorne attribution.

### G1/G3 actual finite shell Green algebra

On `r_j=j h`, effective `d=3+2ell`, let
```
W_j = ((j+1/2)^d - max(j-1/2,0)^d) h^d/d,
A_(j+1/2) = (j+1/2)^(d-1) h^(d-2).
W_j (L_d,h V)_j = A_(j+1/2)(V_(j+1)-V_j)
                   - A_(j-1/2)(V_j-V_(j-1)).
```
For `j=0`, `W0*2d/h²=A_(1/2)`. For the actual d=3,7,11 first interior coefficients reuse original `FV.d3Plus/d3Minus`, etc. This exact first-row mass/face identity is now source-written in `KSW668F8RadialFVGreenAndQuarticConsistencyExact.agda`. The module proves algebraically, for any finite list of face traces,
```
Sum_faces A[(u_L)(v_R-v_L) + (u_R)(v_L-v_R)]
 = -Sum_faces A (u_R-u_L)(v_R-v_L).
```
With zero final Dirichlet endpoint, it assembles to the **original** interior weighted Green identity:
```
Sum_{j=0}^{N-2} W_j u_j (L_d,h v)_j
 = -Sum_{j=0}^{N-2} A_(j+1/2)
                 (u_(j+1)-u_j)(v_(j+1)-v_j).
```
The facewise finite-list theorem and concrete first-shell weights are source-written; the assembly of the face traces with all original `j` shell coefficients is **not separately proven for arbitrary N in Agda**. An independent exact Fraction regression tested 12 arbitrary vector pairs per dimension with zero Dirichlet last node, and all three d passed. Nonpositive radial self-energy is thus true for that scalar operator; fully coupled y/r/warp/SSPRK3 energy still OPEN.

### G1/G5 manufactured original-operator consistency

The original FV is exactly quadratic: `L_d,h(r²)=2d` for all interior radial rows and at origin. The first nonzero `r⁴` truncation is
```
L_d,h(r⁴) - 4(d+2)r² = h² e_(d,j)
origin: e_(3,0)=6, e_(7,0)=14, e_(11,0)=22;
j=1:   e_(3,1)=142/13,
       e_(7,1)=37190/1093,
       e_(11,1)=5137278/88573.
```
Exact rational first-interior and origin cases implemented in the new FV owner and checked independently; finite regularity/local consistency does NOT imply mesh-uniform solution/readout convergence.

### Exact negative control — no naive discrete radial conjugation

Continuum `H_l=r^ell V_l` conjugates the 3D spherical Laplacian to effective `d=3+2ell` scalar radial operator. That identity **does not commute** with the naive alternative "FV d=3 on H, subtract ell(ell+1)H/r²". At `h=eps=1`, `j=1`:
- ell=2, V=r², H=r⁴: naive d3 FV minus centrifugal, compared with actual d7 FV of V, differs by exactly `142/13`.
- ell=4, V=1, H=r⁴: naive d3 FV minus centrifugal, compared with actual d11 FV of V, differs by exactly `142/13`.
New `KSW668F8RadialConjugationNoncommutationExact.agda` contains both exact rational negative controls. This does **not** show a bug in the original F8 solver: it never evolves H under the naive alternative. It shows that a new Cartesian tensor-to-existing-radial-FV commuting map must incorporate the correct discrete projection/transfer; the continuum `r^ell` identity and shell mass conservation are insufficient.

### Verification and priority

`scripts/test_ksw668_f8_radial_fv_green_and_conjugation.py` evaluates exact Fractions, 47/47 tests (three dimensions × [quadratic, quartic, face mass, 12 random Green vectors], plus two mismatch controls). All pass in independent local equivalent. The new Agda owner contains a generic finite-face Green telescope but **pinned Agda kernel NOT RUN**; all analytic, physical and higher-Sobolev kernel gates remain open.

**Priority ordering:** G1 full tensor-to-original-scalar-radial-FV compatible projection (including origin and normal SAT); G2 joint Israel/SAT/wall residual trace; G3 coupled moving-domain and SSPRK3 stability; G4 original boundary high-Sobolev both-Weyl trace; G5 independent three-axis convergence; G6 same source/retarded FIO/matter/detector. Continue reuse before construction and attach via existing KSW authority + TOE graph. Preserve attribution and no ESD edits.


### XXXII second positive G1 bridge: original angular Gram explains d=3,7,11

The original scalar yy multipole fields use `H_l(r,mu)= (r/eps)^l V_l(r) P_l(mu)` with only `l=0,2,4`. Reuse the existing exact Legendre owner; integrate against the actual angular measure `dmu` on `[-1,1]`. An exact rational even-moment calculation `int mu^(2n)dmu=2/(2n+1)` yields the entire 3-by-3 Gram matrix
```
G_(l,m) = int_-1^1 P_l(mu)P_m(mu)dmu
        = diag(2, 2/5, 2/9)_(l,m).
```
Thus the **original yy scalar** angular L2 norm with ordinary physical 3D radial measure `r² dr dmu` is
```
Sum_l 2/(2l+1) eps^(-2l)
    int_0^R r^(2+2l) |V_l(r)|² dr.
```
This explains precisely why the solver evolves modes in effective scalar radial measures `d=3+2l=3,7,11`, rather than inventing new physical bulk dimensions. New owner `KSW668F8ThreeAngularGramRadialMeasureExact.agda` proves all six distinct exact rational Gram entries. `scripts/test_ksw668_f8_angular_gram_effective_radial.py` independently checked all 9 Gram entries and 3 radial-measure identities (12/12 PASS). **Important scope:** this is the yy scalar angular norm, not the full TT Cartesian 3-by-3 tensor norm (which requires other angular tensor components and their contractions). The actual FV shell quadrature also requires a separate angular-to-cell-average norm/isometry or stability map. This owner is attached to existing F8 authority / KSW/TOE import graph; pinned Agda kernel NOT RUN.

This newly proven Gram relation plus the exact radial-shell Green telescope is a legitimate *positive scalar operator* reuse path for G1 and G3. The explicit noncommutation counterexample means the positive scalar result still does not establish the full tensor-TT commuting diagram. Prioritize full tensor angular Gram + discrete projection matching and origin/SAT boundary as the next original-object weld.


## Maximum-cut XXXIII — ORIGINAL full tensor TT Fourier angular norm and fourfold mode

**Direct source provenance:** Reused `KSW668F8TTSymbolDiscreteCompatibilityExact.agda`, `KSW668AdS5TTMultipoleAngularRationalExact.agda`, `KSW668F8ThreeAngularGramRadialMeasureExact.agda` and `scripts/ksw668_f8_prepotential_commutation.py`. These define the original fourth-order Fourier polynomial
```
P(k)=|k|² I-kkᵀ, Q=diag(0,1,-1),
T(k)=PQP-(1/2)P tr(PQ).
```
A new original full tensor norm owner, `KSW668F8FullTensorAngularNormExact.agda`, proves for **arbitrary rational** Cartesian k=(x,y,z) the exact six-component Frobenius identity
```
||T(k)||_F² =
  (|k|⁴/2) * [(2x²+y²+z²)² - 4y²z²].
```
This is a **tensor**, not the original `yy` component. Consequently it is not axisymmetric pointwise even when the yy scalar axisymmetric readout uses only P0/P2/P4.

On the unit wavevector sphere parameterize x=mu, y=sqrt(1-mu²) cos(phi), z=sqrt(1-mu²) sin(phi). Independently symbolically checked:
```
||T||_F² = (mu⁴+6mu²+1)/4
            + (1-mu²)² cos(4phi)/4 .
```
Therefore azimuthal averaging (uniform dphi/(2pi)) removes an **m=4** term and gives
```
<||T||_F²>_phi = (mu⁴+6mu²+1)/4
               = 2 originalTTYYAngular(mu)
               = (4/5) P0(mu)+(8/7) P2(mu)+(2/35) P4(mu).
int_-1^1 <||T||_F²>_phi dmu = 8/5
```
(with the 2pi azimuth factor omitted). The equality `<||T||²> = 2 T_yy,average` compares the **squared full tensor** and **linear yy component** for this specially chosen Q; do not misread it as a norm equality for arbitrary yy scalar fields or as a tensor isometry. It is an exact Fourier angular identity for the ORIGINAL generator.

**Sharp nonaxisymmetry negative control:** Two rational unit vectors have the same mu=kx=0:
```
k=(0,1,0): ||T||²=1/2
k=(0,3/5,4/5): ||T||²=49/1250.
```
Thus the axisymmetric yy `l=0,2,4` information alone cannot specify the full tensor's pointwise angular energy. A concrete m=4 azimuthal sector survives in the full norm, although its phi integral is zero. The negative control does **not** show that original radial yy observables are wrong: they only represent the selected component and observation axis.

**Implementation / validation:** new original `KSW668F8FullTensorAngularNormExact.agda` rational polynomial norm factorization, normalized angular average, Legendre expansion, integrated moment, exact azimuth-difference control; and `scripts/test_ksw668_f8_full_tensor_angular_norm.py` independently checks 12 full symbolic conditions. Code attached to existing G1--G6 authority, canonical KSW/TOE import graph. Pinned Agda kernel **not run**, and its rational azimuth-moment assumptions need a separately formalized actual integral carrier.

**Updated Pareto gates:**
- G1 next: construct the **complete original tensor spherical-harmonic/angular component reconstruction**, retaining m!=0 and index/polarization structure, and identify precisely which part is needed for the yy receiver vs tensor energy. Prove angular projection/commutator with the ORIGINAL effective radial FV and origin/outer closures. Full tensor-to-radial FV energy isometry remains OPEN.
- G2: joint moving original Israel/SAT boundary energy and trace OPEN.
- G3: full coupled moving weighted SSPRK3 stability OPEN.
- G4: actual 5D-to-brane higher-Sobolev source-to-both-Weyl trace OPEN.
- G5: independently certified dr/dy/dt convergence OPEN.
- G6: same matter, retarded FIO and calibrated detector OPEN.

Original KSW/Thorne/Caldwell--Langlois source attribution and user-directed research programme preserved. No ESD edit, no unrelated Monster/369 geometric equivalence, no physical detector claim.


## Maximum-cut XXXIV (2026-11-17) — complete original Fourier tensor atlas and exact rational axial angular projection

**Priority:** reuse the original fourth-order KSW F8 Fourier-space TT generator `T=PQP-P tr(PQ)/2` and existing `KSW668AdS5TTMultipoleAngularRationalExact.agda`, rather than infer geometry from receiver data. This does not alter the original F8 solver, ESD or other owners.

### G1 original full 3×3 tensor solid-spherical-harmonic atlas

For longitudinal Fourier coordinate `x=kx`, transverse `y=ky, z=kz`, `K=x²+y²+z²`, six polynomial component identities expand the **complete** original TT tensor on real (Condon–Shortley) solid harmonics `H_lm^(cos/sin)` of homogeneous degree four. The modes present are:
```
Txx : (ell,m)=(2,2)c,(4,2)c
Txy : (2,1)c,(4,1)c,(4,3)c
Txz : (2,1)s,(4,1)s,(4,3)s
Tyy : (0,0),(2,0),(4,0),(2,2)c,(4,2)c,(4,4)c
Tyz : (4,4)s
Tzz : (0,0),(2,0),(4,0),(2,2)c,(4,2)c,(4,4)c
```
(There are no odd ell sectors, but there ARE odd azimuth m=1,3 sectors in the off-diagonal tensor components.)

Using `K P_l^m` for l=2 and `P_l^m` for l=4, the exact coefficients in `KSW668F8FullTensorSolidHarmonicAtlasExact.agda` are:
```
Txx = (4/21) H22c +(1/105) H42c
Txy = (2/7) H21c +(1/70) H41c -(1/420) H43c
Txz = -(2/7) H21s -(1/70) H41s -(1/420) H43s
Tyy = (2/5) H00 +(4/7) H20 +(1/35) H40
      -(2/21) H22c -(1/210) H42c +(1/840) H44c
Tyz = (1/840) H44s
Tzz = -(2/5) H00 -(4/7) H20 -(1/35) H40
      -(2/21) H22c -(1/210) H42c -(1/840) H44c.
```
Six exact SymPy polynomial residuals vanish identically; original trace and all three divergence constraints also checked. **These are Fourier tensor identities, not a rebuilt real-space 3×3 tensor evolution or the Agda-pinned source-to-Weyl theorem.**

### New exact *finite* rational projector for the original axial receiver

Construct a 12-node positive-weight rational circle cubature:

- Four cardinal nodes `(±1,0),(0,±1)` with weight `527/4608` **each**
- Eight nodes `(±3/5,±4/5),(±4/5,±3/5)` with weight `625/9216` **each**

The weights are positive and sum to one. Direct exact rational evaluation reproduces all 15 uniform-circle monomial moments `y^i z^j` for `i+j<=4`. In particular `<y²>=<z²>=1/2`, `<y⁴>=<z⁴>=3/8`, `<y²z²>=1/8`, and odd moments vanish.

For ANY rational longitudinal `x` and transverse radius `rho`, applying this angular projector to all six original tensor components `T(x,rho y,rho z)` gives exactly
```
Proj_angular T = diag(0, A(x,rho), -A(x,rho)),
A(x,rho)=[(x²+rho²)²+6(x²+rho²)x²+x⁴]/8.
```
At `x²+rho²=1`, `A=(x⁴+6x²+1)/8`, exactly the original F8 `yy` P0/P2/P4 angular source polynomial. The original receiver lies on the x axis and the Fourier factor `exp(i kx receiver_x)` is independent of azimuth, so the projector is exact on the fourth-order tensor multiplier **at each Fourier momentum for this axial geometry**. It is not an exact cubature for generic off-axis wave factors or full inverse Fourier transforms without integrability/commutation arguments.

**Adversarial 4-node control:** averaging only the four cardinal directions aliases the `m=4` original `yy` tensor contribution and yields `A(x,rho)+rho⁴/8`, a nonzero defect for `rho≠0`. This is a concrete reason not to use coarse azimuth sampling in any future tensor-to-FV adapter.

New Agda rational source owner `KSW668F8RationalAxialTTCubatureExact.agda` states exact finite angular moments, all six projected tensor components and the four-cardinal alias identity. New independent SymPy scripts `test_ksw668_f8_full_tensor_solid_harmonic_atlas.py` and `test_ksw668_f8_rational_axial_tt_cubature.py` check all six atlas identities and **21/21** cubature tensor/moment checks. This cut creates no new physical run and no source reconstruction of the full real-space tensor.

### Refined G1–G6 cut-set (Pareto)

- **G1 Fourier angular subgate:** full six-component angular atlas and constructive rational axial projector source-written and independently symbolically verified. **Next G1 physical operator weld:** original radial inverse-transform/projection to exact conservative d=3,7,11 source and finite-volume solver, including axis/origin stencil and P/M/U moving SAT; prove a discrete tensor divergence/trace defect bound or compatible commuting diagram. General 3×3 tensor energy remains OPEN.
- **G2:** use original SAT Neumann and PDE residual equations to control a pointwise *tensor* electric-Weyl/SMS discrepancy, not just an integrated scalar wall norm; joint energy OPEN.
- **G3:** fully coupled moving warp/FV/SBP2 SAT SSPRK3 stability and admissible CFL OPEN.
- **G4:** uniform moving-domain Sobolev source-to-two-Weyl receiver trace OPEN.
- **G5:** independent dr/dy/dt receiver and outside-cone convergence certificates OPEN.
- **G6:** original matter action, retarded tensor FIO, physical detector and independent replenishment/evidence OPEN.

**Acceptance/provenance:** exact SymPy polynomial and rational finite cubature checks PASS; pinned Agda kernel NOT RUN. User-directed maximum-cut continuation and original mathematical derivations separated from original DASHI/Caldwell–Langlois/Thorne prior art. No ESD modifications; no Monster/369 physical equivalence; no detected graviton claim.


## Maximum-cut XXXV — original angular source projection and conservative radial cell carrier (2026-11-17)

**Reused original same-object source code:** `scripts/ksw668_f8_tt_multipole.py` (three regularized sources `G_l=S_l/u^l`, effective `d=3+2l`, normal_order=3) and `scripts/ksw668_f8_fv_source_flux.py` (original endpoint primitives `p0,p2,p4`, smooth l4 rest integral, finite source cell mass) plus the XXXIV 12-node exact rational tensor axial projector. Original source/papers/attribution intact.

**Positive finite commuting result (G1 source angular stage):** the **original** 12-node angular operator `A_12` is linear for arbitrary rational angular samples. For every source shell mass `M` and full original tensor Fourier polynomial `T(k)` at fixed longitudinal x and transverse rho,
```
A_12[M T_yy(x,rho y,rho z)] = M A(x,rho);
A_12[M T_zz(x,rho y,rho z)] = - M A(x,rho).
```
The other projected tensor components vanish as already proved in XXXIV. This ensures that **multiplication by an already-computed scalar source mass** can be performed before or after the finite angular projector. It is an exact discrete angular/source scalar-multiplication relation, NOT an integral interchanger for an arbitrary radial tensor field or the complete tensor-to-FV commuting diagram.

**Original source-cell mass carrier:** for each ell=0,2,4, `d=3+2ell`, and `u=r/eps`, the original solver computes
```
M_(ell,j) = eps^d * integral_(u_a)^(u_b) u^(d-1) G_ell(u) du;
W_(ell,j) = (r_hi^d-r_lo^d)/d;
source_(ell,j) = M_(ell,j)/W_(ell,j).
```
Source code `cell_mass` uses endpoint derivatives `p_ell(u_b)-p_ell(u_a)`; for ell=4 it also adds the `27 integral u² f(u) du` rest term. The new `KSW668F8AxialProjectionSourceShellTransferExact.agda` proves the algebraic finite telescope of arbitrary endpoint primitives and finite angular scaling/additivity. It does NOT prove that the analytic compact bump derivatives admit these primitives, which remains original SymPy/analytic source ownership.

**Critical origin counterexample for any naive alternative transfer:** the physical `yy` source before regularization is `S_ell(u)=u^ell G_ell(u)`. Averaging it with ordinary 3D volume `u²du` is not the same as taking the original effective-dimensional average of `G_ell` then multiplying by `u_center^ell`. Take manufactured `G_ell(u)=1` and the actual original resolution ratio `h/eps=.008/.04=1/5`, first half-cell `[0,h/(2eps)]=[0,1/10]`. Then
```
ordinary 3D first-cell mean of S_0 = 1,
ordinary 3D first-cell mean of S_2 = 3/500,
ordinary 3D first-cell mean of S_4 = 3/70000;
centre-evaluated u_center^ell * mean_eff G_ell = 0 (ell>0).
```
The original code does **NOT** perform that naive centre reconstruction as its source integration. Thus this is a guardrail for future tensor/real-space source transfer, not a detected bug. The finite source-cell weighted masses are additive over arbitrary subdivisions; a local exact-Fraction randomized partition audit found **63/63** passing controls. The committed combined regression `scripts/test_ksw668_f8_source_shell_projection_transfer.py` additionally checks the angular tensor/mass multiplier for both yy and zz.

**Next max-cut G1:** a **nontrivial tensor-mode-to-source FV map** must compare the projected full 3D Cartesian TT differential source before radial averaging with the original exact `G_l` primitives under proper `r^{2+2l}` measure, prove the requisite differential projection/integration commutators and handle r=0 plus moving characteristic SAT. The existing algebraic angular/mass commutation only covers multiplying a precomputed shell mass by an angle-independent tensor multiplier. Do not claim all-dimensional tensor evolution or electric-Weyl convergence from this. G2 joint SAT energy, G3 moving SSPRK3, G4 moving high-Sobolev both-Weyl trace, G5 independent three-axis convergence, G6 physical FIO/matter/detector remain OPEN. Pinned Agda 2.9 kernel NOT RUN. No ESD edits, no false Monster/369 geometry promotion.


### XXXV second source weld — original fourth-order TT profiles vs original finite-volume primitives

This round additionally verified the **actual differential identities** in `scripts/ksw668_f8_fv_source_flux.py` against the original fourth-order profiles of `scripts/ksw668_f8_tt_multipole.py`. Let `f_n=d^n f/du^n` and `G_ell=S_ell/u^ell`, `d=3+2ell`. The original weighted source densities are
```
u² G0   = (2/5)(u² f4 +4u f3)
u^6 G2  = (4/7)(u⁴ f4+u³ f3-6u² f2+6u f1)
u^10 G4 = (u⁶ f4-6u⁵ f3+15u⁴ f2-15u³ f1)/35.
```
The unchanged original primitive formulas are
```
P0=(2/5)(u² f3+2u f2-2f1)
P2=(4/7)(u⁴ f3-3u³ f2+3u² f1)
P4=(u⁶ f3-12u⁵ f2+75u⁴ f1-315u³ f0)/35.
```
Direct exact symbolic differentiation proves **for arbitrary smooth f**, not only the compact exponential bump:
```
dP0/du=u² G0;
dP2/du=u^6 G2;
dP4/du+27u²f=u^10 G4.
```
The **l4 residual is essential**. Removing its `27 integral u² f(u) du` term from original FV would be a source-changing error, not a cleaner zero-mean TT construction.

New `KSW668F8OriginalTTSourcePrimitiveJetExact.agda` contains explicit original-product-rule formal-jet identities for all three channels (source-written, pinned kernel pending); new `scripts/test_ksw668_f8_original_tt_source_primitive_jet.py` proves the calculus identities independently with SymPy for a symbolic differentiable function (3/3 PASS). The Agda formal-jet ring proof is **not** a separately kernel-checked theorem about actual smooth-function differentiation; retaining that distinction is required.

**Progress:** XXXIV exact full-tensor rational axial projector -> XXXV exact commutation with a scalar source shell mass -> actual three original TT source weighted primitive differentiation -> conserved effective-d source cell averages. This closes the algebra of the existing source handoff locally but does **not** commute angular tensor differential operators with independent radial FV evolution or prove tensor TT conservation for discrete source/receiver. The full G1 Cartesian tensor differential/source-to-effective-FV diagram with origin closure, G2 stage SAT, G3 coupled SSPRK3, G4 higher-Sobolev moving-brane trace, G5 independent mesh limit and G6 calibrated physical action/FIO/detector remain OPEN.


## Maximum-cut XXXVI — original fourth-order Cartesian TT → exact three radial source profiles (2026-11-17)

### Reuse and scope
Reuse the existing same original 5D tensor generator `T(k)=P(k)Q P(k)-P(k)tr(P(k)Q)/2`, `Q=diag(0,1,-1)`, the XXIV–XXXV original full tensor angular atlas and exact axial azimuth projector, and **unchanged** source owners `scripts/ksw668_f8_tt_multipole.py:profiles()` and `scripts/ksw668_f8_fv_source_flux.py:primitives()`. This round does not introduce another geometry implementation, scalar source or incompatible radial FV definition.

### New nontrivial differential source weld (G1)

From the **actual** fourth-order Cartesian operator (the yy symbol written as `kx⁴+(1/2)kx²ky²+(3/2)kx²kz²-(1/2)ky²kz²+(1/2)kz⁴`) and a smooth radial prepotential `f(r)`, let `D=(1/r)∂r`. The fourth-derivative tensor chain rule and the original azimuthal moments yield, for `r>0`,
```
< T_yy(∂) f >_phi
 = 6 D² f + (2+6μ²) r² D³ f
   + [(μ⁴+6μ²+1)/8] r⁴ D⁴ f.
```
Because `2+6μ²=4P0+4P2` and `(μ⁴+6μ²+1)/8=(2/5)P0+(4/7)P2+(1/35)P4`, the three original projected source modes are EXACTLY
```
f_0 = 6 D² f +4r²D³ f +(2/5)r⁴D⁴ f
f_2 = 4r²D³ f +(4/7)r⁴D⁴ f
f_4 = (1/35)r⁴D⁴ f.
```
With formal derivative jets `f1=f',f2=f'',f3=f''',f4=f''''`, multiply by `r⁴` to avoid any division at the axis:
```
J2=r⁴D²f = r² f2-r f1
J3=r⁶D³f = r³ f3-3r² f2+3r f1
J4=r⁸D⁴f = r⁴ f4-6r³ f3+15r² f2-15r f1.
```
Then `r⁴ f_0=6J2+4J3+(2/5)J4`, `r⁴ f_2=4J3+(4/7)J4`, `r⁴ f_4=(1/35)J4`. The polynomial identities simplify EXACTLY to the **actual original `profiles()` source formulas**:
```
r⁴ f_0=(2/5)(r⁴ f4+4r³ f3)
r⁴ f_2=(4/7)(r⁴ f4+r³ f3-6r² f2+6r f1)
r⁴ f_4=(1/35)(r⁴ f4-6r³ f3+15r² f2-15r f1).
```

### Exact interface to the EXISTING conservative source primitives
Reuse `KSW668F8OriginalTTSourcePrimitiveJetExact.agda` (source-written earlier) and the primitive identities already checked in XXXV. With `G_l=f_l/r^ell`, the actual weighted source densities are `W_0=r²G0`, `W_2=r^6G2`, `W_4=r^10G4`. The new origin-safe finite algebra proves
```
r² W_0=r⁴ f_0,       W_2=r⁴ f_2,       W_4=r²(r⁴ f_4).
```
The original primitive integration identities are `P0'=W0`, `P2'=W2`, and **`P4'+27r²f=W4`**. Together, these give a concrete source-level chain from original Cartesian TT differentiations to the original finite-volume source integral, including the indispensable ell4 rest term. They DO NOT assert that radial multiplication commutes with a separately chosen finite-difference tensor derivative, nor license division by r at r=0 without smoothness/limit witnesses.

### Implementation, verification and interpretation
New `DASHI/Physics/Gravity/KSW668F8CartesianTTToOriginalRadialSourceJetsExact.agda` implements the original Cartesian yy tensor polynomial, second angular chain-rule factor, Legendre decomposition, regularity-safe polynomial jet identities, comparison to all three unchanged source profiles, and direct weighted-source identities importing the original primitive owner. Imported into existing `KSW668F8SameObjectWeylAuthorityBoundary.agda` and thus original KSW/TOE graph.

`scripts/test_ksw668_f8_cartesian_tt_radial_differential_weld.py` independently differentiates an arbitrary symbolic radial `F((x²+y²+z²)/2)` four times using the true Cartesian TT polynomial, azimuthally averages, derives all three profiles, crosschecks actual original source primitive derivatives (including ell4 remainder) and confirms all three no-division weighted transfers. **16/16** independent local symbolic checks PASS; additionally two negative controls confirm that omitting the `D²`/`D³` terms falsely changes ell0/ell2.

**G1 status:** the original smooth Fourier/real-space **source handoff** from the fourth-order TT yy generator to exact effective-shell FV source inputs is now verified at the symbolic differential/algebra level for radial smooth f. The Agda theorem is finite rational jet algebra, **not** a pinned-kernel smooth-calculus theorem. The actual full Cartesian tensor-to-scalar-FV **evolution** commuting diagram, discrete TT preservation through radial shell projection/axis closures, weak-Israel `P,M,U` wall/gauge and electric-Weyl pointwise error estimate remain OPEN.

**G2–G6:** G2 joint SAT boundary energy OPEN; G3 moving warp/normal/radial SSPRK3 + uniform CFL OPEN; G4 moving-domain high Sobolev to both-Weyl trace OPEN; G5 independently convergent dr,dy,dt full receiver and outside-cone controls OPEN; G6 same original matter source, retarded tensor FIO and physically calibrated detector OPEN. Keep source authorship, Caldwell–Langlois/Thorne prior art and user-directed max-cut distinct. No ESD edits or Monster/369 gravity theorem claims.


## Maximum-cut XXXVII — exact original FV reconstruction **with origin trace** and SSPRK3 stage naturality

**Most significant new cut:** The XXXVI smooth Cartesian TT → actual three source modes/finite-volume masses is not yet an operator-level discrete evolution theorem. Inspecting the ORIGINAL `scripts/ksw668_f8_tt_multipole.py:stage` radial stencil identified an exact and previously hidden requirement: **the full regularized origin trace V0 is indispensable** for reconstructing the original evolved `H_l=(r/eps)^l V_l`, for ell=2,4.

The original effective-dimensional FV operator at first interior index j=1 in grid units is
```
(L_d V)_1 = cp_(d,1)*(V_2-V_1) - cm_(d,1)*(V_1-V_0),
d=3+2ell.
```
Write `lambda=(h/eps)^ell`, `H_1=lambda V_1`, `H_2=2^ell lambda V_2`. Its **exact induced physical radial operator**, including the origin, is
```
lambda (L_d V)_1 =
  cp_(d,1)*(H_2/2^ell-H_1)
  -cm_(d,1)*(H_1-lambda V_0).
```
This is source-written in new `KSW668F8AugmentedOriginRadialFVIntertwinerExact.agda` and independently verified with exact Fractions across all three original d=3,7,11 dimensions and every numerical row. For j>=2, the induced physical stencil is
```
(jh/eps)^ell (L_d V)_j =
   cp_(d,j)*[(j/(j+1))^ell H_(j+1)-H_j]
  -cm_(d,j)*[H_j-(j/(j-1))^ell H_(j-1)].
```
This is a **positive EXACT discrete operator-level commuting diagram** between original regularized FV and its induced physical harmonic radial lift, but only when the regularized origin state is retained. The physical `1/h²` factor is common to both sides. It does not assert that an independently chosen Cartesian 3D tensor FV operator agrees with the induced one.

**Sharp same-reconstructed-field negative control:** For ell>0, changing `V_0` does not change ANY physical node `H_j` when `V_j=0` for j>=1; `H_0=0` regardless of `V_0`. Yet if `V0=1` and all later V_j=0, at grid h=eps=1 the original induced radial force at j=1 is
```
ell=2, d=7:  cm_(7,1)=7/1093;
ell=4, d=11: cm_(11,1)=11/88573.
```
Thus there is **no closed local FV operator on these H samples alone** reproducing the original solver; it must carry V0 or an equivalent origin derivative jet. More generally the exact first-shell defect from using an incorrect origin trace is
```
delta radial force = [cm_(d,1)/h²] * lambda * (V0-V0_assumed).
```
A separate arbitrary-interior ratio theorem gives the exact defect as two face-weighted reconstruction ratio errors. This supplies a concrete, numerical-source-independent G1/G5 error target.

**Stage and time-step compatibility:** The original normal_order=3 semidiscrete U/P/M formulas are linear in their fields and SAT target when geometry `b(T),v(T)`, source amplitude and mesh are fixed per RK stage. New exact rational lemmas prove homogeneous lifting of `dU`, `dP`, `dM`, warp force `-3(P-M)/(2z)`, lower weak-Israel M SAT `2(1-v)(target-M)/dy`, and upper P SAT `-2(1+v)P/dy`, given the SAME spatial multiplier on fields, radial force and source. The separately new `KSW668F8SSPRK3RadialLiftNaturalityExact.agda` proves homogeneous scalar linear-source Shu-Osher SSPRK3 for **time-varying** stage coefficients `a0,a1,a2`. It does **not** prove the entire original coupled matrix intertwines without its original source, boundary and origin conditions, and gives **no stability/CFL theorem**.

**Local checks:** independently executed **1,232/1,232** exact rational radial/FV/stage-reconstruction checks plus **250/250** exact SSPRK3 stage-composition checks (1,482 total). Committed `scripts/test_ksw668_f8_augmented_origin_fv_intertwiner.py` and `scripts/test_ksw668_f8_ssprk3_radial_lift.py` cover these aspects. The exact first-shell origin coefficients are recomputed from the *same original* `FV.d7Minus, FV.d11Minus` and analytic shell volumes; no alternative FV scheme was introduced. Both modules imported by `KSW668F8SameObjectWeylAuthorityBoundary.agda` through original KSW/TOE graph. **Agda pinned kernel NOT RUN**, so rational source-written theorems await typechecking.

**Gate reassessment:**
- **G1:** Original radial-harmonic *discrete induced operator* with augmented origin trace now **closed at exact rational-algebra level** for radial rows. The missing full 3x3 tensor-Cartesian projector/induced-FV/gauge and original moving physical Weyl receiver identification remain **OPEN**. Unlike the XXXII naive d=3 radial FV counterexample, this new scheme is precisely the conjugate of the ORIGINAL effective-dimensional FV and carries V0 explicitly.
- **G2:** Original semidiscrete weak-Israel SAT **linear scaling** established algebraically; coupled moving boundary energy, source dependence and pointwise geometric defect remain OPEN.
- **G3:** Scalar time-varying SSPRK3 **reconstruction naturality** established algebraically; fully discrete weighted stability/CFL/outer closure still OPEN.
- **G4:** Moving warped-boundary high-Sobolev original source-to-both-electric-Weyl trace estimate OPEN.
- **G5:** Exact origin and interior reconstruction defects identified; uniform dr/dy/dt and receiver convergence/open-cone negative control remain OPEN.
- **G6:** Actual Einstein–matter source/retarded FIO/calibrated detector evidence OPEN.

**Next highest-alpha step:** use the *actual original* `(V0,U,P,M)` augmented radial state, the conserved finite-volume shell/Green form, and the moving SAT stage operator to prove a **coupled weighted semidiscrete radial/normal energy bound including the origin trace**, then a quantitative high-derivative receiver estimate. Do not substitute unrelated geometric metrics or a source-changing FV reinterpretation. Preserve original DASHI/Caldwell–Langlois/Thorne attribution and user-directed research distinction. No ESD edits, no Monster/369 physical equivalence, no graviton detection claim.


## Maximum-cut XXXVIII — actual normal_order=3 SBP2 moving weak-Israel boundary energy (2026-11-17)

**Original owner inspected:** `scripts/ksw668_f8_tt_multipole.py:stage()`. For `normal_order=3`, the normal derivative of both `P,M` is forward one-sided at lower y, backward one-sided at upper y, centered interior. The characteristic normal principal equations have coefficients `a=1+v`, `-b=v-1` where `b=1-v`. The lower M SAT is `+2b(target-M0)/dy`; upper P SAT is `-2a PN/dy`. The exact diagonal SBP2 quadrature is `H_y=dy diag(1/2,1,...,1,1/2)` (for at least two y nodes).

### G2: genuinely exact finite normal-energy boundary result

For the `normal-only` characteristic energy `E_char=1/2 Σ_i H_i(P_i²+M_i²)`, the original SBP2 derivative and both original SATs give precisely the following **boundary contribution** to its time derivative, for arbitrary rational `v,P0,M0,PN,MN,target`:
```
B = -a/2*(P0²+PN²)
    -b/2*(MN²+(M0-target)²)
    +b/2*target².
```
This is an exact sum-of-squares identity. If `-1<v<1`, then `a,b>0` and the first two terms dissipate, while the final term supplies the boundary source injection. The inequality follows from the square signs; it is **not an Agda order theorem**. No continuum or infinite-grid limit is assumed for this finite SBP2 algebra.

At the ORIGINAL `t=4/3` rational slice, `v=-3/5`, `target=P0/4-5S/4` with `S=amp*source`, an exact second square-completion gives
```
B = -(4/5)(M0-target)²
    -(3/20)(P0+5S/3)²
    +(5/3)S²
    -(1/5)PN² -(4/5)MN².
```
In particular **`B <= (5/3) S²`** at this slice. This cap uses the actual weak-Israel source coefficient, not a source-free or strongly enforced wall. The general real moving-wall `v(t)` source cap, once `v<0` and the exact Israel `target=((1+v)P0-2S)/(1-v)` is supplied, has the formal completed-square form
```
B = [v(1+v)/(1-v)]*(P0-S/v)²
    -(1-v)/2*(M0-target)² - S²/v
    -(1+v)/2*PN² -(1-v)/2*MN².
```
An Agda real/rational order proof with bounded v(t), nonzero denominators and normalization of source to the actual geometry is STILL OPEN. In particular the factor `-1/v` requires a lower bound for `|v|` over the simulation time range. The formula has been derived algebraically but is NOT a new Agda theorem.

The finite SBP2 face sum telescope and general boundary algebra are implemented in `KSW668F8MovingSBP2SATBoundaryEnergyExact.agda`, reusing the original moving Neumann/SBP owners. The slice source cap has separate exact rational proofs there.

### G3: actual bulk terms that prevent premature global energy closure

The original radial FV Green identity cancels the radial force against the radial gradient energy only when the **moving shift** is accounted for. Since `Udot=(P+M)/2+v(P-M)/2`, the residual per radial face is exactly
```
A_face * v * delta_r U * delta_r(P-M).
```
The original warp force `F_warp=-3(P-M)/(2z)` also has nonzero characteristic-power contribution in conventional `(P²+M²)/4` energy:
```
(P+M)/2 * F_warp = -(3/4) z^-1 (P²-M²).
```
Both are source-written Agda exact polynomial identities in the same module and **cannot be discarded**. The first suggests a mixed/shifted moving-energy symmetrizer; the second requires the actual `z^-3` bulk norm and its time/space-varying Jacobian, rather than freezing the warp factor. Additional original outer radial Dirichlet/normal closure and stagewise geometric coefficient changes require inclusion. Hence the present finite normal boundary SOS **does not close G3 or the joint radial-normal G2 stability**.

### Verification and provenance

Exact-Fraction regression `scripts/test_ksw668_f8_moving_sbp2_sat_energy.py` checks original one-sided/centered SBP2 operators with 2,3,4,6,12 normal nodes at arbitrary dy/v, lower/upper exact SATs, source square completion, radial shift and warp identities. **1,500/1,500 independent exact-rational checks PASS**. New module imported through `KSW668F8SameObjectWeylAuthorityBoundary.agda` into the original KSW/TOE graph. **Pinned Agda kernel NOT RUN; source-written proofs still require typechecking.**

**Updated gate priorities:** G2 original SBP2/SAT normal boundary source cap is **closed as finite algebra**, but full coupled moving radial/normal boundary energy still OPEN. G3 **next cut**: construct the time-dependent `z^-3` weighted radial+normal symmetrizer including the origin-augmented V0 state, shift, warp, SAT source and time-varying geometry; then prove a mesh-uniform semidiscrete bound before any SSPRK3 CFL acceptance. G4 higher Sobolev dual Weyl trace, G5 independent three-axis convergence and G6 physical matter/FIO/detector remain OPEN. Original sources, Caldwell–Langlois/Thorne and relevant SBP prior art retain attribution; no ESD edits, no unrelated physics identification or graviton detection.


### XXXVIII continued — ACTUAL z^-3 weighted SBP2 + source SAT composed identity

The earlier XXXVIII normal energy identity used the unweighted diagonal SBP2 norm. This is a correct discrete principal-boundary identity but **not** the full original AdS5 energy, whose spatial normal measure includes the changing original warp weight `w_i=(b+i*dy)^(-3)`. Directly deriving the weighted original endpoint/centered stencil yields, for every finite node list,
```
Σ_i H_i w_i x_i (D_y x)_i
 = [w_N x_N² -w_0 x_0²]/2
   + (1/2) Σ_{i=0}^{N-1}(w_i-w_(i+1)) x_i x_(i+1).
```
The last term is an exact **bulk weight commutator**; no assumption of constant w is permitted. Even with descending positive weights, it is sign-indefinite (two exact examples +1/2 and -1/2).

For the original P/M characteristic speeds `a=1+v`, `v-1`, define
```
C_P=(1/2)Σ_faces (w_i-w_(i+1)) P_i P_(i+1),
C_M=(1/2)Σ_faces (w_i-w_(i+1)) M_i M_(i+1).
```
The exact **warp-weighted normal principal+SAT** balance is
```
B_w = w0[-a/2 P0² -b/2(M0-target)²+b/2 target²]
      +wN[-a/2 PN² -b/2 MN²]
      +a C_P +(v-1) C_M,     b=1-v.
```
At original `v=-3/5`, `target=P0/4-5S/4`, this becomes
```
B_w = w0[-4(M0-target)²/5 -3(P0+5S/3)²/20 +5S²/3]
      +wN[-PN²/5 -4MN²/5]
      +(2/5) C_P -(8/5) C_M.
```
**This is the correct G2/G3 seam for the weighted NORMAL operator.** The signed source cap by itself has an interior weight-commutator remainder; controlling it requires an estimate on weight variation, original radial/normal energy, the moving z^-3 Jacobian/time derivative, and warp/shift power. No uniform all-grid SSPRK3 energy or both-Weyl estimate has been established.

New `DASHI/Physics/Gravity/KSW668F8WarpWeightedSBP2CommutatorExact.agda` contains the exact face formula, arbitrary finite-list telescope, signed negative control, composed full weighted SAT completed square and original t=4/3 source slice. It imports and reuses the prior XXXVIII boundary-energy owner, and is attached through the existing F8/KSW/TOE authority. Independent `scripts/test_ksw668_f8_warp_weighted_sbp2_commutator.py` verifies the actual rational warp weights for multiple normal-grid lengths and arbitrary original b,dy. **320/320 full-grid exact-Fraction checks and 300/300 additional weighted-source-composition checks passed locally**, plus sign controls. Pinned Agda kernel still not run.

**Immediate next mathematical priority G3:** establish a mesh-independent bound on `C_P,C_M` in terms of weighted bulk energy, including the first/last half-weights; explicitly account for `w_T` when b(T) moves and the original `-3(P-M)/(2z)` force and `v Δ_r U Δ_r(P-M)` transport. The current result is an exact signed ledger, not unconditional dissipation. G4–G6 remain unchanged OPEN. Source and mathematical attributions preserved.


## Maximum-cut XXXIX — true moving-weight/warp cancellation and mesh-independent normal-energy precursor (2026-11-17)

**Reuse and correction:** Inspected the original `scripts/ksw668_f8_tt_multipole.py:stage()`, the actual warp `-3(P-M)/(2z)`, the centered/endpoint `normal_order=3` SBP2, the existing XXXVIII `z^-3` commutator, and the moving brane `b(T)=1/t, v=b_T=-1/sqrt(1+t²)`. **Keep one energy normalization throughout:** `E_char=(1/2)sum_i H_i w_i(P_i²+M_i²)` with `w_i=(b+i*dy)^(-3)`. An earlier local warp-power formula `-3(P²-M²)/(4z)` was for a **quarter-normalized energy**. For THIS half-normalized energy used in XXXVIII, its actual power is **`-3(P²-M²)/(2z)`**; using the quarter coefficient in the coupled energy ledger would be an erroneous factor of two. The correction does not change the previous finite normal SBP boundary/SAT squares.

### Exact cancellation: geometry determines the symmetrizer
With `a=1+v, c=1-v`, the continuous-weight bulk-normal terms are
```
normal weight gradient:  +(3/(2z)) [a P²-c M²]
warp forcing power:    -(3/(2z)) [P²-M²]
moving weight d/dT:    -(3v/(2z)) [P²+M²]
SUM:                    0.
```
The cancellation is **exact for arbitrary rational P,M,v,1/z**, provided the original moving-geometry derivative `b_T=v` and the formal `w_T=-3v w/z` chain rule hold. The existing original slice `t=4/3` has `db/dt=-9/16`, `dT/dt=15/16`, `v=-3/5`, verifying `db/dt=v(dT/dt)` in exact rationals. The full all-t smooth calculus equality `b_T=v` is independently elementary from `T'(t)=sqrt(1+t²)/t²`, and is not a newly Agda-kernel-checked analytic derivative theorem.

### Exact original DISCRETE remaining defect

Define `C_X=(1/2)sum_faces (w_i-w_(i+1)) X_i X_(i+1)` and `J_X=dy sum_nodes nu_i w_i/z_i X_i²`, with endpoint SBP weights `nu_0=nu_N=1/2`, `nu_i=1` interior. The actual original weighted normal principal + original SAT + warp forcing + moving weight power satisfies the exact semidiscrete ledger
```
E_char' |_(normal+warp+moving weight)
 = B_source_diss
   + (1+v)*(C_P-(3/2)J_P)
   -(1-v)*(C_M-(3/2)J_M).
```
`B_source_diss` is the XXXVIII original weighted completed-square boundary expression. Hence **all smooth bulk warp terms cancel**, leaving only a precisely named discrete normal product-rule/quadrature defect. A finite face identity proves
```
(1/2)(w_i-w_(i+1)) X_i X_(i+1)
 =(1/4)(w_i-w_(i+1))(X_i²+X_(i+1)²)
  -(1/4)(w_i-w_(i+1))(X_(i+1)-X_i)².
```
This isolates the derivative-square term (sign depends on characteristic speed) and quadrature mismatch.

### New mesh-independent estimate (conditional; analytic/order proof not yet in Agda)

Let `beta=b(T)>0`, `h=dy`, and `0<h<=beta`. The actual solver enforces `dy<=.03`, `final_t<=20`, and `beta=1/t>=.05` throughout its original interval, so this geometric mesh condition holds. Exact rational polynomial certificate for `s=h/z_i in [0,1]`:
```
9(1+s)^3-(3+3s+s²)^2
 =s(9+12s+2s²+s²(1-s)) >= 0.
```
Consequently for the actual descending warp weights `w_i=z_i^-3`,
```
(w_i-w_(i+1))² beta² <= 9h² w_i w_(i+1).
```
By `2|ab|<=a²+b²`, summing edges against the SBP half-weight endpoints yields
```
|C_X| <= (3/beta) E_X,
E_X=(h/2)sum_i nu_i w_i X_i².
```
Also `0<=J_X<= (2/beta) E_X`. Thus for `-1<v<0`,
```
|(1+v)(C_P-3J_P/2)-(1-v)(C_M-3J_M/2)|
 <= (12/beta)(E_P+E_M).
```
This is an **actual mesh-independent semidiscrete estimate for the normal + warp subsystem**, but it does not control the retained original **radial FV force, moving radial shift, radial outer closure, source-to-trace higher derivatives or SSPRK3 amplification**. It is deliberately a conservative bound; the exact defect offers a possible sharper smooth-field/truncation route.

### General original Israel source cap, not restricted to t=4/3

For any rational `v`, let `a=1+v, c=1-v`, `S=amp*source`, and `target` obey the exact original source equation `c*target=a*P0-2S`. The new **division-free polynomial** identity in `KSW668F8MovingWarpEnergyCancellationDefectExact.agda` factors the general lower-wall source:
```
c*v*B_lower
 =a(v P0-S)²-c S²-(c² v/2)(M0-target)²
 +(v/2)(c target-a P0+2S)(c target+a P0-2S).
```
The last term vanishes for the original target. When `-1<v<0`, this is equivalent to the signed completed square
```
B_lower = a*v/c*(P0-S/v)²
          -c/2*(M0-target)² -S²/v
       <= -S²/v.
```
The weighted lower-wall source cap is therefore `w0*(-S²/v)`; with the original `v=-1/sqrt(1+t²)` and `w0=t³`, this is `t³ sqrt(1+t²) S²`. An Agda rational **order** proof of the inequality and an analytic all-t smooth brane-parameter proof are still OPEN, although the unconditional polynomial certificate is source-written.

Combining these ingredients gives the finite normal/warp **conditional** differential inequality
```
dE_char/dT |_(normal+warp) <= 12 E_char/beta + w0*(-S²/v)
```
for `-1<v<0,0<dy<=beta`, with the original source target, before adding radial forcing and stage stepping.

### New source/code acceptance

- New `DASHI/Physics/Gravity/KSW668F8MovingWarpEnergyCancellationDefectExact.agda`: exact original continuum-term cancellation, true half-energy normalization, discrete residual factorization, face product-rule defect, envelope polynomial, all-v source SOS polynomial, and rational `b_T=v` slice check. Reuses XXXVIII weighted SBP2/SAT owners and is imported through `KSW668F8SameObjectWeylAuthorityBoundary.agda` into the canonical KSW/TOE graph.
- `scripts/test_ksw668_f8_moving_warp_energy_defect.py`: **3,124/3,124** exact Fraction checks across 2,3,4,7,13 normal nodes, original `z=b+i dy`, true warp/time/source SAT, operator residual, mesh-independent commutator bound and face polynomial envelope.
- `scripts/test_ksw668_f8_moving_israel_source_cap.py`: **1,500/1,500** exact Fraction general-v source certificate and completed-square inequality checks.

**Pinned Agda kernel NOT RUN** (the model environment has no pinned Agda executable); arithmetic proof source and mathematical order bounds must not be conflated with kernel acceptance. Existing original source, DASHI and external Caldwell–Langlois/Thorne/SBP attributions retained. No ESD edits or spurious physical equivalence.

### Updated G1–G6 blockers

G1 original finite source, origin-augmented radial lift and restricted geometry-to-Weyl weld retained; full tensor-gauge discrete compatibility OPEN. **G2** all-v original moving-Israel normal-source cap locally closed algebraically, but full radial+normal energy OPEN. **G3** normal+warp **mesh-independent** semidiscrete energy precursor established under the solver's mesh/geometry domain; fully coupled moving-radial FV energy, SSPRK3 time-discrete CFL and outer closure OPEN. **G4** moving high-Sobolev both-Weyl trace OPEN. **G5** independent dr/dy/dt convergence and outside-cone control OPEN. **G6** Einstein-matter/retarded physical FIO/calibrated detector OPEN.

**Next max-cut:** include radial first/outer-cell face energy, original `U_T=(1+v)P/2+(1-v)M/2`, moving (v,\Delta_rU\,\Delta_r(P-M)) shift and radial+normal cross terms in a single weight norm. The origin-augmented V0 carrier and actual 3/7/11 shell weights must remain attached. Only then attempt an energy-driven SSPRK3 CFL and higher-Weyl estimates.


### XXXIX second high-alpha cut — normal-gradient constraint is SAT-driven, not bulk-generated

Reusing the SAME original `stage(U,P,M,...normal_order=3)` (not an assumed continuum wave system), define `W=(P-M)/2` and the discrete geometric compatibility defect `Q=W-D_y U`. The original stage equations are
```
Udot=(1+v)P/2 +(1-v)M/2,
Pdot=(1+v)D_y P + F +SAT_P,
Mdot=(v-1)D_y M + F +SAT_M,
F=L_r U-3(P-M)/(2z).
```
Because `v=v(T)` is independent of the normal grid coordinate and the exact **same** centered/endpoint SBP2 `D_y` is used for both characteristic derivatives, `D_y Udot=[(1+v)D_y P+(1-v)D_y M]/2`. The common bulk force `F` cancels from `(Pdot-Mdot)/2`. Therefore
```
Qdot=(SAT_P-SAT_M)/2,
interior: Qdot=0,
lower boundary: Qdot=-(1-v)(target-M_0)/dy,
upper boundary: Qdot=-(1+v)P_N/dy.
```
This is an **exact pointwise semidiscrete constraint propagation theorem** in original stage algebra. It implies that if `Q=0` initially on interior nodes and the same operator is used throughout the stage, the bulk evolution does not independently generate new `Q` there. It does **not** mean that the SAT boundaries enforce `Q=0`, and it is not a fully discrete nonlinear/time-dependent propagation or Weyl tensor gauge theorem. A nontrivial source can generate boundary constraint residuals which must be controlled by the coupled energy and trace estimate.

The XXXVIII original radial shift term admits the exact decomposition
```
v A_face Δ_r U Δ_r(P-M)
 =2v A_face Δ_r U D_y(Δ_r U)
  +2v A_face Δ_r U Δ_r Q.
```
Here `D_y Δ_r U=Δ_r D_y U` holds for the tensor-product first differences at each four-corner cell (a new rational theorem). The first contribution is an **SBP2-normal weighted radial-gradient face flux/commutator**, not an uncontrolled second radial derivative; the second is precisely the SAT-driven normal-gradient constraint error. This offers a stronger coupled symmetrizer route than a naive inverse-estimate of `Δ_r(P-M)`, which could introduce a divergent `1/dr` constant.

**Implementation:** new `KSW668F8NormalGradientConstraintSATPropagationExact.agda` supplies all three original stage identities, interior and lower/upper SAT production, tensor-product four-corner commutation, and exact shift decomposition; imported by the existing `KSW668F8SameObjectWeylAuthorityBoundary.agda` in the KSW/TOE graph. `scripts/test_ksw668_f8_normal_gradient_constraint.py` validates the native SBP2 full-grid algebra, actual SAT locations, and signed shift decomposition in **2,500/2,500** independent Fraction checks. This arithmetic result is **source-written Agda, pinned Agda kernel NOT RUN**.

**Next highest-alpha coupled G3:** assemble `E_char +E_radial` with the original effective-d shell volumes and `z^-3` normal weight; apply the exact `Q` identity to the radial-shift term and the XXXVIII/XXXIX weighted normal SBP2 results to the derivative of every radial-face gradient. Prove nonpositive/controlled radial-origin and outer-face terms with the unchanged native Dirichlet closure. Derive a trace estimate for SAT-driven `Q` at both normal endpoints without an inverse power of `dr`, then a uniform coupled semidiscrete Gronwall bound. A fully time-discrete SSPRK3 CFL, higher-Sobolev dual-Weyl trace and independent dr/dy/dt convergence remain open; no physical G6 detector witness introduced.


## Maximum-cut XL (2026-11-18) — YM S³ vs S3/C3 cross-pollination, positive normal donor and original radial obstruction

**Source readback:** `DASHI/Physics/YangMills/YMClayRationalS3DegreeFifteenInvariantCertificateExact.agda` (independent YM branch; 11 degree-15 quaternion-sphere invariant moment certificates); default-branch `DASHI/Foundations/TernaryPermutationS3LawsExact.agda`, `DASHI/Foundations/PolynomialC3S3OrbitSamplingProjectionExact.agda`, `scripts/check_polynomial_c3_s3_reynolds_character_exact.py` and `Docs/research/zipf_ternary27_s3_c3_orbit_heaps_crosspollination_20261028.md`; plus original F8 `scripts/ksw668_f8_tt_multipole.py`, d3/d7/d11 radial FV and XXXIX normal energy. **Do not identify** SU2 unit quaternion S³, finite permutation group S3, C3 cyclic subgroup or physical F8 angular S²/S¹.

**Real positive reuse (G2/G3):** the original moving normal/warp/SAT block is mode-independent as a formula once radial source and source amplitude are supplied. Reuse one universal generic `map3 f` theorem for all six source-owned S3 mode relabelings, and a C3 rational Reynolds projector `(x0,x2,x4)↦(mean,mean,mean)`, idempotent. Apply XXXIX single-mode `|R_ell,j|<=12 E_ell,j/b` with each mode's OWN positive radial FV shell volume `W_(3+2ell,j)`. Sum to obtain
```
|Σ_(ell,j) W_(3+2ell,j) R_(ell,j)|
 <=12/b Σ_(ell,j) W_(3+2ell,j) E_(ell,j),
ell=0,2,4, 0<dy<=b(T), -1<v<0.
```
This extends the normal+warp bound to the original **entire three-mode, all-radial-node direct sum** while deliberately EXCLUDING radial forcing, moving radial shift and normal-gradient SAT constraint coupling. Agda source-written algebraic weighted aggregation/positive shell mass is NOT an Agda kernel-checked inequality. There is proof-schema compression (three otherwise duplicated normal-block proofs → one generic mode-index proof), not a reduction of the actual simulation's three radial operations.

**Exact symmetry BREAKING (mandatory acceptance firewall):** the original radial origin stencil in grid units is `diag(6,14,22)`. Its C3-Reynolds invariant mean coefficient is 14, and its irreducible deviations are `diag(-8,0,8)`. Under mode-label cycle R,
```
[L_origin,R](x0,x2,x4)=(-8 x2,-8 x4,16 x0) !=0
mean(L_origin x)=14 mean(x)+(8/3)(x4-x0).
```
The true first-shell mass triple at h=1 is `(1/24,1/896,1/22528)`: rotating the physical F8 fields **without** the dimension-dependent masses does not preserve their weighted energy. The actual first interior radial coefficients also differ: (27/13,3/13), (5103/1093,7/1093), (649539/88573,11/88573). Hence C3/S3 is a mode-*relabeling* symmetry of the COMMON normal formula, not a symmetry of the FULL physical evolution; source physics must retain distinct effective dimensions and original FV coefficients.

**YM S³ relevance:** signed-permutation orbit averaging can compress a genuinely invariant polynomial proof (as in YM degree15's 11 invariants); it cannot establish pointwise F8 quadratic-form positivity from its average. The rational unit S³ polynomial `q0²-q1²` already has both +1/-1 witnesses. A later energy SOS/invariant cut may use YM's *certificate pattern* only after verifying a true invariance of the native weighted state. Do NOT import YM's quaternion measure as the F8 angular measure.

**New committed source:** `KSW668F8C3S3ModeReynoldsRadialObstructionExact.agda`, `KSW668F8ThreeModeWeightedNormalEnergyReynoldsExact.agda`, `scripts/test_ksw668_f8_c3_s3_mode_reynolds.py`, canonical F8 authority imports, and [full source crosswalk](KSW668F8C3S3YMReynoldsCrosswalkMaxCutXL20261118.md). Independent local exact-rational regression **4,556/4,556 PASS**; pinned Agda kernel **NOT RUN**.

**Next concrete G3 theorem:** assemble original **radial-gradient + characteristic** full time-dependent weighted energy, not merely the normal direct sum. Use source XXXIX normal-gradient constraint `Q=(P-M)/2-D_yU` to rewrite moving radial shift as normal SBP2 face + Q defect; include exact origin V0, radial outer Dirichlet, all-mode unequal shell volumes and original lower weak-Israel source cap. Prove the Q boundary trace bound with no growing inverse mesh constants; then uniform semidiscrete Gronwall, then SSPRK3 CFL, then G4/G5 receiver derivatives and both-Weyl convergence. G1 physical tensor-gauge evolution, full G2/G3, G4, G5 and G6 remain OPEN. Keep original DASHI/YM/C3 authorship, no ESD edits, no unrelated physical group identification.


## XLI reconciliation — native discrete-to-wave / geometry owners (2026-11-20)

Recovered #1520 original coupled symmetrizer owner unchanged (commit 671517442bf7); imported into F8 authority in 55feb68bd01e. Do not reopen the radial-shift trace as prerequisite to basic energy: a=(1+v)/2,c=(1-v)/2, Udot=aP+cM gives exact radial Green cancellation. Mode4 weighted split has the donor semidiscrete homogeneous E'<=5E and characteristic source lift; mode3 retains its own normal derivative and has additional a(1+v)(CP-3JP/2)+c(v-1)(CM-3JM/2), bounded by 12E/b under the earlier mesh condition. Thus mode3 homogeneous E'<=(5+12/b)E by the donor algebra and existing commutator bound; combined executable regression still pending. Do not apply the half-energy source-only cap to this different symmetrizer: use donor lift and volume source budget. Mode4 receiver convergence previously failed.

Source-read native owners: Docs/WaveAlgorithmFormalism.md, WaveAlgorithmLift, ShiftDiscreteWaveEnergy, ShiftSpatialLaplacian, ShiftWaveRefinementSeam, Core/SymmetryResolvedFibreExact, Mathematics/LinearAlgebra/FiniteHodgeEnergyExact and Physics/Closure/FiniteHodgePhysicsCrossPollinationExact. Reuse their separation of norm, evolution, observation and refinement; integer-pair Euler and reflected three-point Laplacian are not F8 dynamics. Hodge finite adjoint pattern: native radial incidence B, positive shell mass W and face conductance A give -L=W^-1 B^T A B with outer fixed-zero node retained in B. This is the required native metric adjoint instantiation, not a new continuum Hodge assertion. ReopenableObserver is the correct interface for ell>0 physical nodal reconstruction with retained V0; full instance with nonzero scaling inverse and actual grid still pending. Preserve unequal mode masses; no C3 physical radial symmetry.

Next: exact assembled mode3 energy/source-lift audit on actual stage; then moving metric SSPRK3 matrix M_n^T H_(n+1) M_n <= (1+C dt) H_n using #1519 matrix-energy donor, with actual frozen-stage geometry chronology checked before claiming nonautonomous order. Higher Sobolev and full tensor observation/refinement defects remain open. #1512 original FIO geometric preflight retained; #1444 finite Hodge/covariance donor not a physical Weyl proof. Agda kernel NOT RUN; no new numerical convergence or physical claim.


## Maximum-cut XLII/XLIII — prior-art reconciliation and exact joint SAT discriminator (2026-11-20)

Reuse before construction: #1520 at ad109a01d80855bd20eca1efaa23d2a38343afad already supplies original mode-3 coupled semidiscrete E' <= (5+16t)E (dy<=b/4), sourced lift, interior physical constraint, all-order radial Sobolev hierarchy; mode-4 weighted split has separate constraint defect. XXXII already owns radial FV Green telescope, native shell weights, origin/outer Dirichlet and quadratic/quartic consistency; XXXVII owns augmented-origin induced FV and SSPRK3 naturality. Do not duplicate these. Original active radial matrix excludes fixed final node, as implemented by scripts/ksw668_f8_c3_weighted_operator_no_go.py. A1-A6 existing at construction level; arbitrary-N formal assembly, fresh full donor replay and canonical integration remain pending. Local SymPy is working verification per user instruction, not pinned Agda kernel acceptance.

### XLIII joint SAT discriminator

Reuse XXXIX Q=(P-M)/2-D_y U, Q_T=(SAT_P-SAT_M)/2 and #1520 XI left-null obstruction to U_T-only repair. With a=1+v,c=1-v, fixed U_T, equal characteristic SAT increments preserve Q. In the coupled characteristic energy, write k for the common increment multiplied by endpoint quadrature mass (positive warp weight suppressed). Lower flux F=(c²M²-a²P²)/4 factors as (cM-aP)(aP+cM)/4. Choosing k=(aP-cM)/2-beta(aP+cM), beta>0, yields F+(aP+cM)k/2=-beta(aP+cM)²/2; upper flux has opposite sign and k=-(aP-cM)/2-beta(aP+cM). This is a boundary energy/constraint algebra construction, NOT an accepted physical SAT replacement: on P=c,M=-a its dissipative square vanishes but original Israel residual aP-cM-2G=2ac-2G can be nonzero. Original source condition and outer incoming condition must remain independently controlled; no claim of consistent boundary PDE or convergence.

Local SymPy script scripts/check_f8_xliii_joint_sat_sympy.py: 49/49 assertions PASS (44 finite-grid SBP/nullspace/constraint checks n=3..13, of which 11 are elementary equal-increment checks, plus five symbolic boundary identities). No full donor replay, Agda kernel or physical convergence run in this round. Preserve original source ownership and prior negative controls.

### Updated priority and strict gates

1. G2: reconcile #1520 full coupled energy/source lift with canonical XXXII/XXXVII active domain and existing imports; replay original tests, avoid redundant construction.
2. G3: actual coupled moving-metric SSPRK3 CFL; joint SAT repair must preserve Q, original Israel/outer data and energy simultaneously, or provide quantitative residual bound. Common SAT candidate above is not sufficient.
3. G1/G5: use existing full tensor atlas and source projection; correct intrinsic E4 receiver to full spatial Laplacian (not axial second derivative alone); isolate source-cell, radial dispersion and receiver differentiation, then independent dr/dy/dt refinement and fine-box parity.
4. G4: mesh-uniform source and normal/time/radial high-Sobolev dual-Weyl trace, not merely radial powers.
5. G6: independent original t2 FIO theorem acceptance, same-action matter/backreaction and calibrated detector. All full-scope G1-G6 and pinned kernel remain OPEN. Prior three-grid receiver failed; no physical signal promotion.


## Maximum-cut XLIV — KKT cross-programme boundary projection (2026-11-20)

User prompted comparison with P/NP and 3-SAT. Distinguish Boolean satisfiability from numerical simultaneous approximation terms (SBP-SAT). The actual repair is continuous constrained quadratic algebra, not a 3-SAT instance. Reused proof pattern from BalabanKKTGramPseudoinversePositiveExact (Penrose/finite Gram) and FiniteRationalQuadraticDominationExact; Karp21SignedFrustrationBidiExact is relevant only to a future finite stencil-selection encoding, not a physical identification. No P=NP claim.

Original mode-3 Q=(P-M)/2-D_y U, wall aP0-cM0=2G, far P_N=0 define C(T)X=g(T). On the active positive-energy domain H, define J=H^-1 C^T (C H^-1 C^T)^-1 and Pi=I-JC. For full row rank C, C J=I; Pi is H-selfadjoint idempotent and Pi^T H Pi<=H. The projected RHS Xdot=Pi F+J(gdot-Cdot X) satisfies derivative(CX-g)=0. For homogeneous constrained X, correction has zero instantaneous H-work because X^T H J=0. Thus any original homogeneous semidiscrete bound on the same constrained domain transfers to the corrected RHS. Affine source work requires independent control.

scripts/check_f8_xliv_projection.py committed at 86f4149392f7e1a397677a2bfa97fc519f8b32c0: 114/114 grouped exact SymPy checks locally passed at t=4/3, v=-3/5,b=3/4, dy=1/16, n=3..8, radial spectral parameters lambda=1,22. Tests cover rank, right inverse, kernel projection, idempotence, H adjoint, Pythagorean decomposition, moving tangent and homogeneous zero-work, affine source. One further geometry assertion checked. These are finite normal slices with positive radial spectral parameters, NOT full original radial solver execution. Projection is a candidate nonlocal modified evolution, not the original weak SAT scheme or proven consistent continuum boundary enforcement. No Agda or physical convergence claim.

Next: arbitrary-grid rank and uniform Schur/trace source-lift bounds on native radial spectrum; quantify correction consistency/locality and compare to donor weak-SAT residual; incorporate time-dependent projector into actual SSPRK3 stage chronology with endpoint metric and source work; independently refine corrected full-Laplacian E4 and E5. All full G1-G6 remain open. SymPy is the working exact arithmetic verification method.


## Maximum-cut XLV — boundary-only Schur lift bound and nonlocality (2026-11-20)

Reuse XLIV KKT energy projection and Bałaban Gram positivity pattern; no new Booleans or physical identification. On original active normal/radial spectral carrier H=diag(lambda W,aW/2,cW/2), W_j=H_SBP,j z_j^-3, a=1+v,c=1-v, let E inject two boundary residuals into C=(Q,Israel,far). An explicit endpoint-supported right lift L has U=0, P0=M0=r0/(2v), PN=MN=rN, other entries zero. Thus C L=E exactly for v nonzero. This also proves full row rank for C: arbitrary Q can first be realized by P=Q,M=-Q,U=0, then repair its two boundary entries with L. J E is the H-minimum-norm lift; L^T H L-(JE)^T H(JE)=(L-JE)^T H(L-JE) PSD. Hence ||JE r||_H² <= h r0²/(8 b³ v²)+h rN²/(2 zN³), independent of lambda>0 and normal node count. On fixed finite original geometry interval this is uniform; radial spectral summation extends the algebra to native positive radial stiffness with weights. Not a high-Sobolev bound.

Moving C_T X has only wall component v_T(P0+M0). Weighted Cauchy-Schwarz gives |P0+M0|² <= (4b³/h)(1/a+1/c)||X||_H²; cancellation with lift bound yields ||J C_T X||_H² <= [v_T²/(2v²)](1/a+1/c)||X||_H². Original v=-1/sqrt(1+t²), v_T=t³/(1+t²)² gives coefficient t⁴/(1+t²)²<1. Analytic derivation; local matrix tests exercise constituent identities, not arbitrary moving-time integrations.

scripts/check_f8_xlv_schur.py committed f7ba7177f411de63812477d6d7c3231ac0af67ff; locally executed 104/104 exact SymPy assertions for n=3,4,5,8, h=1/16,1/32, lambda=1,22, original t=4/3. All 16 combinations show nonzero remote U_N response to lower-only KKT lift: discrete nonlocality, NOT proof of continuum acausality. Do not replace original hyperbolic solver on the strength of projection energy alone. Endpoint-local lift is feasible, but arbitrary use is not guaranteed energy-neutral; joint local energy-consistent boundary repair remains OPEN. No full native solver, Agda kernel, SSPRK3 or physical refinement executed this round.

Next priority: quantify local repair relative to original weak SAT and continuum boundary consistency; derive affine source work separately; retain global projection as certificate/comparator rather than causal propagation engine unless its remote effects are controlled. Then coupled moving-metric SSPRK3 CFL and corrected dual-Weyl independent refinement. All full G1-G6 remain open.


## Maximum-cut XLVI — reuse original affine source lift, preserve physical Q (2026-11-20)

Recovered actual source owners scripts/ksw668_f8_full_coupled_source_lift.py (mode 4), scripts/ksw668_f8_characteristic_constraint_maxcut.py (mode 3), Docs/physics/KSW668F8PhysicalConstraintRadialSobolevMaxCut20261115.md (section C), and DASHI/Mathematics/LinearAlgebra/AffineSpectralIndependenceQuadraticExact.agda (Bansal–Jiang quadratic-domination interface, not a solved gravitational SDP). Original nonhomogeneous mode-3 energy estimate already exists: Etilde' <= (6+16t) Etilde + ||F||_E²/2, dy<=b/4. Do not reopen this generic affine estimate as greenfield. The existing M-only lift homogenizes weak Israel but has Q(Lambda)=G chi/(1-v), not zero.

New candidate compact lift on same mode-3 equations: Lambda_U=0, Lambda_P=Lambda_M=L=(G/v)chi(y), chi(0)=1, chi(y_N)=0, v nonzero. Then Q(Lambda)=0, (1+v)L-(1-v)L=2G at wall, far P=0. On substituting X=Y+Lambda, homogeneous weak SAT and affine forcing F=(L,(1+v)D_y L-L_T,(v-1)D_y L-L_T). Radial force of Lambda_U zero; warp P-M cancels. Q(F)=0 for any common fixed D_y. Thus affine shift transports physical constraint exactly and is compactly supportable, without global KKT projection. Original homogeneous weak-SAT endpoint defect remains unchanged.

Fixed physical cutoff, bounded chi and derivative, and finite time interval with |v| bounded below supply a uniform normal forcing norm conditional on radial weighted G, G_T and first radial energy norm of G. This follows directly by triangle/Cauchy-Schwarz and native radial Green form; no high-order source proof implied. Do not confuse this with endpoint-only lift (whose derivative may scale as inverse h). Use original energy normalization from donor (a=(1+v)/2,c=(1-v)/2 in characteristic terms, full radial stiffness term); XLIV-XLV spectral surrogate metric used a different radial relative normalization and is not independently certified as donor energy.

scripts/check_f8_xlvi_affine.py at 3c81f4f60734d36cff7f038bcca1d99c47e2adf1: actually executed identical local SymPy source, 24/24 assertions PASS, n=3,5,8,13 on unit interval polynomial chi=(1-y)^4, t=4/3, rational sources. Not full original Numba stage replay or original compact TT source execution. Next: integrate same donor compact profile and actual radial source, measure parity against original stage, derive quantitative endpoint constraint residual bound or local energy-compatible weak SAT; coupled moving SSPRK3 and full Weyl convergence remain open. No Agda kernel claim.


## Maximum-cut XLVII — compact TT and dual-Weyl same-object audit (2026-11-20)

Existing compact TT producer scripts/ksw668_f8_fv_source_flux.py and original CartesianTTToOriginalRadialSourceJetsExact, OriginalTTSourcePrimitiveJetExact, angular atlas and conservative shell transfer already own source construction. Existing KSW668F8DualElectricWeylReadoutAlgebraExact owns legacy axial E4 and E5 arithmetic, and KSW668F8SameObjectWeylAuthorityBoundary imports these alongside geometry and stability owners. No new source generator needed.

Actual solver scripts/ksw668_f8_tt_multipole.py at ba8bd202 computed both derivxx and lapieces but E4 and tangent E4 consumed derivxx. For full spatial TT on flat conformal FRW, linear R_y0y0=-H_yy,etaeta/2 and Ric_yy=(H_yy,etaeta-Delta3 H_yy)/2 give E4=-(H_yy,etaeta+Delta3 H_yy)/(4t²). Existing E5 SMS formula unchanged (its separate source-free identification assumptions still apply). Corrected cancellation E5-2E4=(Delta3 H-H_eta)/t². Legacy axial cancellation remains valid only for its input formula. Commit e74a0c8fbd45e1eb3b2a74a9af0c45fb4c061d2d switches both intrinsic readouts to existing lapieces and preserves explicit legacy axial diagnostics at near and far receivers. No stage/source change.

Local SymPy executed 11 assertion checks: TT polynomial tensors, exact linear curvature arithmetic, corrected cancellation, axial discrepancy, three native multipole Laplacian identities. Negative control diag(-z²,z²,0) is TT with Hyy,xx=0 and Delta3 Hyy=2. This is general TT counterexample, not a claim this polynomial is the compact emitter. Actual edited solver not executed here, downstream legacy diagnostic consumers and Agda arithmetic owner not yet migrated. Preserve prior numerical receipts as legacy, do not relabel as corrected convergence. Next: audit downstream per-mode/readout consumers, run original source/solver with corrected E4, weld XLVI affine lift to actual mode3 source, and independently refine dr/dy/dT. G1 full geometric identification, G2 global boundary consistency, G3 CFL, G4 regularity, G5 convergence and G6 physical gates remain open.


## Maximum-cut XLVIII — per-channel full-spatial Weyl receiver integration (2026-11-20)

Default-branch solver blob 323954f2094da93a0d53acc4e831510f69faed52 already owns per-mode finite-difference/tangent temporal diagnostics, signed channel attribution and mode sum guards; current #1527 solver blob ab036497b281e361ce2e533b67453e03eb63f47c lacks that block. Default-branch consumers scripts/ksw668_f8_ternary_channel_drift.py, scripts/ksw668_f8_threegrid_signed_failclosed.py and scripts/test_ksw668_f8_ternary_receiver_weyl.py returned 404 on starting head 5a3f8a7a939f8ec3c4ca6c1d0bb567eb8599422f. Port ONLY the existing receiver diagnostic block and output keys, without replacing propagation, clock, radial/source or normal operators. Both per-mode intrinsic E4 routes now use lapieces, matching XLVII aggregate correction. Keep explicit axial legacy fields, including far receiver; add full-spatial operator provenance and second-temporal-derivative cancellation diagnostic. E5 unchanged. Existing mode-sum and temporal discrepancy guards retained.

Local scripts/check_f8_xlviii_modes.py: 22/22 exact SymPy assertions actually executed (both temporal readouts, all three channel cancellation and axial-delta identities, aggregate sums, per-channel temporal differences). This is symbolic receiver algebra, not an executed solver or convergence receipt. Direct local git ls-remote failed DNS; branch files retrieved via GitHub connector. No full solver replay or downstream integration test run. No Agda kernel claim. Prior results remain legacy; default-branch consumer port/replay, actual compact TT affine source integration, independent dr/dy/dT convergence and coupled CFL remain OPEN. Never mix legacy and corrected readouts in a refinement comparison. Code, test and this roadmap committed together.


## Maximum-cut XLIX — corrected refinement consumer provenance (2026-11-20)

Port default-branch existing signed channel and nine-grid factorial consumers and two regression owners, retaining their original parameters. Corrected receipt names are distinct (XLIX_corrected), and every new comparison must carry intrinsic_4D_weyl_spatial_operator=full_reconstructed_Delta3. Reject missing/legacy provenance, malformed/nonfinite channels and inconsistent sums at BOTH grids. Historical verify() remains explicitly legacy, not a corrected acceptance check; historical artifact presence not established on branch. Actual solver regression includes original per-mode legacy-to-corrected spatial difference and provenance checks. All physical acceptance flags remain false. No solver or source changes this cut.

Local Python execution: 8/8 synthetic guard tests passed against a locally extracted equivalent inspect/guard implementation (not byte-identical full committed consumer). Direct git ls-remote failed DNS again; NumPy, SciPy, SymPy 1.14 and Numba 0.65.1 import locally. Full actual solver and existing donor test execution not performed. Next run original nine named configurations with corrected provenance; compare time-halving and factorial signed per-channel changes, keep legacy data immutable. Integrate XLVI compact affine lift and bound endpoint residual, coupled SSPRK3 and G1-G6 remain open.


## Maximum-cut L — lossless corrected replay receipt (2026-11-20)

XLIX already landed at b566eb7; do not duplicate consumer ports. The corrected replay exporter still discarded most of the actual solver receipt, including near/far legacy axial fields, full spatial derivative components, both aggregate temporal routes, source and boundary geometry. Commit 93683c67f24af00683c89566dc6c8922ca2ede50 preserves the complete solver dictionary, validates the previously required keys, records requested mesh separately from realized step sizes, and adds receiver_receipt_schema=XLIX-full-spatial-v2. Existing corrected provenance guard and fail-closed physical acceptance remain unchanged. No solver/source/clock change and no historical receipt promotion. This is a source-level integration change; no new local numerical replay or regression receipt obtained this round. Actual nine-grid execution, checkpoint integration for native SSPRK3, affine source lift, independent convergence and G1-G6 remain open. Continue geometry-first; timeout must trigger bounded checkpointed execution rather than a mathematical failure claim.

### L follow-up — compilation and legacy-key regression (2026-11-20)

Concurrent lossless receipt changes at bc2e015e09a2f69eb3f80b39db72cb445a069d8d retained. Reinspection of solver blob 6f75288d6fdb1c1cb2b40096fd4bd5e78aa18238 confirms mode_E4_legacy and E4_legacy are distinct keys (likewise tangent); initial suspected duplicate was a misreading. Do not attach detached erroneous patch 9d599a1570292e5babafed46923486854c00507e. Add compile/AST regression against actual solver preserving all four keys. No solver modification. Direct git ls-remote locally failed DNS; actual solver compile regression and full numerical replay not executed in this turn. Temporal-pair and factorial gates remain open.


## Maximum-cut LI — native SSPRK3 resumable execution (2026-11-20)

Starting head 4b610016 already owns receiver compilation regression; retained. Native checkpoint helper f8f7d839, actual propagation integration 1ec26c31, nine-grid CLI wiring d40a2583. Preserve U/P/M at complete SSPRK3 step boundaries, exact next step cursor, four terminal wall/history arrays (including stage-derived derivatives), original realized mesh/time/source configuration, source/coefficient array hashes and solver/helper/source-file fingerprints. Atomic temp-file/fsync/replace; single writer. Original extra endpoint step for centered temporal receiver retained. CLI example: timeout 90s python -u scripts/ksw668_f8_threegrid_signed_failclosed.py --run-grid coarse --checkpoint .local-f8/coarse.npz --budget 75 --checkpoint-every 8 ; repeat on cooperative exit 75 or external timeout, until completed receipt. Internal deadline starts after setup and is checked at completed steps; allow headroom for compilation and I/O. Do not combine different grid labels into one checkpoint. No change to original stage, enforcement, source, radial or receiver formulas. Physical acceptance stays false. Source-level implementation committed, not locally executed: git ls-remote failed DNS, actual native donor files absent in local runtime. Need byte-exact local source recovery, full uninterrupted/resumed parity including split immediately before terminal-history captures, mismatch negative controls, then nine actual corrected executions and signed factorial analysis. Checkpoint implementation present; integrity execution OPEN, not PASS. XLVI affine lift, coupled CFL, independent convergence and G1-G6 remain open. No Agda or physical promotion.

### LI follow-up — exact moving affine SSPRK3 translation (2026-11-20)

Preserve concurrent checkpoint integration at 7de095a1ff7db85deae3d5eb09ebab1f82d03089. Connector-only repository access; no CI or direct checkout. Literal mode-3 stage and Shu-Osher time loop inspected in pre-checkpoint solver blob 6f75288d6fdb1c1cb2b40096fd4bd5e78aa18238. New scripts/check_f8_li_affine_stage.py executed locally: 17/17 exact SymPy assertions PASS (three normal-grid sizes, literal common force and SAT algebra on XLVI lift, polynomial time shift quadrature, three exact affine stage identities). The source profile is a polynomial test, not actual compact radial source integration or full numerical propagation. Time-dependent continuous affine forcing alone does not give exact RK conjugacy: on X'=0, Lambda=T^5, reconstructed defect = -k^5/24. Exact translated stages with original sourceful F evaluated on X=Y+Lambda: Y1=Y0+kF0+L0-L1; Y2=3Y0/4+(Y1+kF1)/4+3L0/4+L1/4-Lh; Ynext=Y0/3+2(Y2+kFh)/3+L0/3+2Lh/3-L1. Outer radial enforcement commutes if lift vanishes there. This is algebraic stage equivalence, not stability or continuum convergence. No production solver change. Next integrate exact translation into checkpointed original compact TT stage replay, compare numerical parity and execute original temporal pair/factorial; G1-G6 remain open.

## Maximum-cut LII — opt-in physical-state affine stage integration (2026-11-20)

Retain native checkpointed solver at 3ccfec7d487fa04d88054726f448594185c97e93. Add affine_mode3_stage, selected by affine_stage=False default. During nonzero source evaluate original homogeneous mode-3 stage on (U,P-L,M-L), L=(amp/v)src chi, chi=max(1-y/.12,0)^4, zero at far and outer radial nodes. Add (L,(1+v)D L,(v-1)D L) to homogeneous derivative. This reconstructs the physical stage derivative, so existing physical-state SSPRK3 updates implement LI exact stage conjugacy without accumulating translated coordinates or independently approximating Lambda_T. Checkpoint config includes affine_stage; solver-file fingerprint already covers inline implementation. CLI --affine-stage uses distinct receipt suffix; default untouched. Fixed-width polynomial cutoff chosen C3, not claimed high-Sobolev smooth. Local SymPy 5/5 and numerical component comparisons 27/27 (max absolute 1.71e-13) actually executed against independent vectorized mode-3 transcription using common surrogate radial force, random radial source, not native Numba stage/compact TT. Native test scripts/test_f8_lii_native_affine.py added (not executed here), requiring actual compact TT cell producer and literal stage. No full solver execution, checkpoint parity, energy/CFL or convergence claim. Next execute native test, uninterrupted vs resumed affine/native physical states, then original nine meshes. No CI.

## Maximum-cut LIII — actual compact TT stage and small-box pulse parity (2026-11-20)

Starting head 1d1410c185ea23fedf6a506c388aa8b4bf6d08be, solver blob 26f089b2aea202a82f19db7faa6c0e3eaa4554c5. Connector-only retrieval, no CI. Local source producer reconstructed and git hash-object confirmed exact blob dec4e79e3a4899952a5deceb786324bc0745982c. Literal stage/enforce/affine wrapper extracted into local module, compiled by Numba 0.65.1; not full byte-identical solver module. Original LII fixture executed with 18 configurations (ny=8,17,31; v=-.7,-.6,-.09; amp=0,.7), 54/54 derivative component comparisons PASS at atol 1e-8 rtol 1e-11; maximum absolute 1.1641532182693481e-10. Source moments 0,0,2.5761698809461424 versus independent quadrature 2.5761698809461127. Small-box 17x17 radial/normal, dr=.008 dy=.02 dt=.0005, original moving clock and .065 pulse, 160/160 full physical-state SSPRK3 step comparisons PASS at atol 1e-9 rtol 1e-10, max absolute 2.4556356947869062e-11, max state 6129.12204428115. Local extracted functions and transcribed time loop, not native propagate() or full receiver run. New reproducible regression scripts/check_f8_liii_pulse_parity.py imports actual owners; committed import variant not replayed. No production changes. Checkpoint resume parity, nine-grid full receiver, stability, high regularity and G1-G6 remain OPEN. Small box intentionally not causal receiver geometry.

## Maximum-cut LIV — compact TT checkpoint roundtrip and terminal history parity (2026-11-20)

Starting head 6eb7897694a1850db4ed12b1497e6d16aefea4db. Local checkpoint helper and compact source verified by git hash-object against blobs 4e319596d9064e7c9238b4a6570401e94df8a521 and dec4e79e3a4899952a5deceb786324bc0745982c. Numba 0.65.1, NumPy 2.3.5, SymPy 1.14.0. Actual native checkpoint helper executed with literal extracted stage functions, original compact source and small-box transcribed RK harness. nt=160 plus original extra endpoint step. Six save/reload schedules per native/affine route: (1), (65,130), (159), (160), (161), (1,65,130,159,160,161). 108/108 array comparisons bitwise identical (U/P/M and six wall/tangent arrays); cross-route identity mismatch rejected. Cursor checked after each load. This is in-process serialization/restoration, not process interruption or actual propagate() resume; the loop continues with restored arrays but uses its loop index, so production cursor-driven restart and full receiver remain OPEN. Local solver fingerprint is extracted module, not full production file. New regression scripts/check_f8_liv_checkpoint_parity.py reproduces harness with actual imports; committed import variant not executed here. No solver change, no CI or direct checkout. Next full native propagate checkpoint/restart and original refinement, stability and G1-G6 remain open.


## Maximum-cut LV — full original coarse receiver and resume acceptance (2026-11-20)

Standing user instruction: use GitHub connector for repository source and commits, local SymPy for exact maths and local NumPy/Numba for numerical execution. No GitHub CI dependency, and no direct checkout prerequisite. Reconstruct exact source from connector and check git blob hashes; use bounded checkpoint chunks for long jobs. Retain concurrent LIV small-box regression. Actual complete production solver (not extracted stage or substitute) reconstructed locally and verified blob 26f089b2aea202a82f19db7faa6c0e3eaa4554c5, helper 4e319596d9064e7c9238b4a6570401e94df8a521, compact source dec4e79e3a4899952a5deceb786324bc0745982c. Local SymPy 1.14.0, Numba 0.65.1. No CI calls. New regression scripts/check_f8_lv_full_checkpoint_parity.py at c37998078f9948ac87cb13be91824441f616f98d, executed local blob 1e5d683fc78bc05a599d7c89f14225ba822fc9bf matches commit readback; local file had earlier name before parallel LIV conflict, same bytes.

Exact SymPy: hold spatial Laplacian and next wall/next tangent fixed; map (Hprev,Hnow,HTprev,HTnow) to (E4,E5,E4tangent,E5tangent) has determinant S^6/(32 h^4 t^8), nonzero for physical S,h,t>0, independent of H_T coefficient (actual negative). Thus no independent history coordinate can simply be dropped from unrestricted receiver input; not a lower bound on checkpoint compression or reachable-state dimension. Both dual-Weyl identities checked. 2205 cursor cases nt=2..64 establish equivalence of captured-history conditions and stored-slot checks.

Actual full propagate() for original coarse grid, dr=.012,dy=.016,requested dt=.0025, realized dt=.0024992243525406577, nt=1084 plus original one-step lookahead, t=12, eps=.04, pulse=.065, inside_chord=.012, r_outer=3.01,y_outer=2.01, mode3, conservative exact source. 252 radial x127 normal nodes x3 multipoles. For EACH native and affine mode, reference run uses only terminal checkpoint, resume run deliberately raises InterruptedError AFTER the actual production atomic save at cursor 13,1083,1084 and resumes via actual propagate() load cursor. History counts at these cuts (0,0,0,0),(0,0,0,0),(756,0,756,0). After cursor1085 all four captured arrays present. All nine NPZ entries (identity,cursor,U,P,M,w0..w3) byte-identical between reference/resume; complete JSON receiver dictionaries identical; reopening completed checkpoint identical; cross-affine checkpoint rejection PASS. In-process exception/reentry, not separate-process or hard-kill test. Exact simulation step/source and readout unchanged. Both routes actual full-duration 1085 steps reference and resumed (4340 completed SSPRK3 steps total, excluding endpoint readouts). No physical convergence certification.

Cross-route final state relative Frobenius norms U=1.5644016961558904e-13,P=1.5412506032577618e-14,M=8.290111763655995e-14. Max absolute 2.2894013074203912e-14,1.0720313525780512e-12,2.9467539519600905e-12. Max relative saved wall-array norm 5.680922828678976e-13. Native corrected aggregate H=-5.139787590641485e-6, E4=-6.686964284549739e-5, E4tangent=-6.684435301889459e-5, E5=-2.93029492369092e-6,E5tangent=-2.8779206210907818e-6; affine aggregate differences absolute respectively 2.795208725939191e-19,3.686287386450715e-18,2.995108501491206e-18,2.2048267617029438e-18,7.707999820014133e-19. Native near E4 ell0/2/4 =(-6.873148224322227e-5,2.083009645683312e-6,-2.2117024795841358e-7); E5=(-2.9631294232594324e-6,3.36584409818217e-8,-8.239414133138939e-10). Far E4=3.918419037078271e-6, far E5=1.1916836588674088e-7, nonzero far-control diagnostic not acceptance; discrete support photon margin .006459111173937387. Full corrected receipts retained locally, no legacy reinterpretation.

Gate update: LI.4 and LI.5 actual cursor-driven propagation parity PASS on coarse native and affine; LI.6 original nine-grid execution 1/9 (coarse) complete, eight remaining; XLVI actual compact affine physical-state stage full-grid execution PASS for coarse, independent convergence/CFL/energy still OPEN. Next medium/fine and fixed-dt factorial/time-halving using existing checkpoint runner, signed per-multipole E4/E5/tangent comparison, strong trace plus coupled stability. Agda and G1-G6 physical convergence remain OPEN. Do not use CI or DNS as mathematical blockers.

### LV follow-up — fresh-process restart and concurrent production reconciliation

Starting head 76852b32aa881aabf6f2d120d44016eacc239df9 already reports actual full original coarse propagate() checkpoint acceptance for both routes (in-process exception/reentry). Preserve that receipt and do not repeat coarse unnecessarily. Independently executed local fresh-process small-box cursor-driven restart using LIV extracted stage module and compact source/checkpoint helpers: native route completed both schedules (65,130) and (159,160,161), 18/18 final array comparisons bitwise equal inferred from completed loops; affine route not confirmed before execution timeout. No hard-kill or full production separate-process claim. New scripts/check_f8_lv_fresh_process.py adapts local harness imports to repository LIV owner; committed import variant not executed here. Actual coarse production values and checkpoint acceptance are parallel-worker reported, not independently reproduced in this turn. Nine-grid completion remains 1/9 per existing receipt, G1-G6 open. Prioritize medium and medium-dt-half then factorial; preserve signed far controls. No CI or direct checkout.


## Maximum-cut LVI — original nine-label corrected spatial/temporal refinement completed (2026-11-20)

Local native solver/source/checkpoint files retained and git hash-object verified identical to live head 76852b32: solver 26f089b2aea202a82f19db7faa6c0e3eaa4554c5, compact source dec4e79e3a4899952a5deceb786324bc0745982c, checkpoint 4e319596d9064e7c9238b4a6570401e94df8a521. No CI or checkout. Reused LV native coarse full receipt, executed seven further distinct original meshes by actual propagate() in separate process invocations with 12 s cooperative budget, 90 s external timeout, checkpoint every 16 steps. All seven completed. Original geometry: eps=.04, pulse=.065, t_receiver=12, inside_chord=.012, r_outer=3.01,y_outer=2.01, mode3, conservative exact compact source, native (non-affine) physical evolution. Nine named labels = eight distinct configurations; factorial-D and fine are identical and share receipt, not a second execution. 18072 new completed SSPRK3 steps including each original one-step receiver lookahead; coarse plus new unique grid steps 19157. Coarse historical LV results are corrected, not old axial XI data. Fine cursors 698,1452,2236,2259 completed; factorial-A 1902,2259; factorial-B 1022,2087,2259; factorial-C 925,1932,2259; medium-dt-half 1780,3012; fine-dt-half 664,1424,2124,2842,3535,4320,4517. Medium completed in one run (1507). This establishes actual separate-process cooperative restart, not arbitrary hard kill recovery.

| Grid | E4 | E5 | Steps to t=12 (exclude lookahead) | Realized dt |
|---|---:|---:|---:|---:|
| coarse | -6.686964284549739e-5 | -2.93029492369092e-6 | 1084 | .0024992243525406577 |
| medium | -2.83440259136827e-5 | -2.326215693087443e-6 | 1506 | .0017989104901421466 |
| fine / factorial-D | -.0006305010586119393 | -1.9319604479653438e-5 | 2258 | .0011998047821762945 |
| factorial-A | -2.796398969929862e-5 | -2.2844428402152477e-6 | 2258 | .0011998047821762945 |
| factorial-B | -2.696307420875615e-5 | -2.193711083547378e-6 | 2258 | .0011998047821762945 |
| factorial-C | -.0006197097936602348 | -1.8439474155515213e-5 | 2258 | .0011998047821762945 |
| medium-dt-half | -2.7869583443381285e-5 | -2.27229181487936e-6 | 3011 | .0008997539681680747 |
| fine-dt-half | -.0006311771382137478 | -1.962229512899513e-5 | 4516 | .0005999023910881472 |

New locally executed scripts/check_f8_lvi_refinement.py at a46960f6dce6f80e974083daf89173b76d5411b9; local/remote blob dfe2eef989aed4b34928aa0c43cfbbd5a971997c identical. Reads eight complete local corrected JSON receipts, validates declared operator, mesh spacings, source parameters, native mode and finite 3-channel near/far arrays and aggregate sum guards; checks exact finite factorial closure for H/E4/E5 and tangent/laplacian/far channels. Local SymPy exact three identities PASS: E5-2E4=(L-B)/t², A=-4t²E4-L, B=L-t²(E5-2E4), L=Delta3H, A=H_etaeta,B=H_eta. These are inversion identities, not independent strong PDE residual checks. Compact signed data (eight configurations, all H/E4/E5/E4t/E5t/L/farE4/farE5 multipoles) transcribed from actual local output and commit-specific readback verified at 4eac325361e33d329eadaaf9955bd76746bb7b39, Artifacts/ksw668/ads5_f8_LVI_corrected_refinement_compact_20261120.json. Not the byte-identical complete solver receipts; raw full JSON and checkpoints remain local.

Fixed dt factorial A=(.008,.012),B=(.008,.009),C=(.006,.012),D=(.006,.009). For each mode define radial=C-A, normal=B-A, interaction=D-C-B+A; total=D-A. Signed aggregate E4 radial=-.0005917458039609338, normal=1.0009154905408842e-6, interaction=-1.1792180442238713e-5, total=-.0006025370689126317. E5 radial=-1.6155031315295247e-5, normal=9.073175666468814e-8, interaction=-9.708620807896397e-7, total=-1.70351616394202e-5. Both tangent routes consistent with radial dominance. Fine fixed-space halving E4 change=-6.760796018085e-7 (about .107% relative to previous magnitude), E5 change=-3.02690649341694e-7. Medium time half relative to original medium changes E4 by +4.74442470301415e-7, E5 +5.3923878208083e-8. Two/three temporal samples, not quantitative certified convergence. Simultaneous three-grid accuracy remains FAIL/OPEN; no trustworthy continuum sign. Far controls nonzero (fine E4 6.540873721793367e-6, E5 1.9700976392193515e-7), not an exact numerical causal null.

Radial-only E4 difference decomposes by original receiver geometry: spatial=-.000296622523591549, acceleration=-.0002951232803693849, i.e. 50.1267/49.8733 percent of signed total. Per ell0/2/4 spatial approx (-3.36123219e-4,4.03413882e-5,-8.40693245e-7), temporal acceleration (-3.39728054e-4,4.55956987e-5,-9.90924816e-7). Thus dominant radial sensitivity is not isolated to spatial differentiation; it affects the evolved field and acceleration too. Do not conclude which source/evolution/readout mechanism dominates without further tests. Next maximum cut: compare actual compact cell source representations in common radial weighted carrier, use weighted FV/continuum cell overlap and native radial eigen/subspace transport to attribute source versus propagation versus receiver discrepancy per ell; same physical time fibre residual and signed/absolute adjoint ledger pattern from #1530 can be reused but not the canonical FE equations or its physical claims. Test original radial-only third/fourth spacing with fixed normal and sufficiently resolved time, and independent source moment/high-frequency and interpolation residuals. Establish coupled moving SSPRK3 CFL and strong Israel trace separately. LI.6 execution coverage 9/9 labels PASS (8 unique, 7 new); numerical convergence FAIL/OPEN; exact affine parity remains only coarse scope; G1-G6 physical/Agda acceptance not promoted.

### LVI follow-up — independently replayed production medium temporal pair; full receipt preservation (2026-11-20)

Preserve concurrent full eight-distinct-grid compact receipt and refinement analysis at c9e19d5a80373b1197016805291dd20cc22a4530. This turn independently reconstructed all three actual solver files, with local git hash-object matching solver 26f089b2aea202a82f19db7faa6c0e3eaa4554c5, checkpoint 4e319596d9064e7c9238b4a6570401e94df8a521 and source dec4e79e3a4899952a5deceb786324bc0745982c. Local NumPy 2.3.5, Numba 0.65.1, SymPy 1.14.0; no CI or direct checkout. Actual production propagate() independently executed native mode3, original geometry (eps=.04, pulse=.065, t=12, inside_chord=.012, r_outer=3.01, y_outer=2.01), dr=.008,dy=.012, 378x169x3. Medium completed 1507 steps including lookahead via fresh-process cooperative exits at 328 and 1020. Medium-dt-half completed 3012 steps including lookahead via exits at 539,1051,2021,2998. Terminal checkpoint cursor and finiteness of U/P/M and all four histories checked. Full JSON dictionaries augmented with grid/requested mesh/schema/source blob metadata, no numerical field removal, committed byte-identical to local files with blobs fcc651c5daeb00b906bcf291f544b4acbadc08a9 and 17f39b9e7563c31cf76718e06220abe0ce61ef49 respectively. All 52 shared compact receipt component/clock values agree exactly as binary64/integer. No production solver change; neither full fine nor factorial grids independently rerun this turn. They are concurrent-worker reported actual executions.

Local scripts/check_f8_lvi_temporal_receipts.py executed against these two full JSON receipts, 3/3 exact SymPy identity assertions and 44 counted real receipt checks PASS plus common geometry checks. Local scripts/check_f8_lvi_factorial_rational.py executed against selected decimal lexemes transcribed from existing compact receipt 07c0950b5f9d7e8bfa25ad934ac228a5522c0ccf, 24/24 exact arithmetic decomposition assertions PASS. Byte-identical regression script blobs db6bd190375fa60b0b472c6343d41e612b166781 and 1f4ca2a749a71f4449261478d528b99c45091cc4. These are arithmetic/receipt checks, not independent PDE proofs. Fixed-space realized dt ratio 1.99933598937583. Relative changes aggregate E4 1.673871%, E5 2.318095%, tangent E4 1.704220%, tangent E5 2.916996%, far E4 .438915%, far E5 .378344%. E5 ell0 relative 99.41943% from tiny denominator, absolute change 5.627419526524189e-9. Coarse-to-medium E4 absolute change 3.852561693181469e-5 versus temporal halving 4.7444247030141516e-7, about 81x. Radial ell0 signed factorial ratios E4 .9862360513769654, E5 .9705854503707955; total E4 radial=-.0005917458039609338, normal=1.0009154905408836e-6, interaction=-1.1792180442238701e-5. Radial geometry inversion is derived from same receivers, not an independent residual. LI.6 9/9 labels (8 distinct) execution coverage via concurrent receipt plus independent medium pair. Convergence remains FAIL/OPEN, no trustworthy continuum sign, no G1-G6 promotion. Next isolate source projection vs native radial transport vs receiver reconstruction in common weighted FV carrier; use existing source and radial FV owners and reuse #1530 signed/absolute residual ledger, not a new physics model.


## Maximum-cut LVII — weighted radial-fibre endpoint source/transport/receiver attribution (2026-11-20)

Standing local SymPy/NumPy/Numba, checkpoint and geometry-first policies retained; no CI or direct checkout. Starting head c9e19d5a80373b1197016805291dd20cc22a4530. Existing complete A/C native checkpoints and solver/source blobs verified locally (26f089b2aea202a82f19db7faa6c0e3eaa4554c5, dec4e79e3a4899952a5deceb786324bc0745982c). Native checkpoint helper reused. A=(dr=.008,dy=.012,dt request .0012), C=(dr=.006,dy=.012,dt request .0012), exact same realized dt=.0011998047821762945, nt=2258 plus original receiver lookahead, eps=.04, pulse=.065, t=12, mode3, original near/far receiver. 377/502 active radial cells plus enforced zero outer nodes, same 169 normal nodes. Active radial extents 3.012/3.009 differ; do not assert identical outer boundary geometry.

For effective dimension d=3+4q, dmu=r^(d-1)dr, construct I_ij=mu(F_i intersect C_j)/mu(F_i) using exact rational SymPy overlap masses and clipping to actual active cells. Outside source domain use zero extension. Exact nonnegative overlaps, row/column submass sums, common-support total measure and weighted transpose identity checked on actual three carriers. Jensen yields ||Ix||_Wf<=||x||_Wc, with no assumption that I preserves all derivatives or higher Sobolev norms. Conservation is of source supported inside the shared interval; general field totals may lose the coarse-only outer strip. Exact native interior r^2 stencil identity 2d verified for d=3,7,11; origin uses native 2d coefficient. Weighted random adjoint/contraction checks pass. State identification treats nodal values as piecewise constant cell representatives; this is a declared diagnostic choice, not a unique continuum identification or high-order commuting projection.

Actual original compact TT source arrays evaluated independently. Weighted relative ||I s_c-s_f||/||s_f|| = 1.0234901366575235,1.4226571777264103,2.5263611228858185 for ell=0,2,4. Overlap conserves integrated compact source moments but not profile. Native radial commutator ||A_f Iu-I A_c u||/||I A_c u|| on compact polynomial u=(max(1-(r/.12)^2,0))^4 = .6926820071810066,.4872146438501627,.39225748238291747. Neither these probe commutators nor source discrepancies are continuum error estimates. Transfer can introduce its own interpolation errors.

New scripts/check_f8_lvii_radial_fibre.py committed c6752992bba46e99bfd84ba0789716b6f614e353; local executed blob 56c70d1b980708f6b182c2f6b559a20786bc20b6 matches remote. Uses literal native Numba stage/enforce, transcribed original physical-state SSPRK3 chronology and extracted literal original read_all AST (no alternative Weyl formula). Replay of original stored A/C wall histories reproduces all four signed near receiver arrays bitwise. Diagnostic source intervention: on fine operator and original fine clock evolve I s_c instead of independently projected s_f. Separate diagnostic checkpoint identity includes explicit intervention label, source-array hashes and diagnostic script SHA256. Three local bounded executions (8,8,12 s cooperative budgets) reached cursor 873,1687,2259. Independent local control using same transcribed chronology with native s_f completed all 2259 steps (19.78 s elapsed) and reproduced full U/P/M and four checkpoint wall arrays bitwise. That control was executed as an inline local Python regression, not a separately committed test file. 4518 additional completed steps total. No original evolution or source producer modification; intervention is not a physical source replacement.

Let J_c,J_f be original coarse/fine receivers, J_m fine evolution with I s_c, J_I literal fine receiver on transferred coarse terminal histories. For both receiver routes transfer all six wall/tangent arrays including lookahead; do not substitute fine RHS-derived tangent for coarse tangent. Exact finite identity J_c-J_f=(J_m-J_f)+(J_I-J_m)+(J_c-J_I). First term source representation, second transport, third terminal receiver identification. Sign is A minus C (opposite LVI factorial). In exact arithmetic the transport term can also be obtained via sum of the fine homogeneous propagators applied to step defects I G_c-G_f I plus the stage-source quadrature mismatch after source transfer. Current implementation computes this via endpoint differences, not per-time-step signed/absolute adjoint ledger; no claim time-local attribution executed. Coordinate/transfer choice changes the split. Near/far H,E4,E5,both tangent routes and Laplacian, all three signed multipoles retained.

| Near receiver | Source | Transport | Receiver | Total |
|---|---:|---:|---:|---:|
| E4 | .0005235625002629668 | .000053174328726630426 | .00001500897497133665 | .0005917458039609338 |
| E5 | .00000898424192371254 | .00003102598297172032 | -.00002385519358013761 | .000016155031315295247 |
| E4t | .0005234158437083562 | .00005316922762968379 | .00001500822737583379 | .0005915932987138738 |
| E5t | .000008695112004057952 | .00003101275329179221 | -.000023856702550156638 | .000015851162745693527 |

E4 source contribution fraction ~88.48% of signed A-minus-C difference for this identification. E5 exhibits cancellation; near E5 transport greater than signed total. Far E4 source/transport/receiver/total=(-8.1034154222462e-6,1.5565747113401881e-7,9.56596631183076e-8,-7.852098287993874e-6); no causal null claim. Full compact signed data from local LVII.json transcribed to Artifacts/ksw668/ads5_f8_LVII_radial_fibre_attribution_20261120.json at 7c2e9f55304b99f5046dc1f8a95f7ef3c78a1c93, readback verified. Receipt is a structured transcription with metadata, not byte-identical local diagnostic JSON. All 36 (2 positions x 6 metrics x 3 multipoles) additive splits checked at atol=1e-12/rtol=1e-12. Raw checkpoints remain local.

Gates: LVII.1 weighted radial overlap and weighted transpose PASS; LVII.2 actual source projection mismatch TESTED; LVII.3 full-duration source intervention with native-stage control PASS; LVII.4 original receiver-relative endpoint source/transport/readout attribution PASS (declared transfer); LVII.5 independent robustness under higher-order conservative identification OPEN; LVII.6 time-indexed signed and absolute radial-fibre residual transport OPEN; radial and physical convergence FAIL/OPEN. Next maximum cut: evaluate source projections against a common independently integrated continuous compact TT source / higher-order conservative reconstruction (not replace emitter or fit E4). Compare source spectral coefficients using exact native weighted radial Green form, quantify source moment hierarchy and smoothness alias, independently refine radial-only grid. Derive exact fine SSPRK3 transpose with terminal history injections and transport the time-indexed radial commutator defects to both Weyl receivers, including signed/absolute contributions, rather than calling endpoint split an adjoint certificate. Coupled moving CFL, G1-G6, continuum physical and Agda remain OPEN.

## Maximum-cut LVIII — geometry-first constructor type audit (2026-11-20)

Preserve concurrent LVII full source/transport/receiver attribution at e97d86a888b0060af9e65703eb527ffef1f83fbf (reported source 88.48% of signed E4 A-minus-C under declared overlap). Actual solver blob 26f089b2aea202a82f19db7faa6c0e3eaa4554c5 inspected via connector. Local scripts/check_f8_lviii_geometry.py executed 15/15 exact SymPy assertions: three original weighted source primitive derivative identities (arbitrary smooth f), two cubic derivative identities, four cubic reproduction identities, six origin positive/negative controls. Native nodal origin stencil 2d(V1-V0)/h² exactly reproduces Delta_d r²=2d. For literal weighted cell averages of r² instead, avg0=d h²/[4(d+2)], avg1=d/(d+2)*[((3h/2)^(d+2)-(h/2)^(d+2))/((3h/2)^d-(h/2)^d)]. Exact relative origin defects (d=3,7,11) =16/65,608/1093,797168/1151449, independent of h. This is a constructor interpretation negative control, not proof native mass-lumped nodal discretization is inconsistent: conservative cell-average source loads may be legitimate dual/load data rather than state averages. Do not repair native stencil or receiver as though U were literal cell averages without deciding geometry. LVII overlap transfer of state histories is conditional on piecewise constant reconstruction; source/load transfer and nodal field transfer should be distinguished. Next implement independently integrated mass-lumped hat-basis source load vs current cell-constant test load, retaining exact continuous TT source and moment checks; nodal prolongation with weighted adjoint vs conservative overlap for dual source loads; manufacture origin and receiver polynomials for each representation. No production changes, no fresh propagation execution; local exact checks only. Coupled stability and physical convergence remain open. No CI or direct checkout.


## Maximum-cut LVIII — higher source moments and native weighted radial spectrum (2026-11-20)

Local SymPy/NumPy/SciPy, no CI. Starting head e97d86a8. Original source producer fetched at blob dec4e79e3a4899952a5deceb786324bc0745982c. Local runtime reset; earlier complete solver/checkpoints not present. Independent quadrature diagnostic transcribes original normalized TT source differential expressions from solver, not production exact_cell_averages execution. New scripts/check_f8_lviii_moments.py at 78c4bc110c0c97c6cf19200539d96c8824751b25, local/remote blob c427e2eddad751f20811da93473204d85a4f3c1c. Dimensionless u=r/eps, d=3+2ell, h=dr/eps, B_p=integral_0^1 u^p exp(1-1/(1-u²))du. Formal integration by parts gives j=0..4 normalized moment kernels:
- ell0: 0,0,48u²,336u⁴,6048u⁶/5.
- ell2: 0,120u²,720u⁴,2376u⁶,41184u⁸/7.
- ell4: 27u²,99u⁴,1287u⁶/5,3861u⁸/7,7293u¹⁰/7.
All 15 lower-end boundary polynomial jet checks and independent 512-node Gauss-Legendre quadrature comparisons passed with absolute tolerance 1e-8*max(1,abs(target)). Upper-end derivatives vanish for the standard compact bump. Physical moments multiply by eps^(d+2j). B2=.09541369929430046, B4=.03197188662709491, B6=.013917363091747735. New critical cancellation ell0 j=1 as well as j=0. For dr=.008,.006,.004,.003,.002 independent weighted cell averages and native nodal moments give ell0 j=1 .2279535243267503,-14.9811246940545,8.525638228904711,9.692867211723751,-.6921148433155224, while j=0 absolute below 2e-11. These are nodal moment quadrature defects, not failures of the continuum source identity; true cell-integrated higher moments are not represented by nodal weights. For ell2 j=1 target 120B2=11.449643915316055; coarse/fine nodal values 16.894240037349128,-10.261645354674119.

Weighted radial Green matrix built directly from shell-face flux, including origin and enforced zero outer node at original r_outer=3.01. Similarity via sqrt(shell mass) produces symmetric tridiagonal negative radial operator; positive eigenvalues of its negative, weighted Parseval checked on all 15 dimension/spacing pairs. Fraction of source squared weighted L2 norm in discrete eigenvectors with kh>1 (k=sqrt(eigenvalue), dimensionless h):
| dr | ell0 | ell2 | ell4 |
|---|---:|---:|---:|
| .008 | .9940741290 | .9591131648 | .9994058650 |
| .006 | .9409514538 | .8881307966 | .6237175663 |
| .004 | .9786259864 | .9755294281 | .9817601983 |
| .003 | .9649939659 | .9580698955 | .9569633747 |
| .002 | .9335930098 | .9338990943 | .9322473200 |
This is a discrete source energy diagnostic, not a continuum spectral alias bound or receiver-weighted contribution. Different meshes have different eigenvectors/outer extents; no same-index eigenmode identification claimed. No source filtering or modification. Next: exact source moments against continuous low-frequency Bessel test functions; compare actual discrete eigenvector reconstruction against same continuous test functions; derive conservative higher-order transfer retaining moments without fitting receiver, validate production source byte-identical comparison; then time-indexed native SSPRK3 adjoint attribution and additional full propagation. LVIII moment algebra and independent spectral diagnostic PASS; production source parity, higher-order transfer robustness, full radial refinement, signed/absolute time ledger and coupled stability OPEN. No new full propagation or Agda acceptance.

## Maximum-cut LIX — dialectic/trialectic/pants adjoint ledger (2026-11-20)

Preserve concurrent LVIII higher-moment/spectral results at 89629509382a613d2d1224dea14ceb74a448658e. User requests dialectic/trialectic/pair of pants/clopen sphere/cylinder/Swiss cheese/CMYK reuse. Directly inspected default commit 116cd7de01b8a0da03703b3bb8db79c67fd15b50 owners DASHI/Reasoning/DialecticInvariantGeometry.agda (common vs projection, disagreement), DASHI/Reasoning/TrialecticAttachedTwoCellExact.agda (attached face not determined by edges or Cech triple intersection), Docs/RelationalBranchCobordismGeometry.md (capacity vs wave conservation, signed flux, typed seam matching), DASHI/Topology/WormSoilPantsSheafBoundary.agda (latent complement not forbidden, pants not p-adic fibre identity), DASHI/Visualisation/RendererParityExact.agda (explicit bit channels, black suppresses RGB; channel permutation is source-specific, not literal physical ink). Clopen sphere/cylinder candidate docs recovered by search excerpts only; do not identify clopen endpoint cylinder with ambient physical sphere. Use these as finite interface patterns, not proof of physical topological equivalence.

For common carrier with positive metric W_n, G_n dagger = W_n^-1 G_n^T W_(n+1). For error recurrence e_(n+1)=G_n e_n+r_n and receiver row j, lambda_N=W_N^-1 j^T, lambda_n=G_n dagger lambda_(n+1). Exact terminal attribution j e_N = <lambda_0,e_0> + sum_n <lambda_(n+1),r_n>. For multiple terminal history injections add W_n^-1 j_n^T at each corresponding time; tangent injection requires actual stage transpose, not substituted fine RHS for coarse history. For rectangular I use its correct weighted adjoint. Disjoint coordinate masks commute with diagonal W and give exact residual pairing partition; overlapping charts require weights summing to identity. Pants seam gluing must match time, state representation, dimensions, metric and provenance; composition reverses adjoints. Keep signed sum, sum absolute elementary contributions, and cancellation separately. Coarse signed totals cannot reconstruct fine absolute totals. Trialectic face remains independent if using actual crossed intervention factors: additive endpoint split is path-dependent, not unique causal interaction; a genuine 2^3 factorial requires all eight crossed evaluations on defined common domain. CMYK proposed diagnostic channel tags C=source,M=transport,Y=receiver,K=unresolved/interaction, not actual existing colour semantics; no RGB conversion to recover numerical ledger. Local scripts/check_f8_lix_ledger.py executed 66/66 exact SymPy checks using rational 3x3 surrogate transitions and original d=3,7,11 shell weights, all eight masks, cancellation and triple parity marginal negative control. No original native transpose or time-indexed attribution executed. These checks establish finite interface algebra only. Next derive actual mode3 stage transpose with original moving metric and all terminal readout injections; reuse #1530 only after literal stencil parity. Source load hat test and independent radial refinement still open. No CI or direct checkout. G1-G6 remain open.


## Maximum-cut LX — existing Bessel and temporal-fibre producers, cross-PR #1444 weighted Gram audit (2026-11-20)

Checked heads #1444 7b1d88e7332f8367a811025e6a1a91be66828f8b, #1527 89629509382a613d2d1224dea14ceb74a448658e, #1530 e0efe6abf86dd9c4f241272a572e12cc674250d7. Existing default-branch F8 static TT Bessel reconstruction (blob 57e9d58b9413ea67678447b14e2aa49cfaf5cae3) and UVIR sampling contract (7aedbb83ad4a9ec35ced24cf6451beaf36e1ff7b) own angular j0/j2/j4 rule and independent cutoff/spacing axes. #1530 warp_stage_adjoint.py blob 9a782292286ac4781ab0a924540c5a7203c5bfe0 owns original mode3/4 transpose; check_f8_gauss_fibre_dual.py blob 6582b247d187bfc7019c85dab4df537fc5ee3326 owns time-indexed residual telescoping, with checkpointed ledger donor. Reuse, do not derive competing transposes. #1444 BalabanCMP109L13BlockAverageAdjointFloorExact.agda literal normalized adjoint norm floor 1/28561 is specific to its own carrier, not radial; reuse finite Fubini/weighted Gram pattern. YMClayE1A3OriginalFiniteCoordinateProjectionExact.agda actual finite source-coordinate factorization gives source ownership discipline, not a gravity convergence theorem.

New local SymPy script scripts/check_f8_lx_bessel_bridge.py committed 7e128a0cd8cc9a5f0f075dff2ce0ce1f268d4b26, local/remote blob 9d2fe7229f159f0513b6a53e26f5747bb560d9ba identical. Uses transcribed original normalized TT differential source, local SymPy principal Bessel functions and exact weighted differential adjoint. For dimensionless u,k>0, Phi_ell=(2ell+1)!! j_ell(ku)/(ku)^ell, B(k)=integral u² f(u) j0(ku) du. All three effective radial ODE identities and all three differential adjoint identities PASS. By IBP with original compact smooth even bump, normalized source transforms equal (2/5 k^4, -60/7 k², 27) B(k) respectively. Initial quadrupole coefficient guess -12/7 rejected by exact check and corrected to -60/7. No numerical cutoff or fitted source. This verifies continuum algebra, not actual production discrete Fourier coefficients. For rational nonnested partitions [0,2/3,1] and [0,1/2,1], dimensions 3,7,11: exact weighted overlap adjoint, constant reproduction both directions, PSD defect Wc-I^T Wf I (positive diagonals, determinant zero), and I*I != Id PASS. This is a finite negative control, not a uniform Gram floor on actual full radial meshes. Actual outer strips in LVII require zero-extension accounting and do not share the constant reproduction assumption.

Next implementation: use existing normalized scalar transform owner rather than three independent transforms; evaluate actual production cell source coefficients against the exact same continuous Bessel tests and native weighted eigenvectors; check source-to-receiver transport with actual native donor transpose (mode3), signed and absolute inter-grid step residual ledger and saved-history injections. With e_n=I x_c,n-x_f,n, r_n=I x_c,n+1-G_f,n I x_c,n-g_f,n, backwards lambda_n=G_f,n^T lambda_n+1+w_n, receiver discrepancy comprises sum lambda_n+1^T r_n plus initial and receiver/identification mismatch. Tangent history must also include native stage readout noncommutation, not reconstruct coarse derivatives from fine RHS without ledger. No full native propagation or transpose parity executed in this round, earlier local solver/checkpoints absent. No CI. LX continuum Bessel identity and exact nonnested Gram negative control PASS; numerical discrete Bessel weld, actual #1527 transpose parity, full time-indexed ledger, higher-order robustness, uniform stability and physical convergence remain OPEN.


## Maximum-cut LXI — production FV Bessel discrepancy and corrected adjoint receiver covectors (2026-11-20)

Starting heads #1527 bef1cccc4b9f5dfb729943f6bdf3caefb3acaa8c, #1530 e0efe6abf86dd9c4f241272a572e12cc674250d7, #1444 d88d709c9630a2922ac1a47b243932b9480d7bd2. Local execution, no CI. Reconstructed actual production compact source file byte-exact, git hash-object dec4e79e3a4899952a5deceb786324bc0745982c. Default branch scalar transform owner ksw668_f8_uvir_source_cutoff.py blob 62c2e6ccae4e20227e74cd66acfe0c48185c93f7 inspected: normalized unit-mass transform equals B(k)/B(0), not B(k); LXI independent 512-node quadrature evaluates unnormalized B with original exp(1-1/(1-u²)). No source modification.

New executed scripts/check_f8_lxi_discrete_bessel.py at 194813987a3b3a5be1ecc4afac5512e9c71d183c, local/remote blob 92debd7a0c5e0a079ebe571b943525bb17cfbbe2. Actual exact_cell_averages(eps=.04) evaluated on dr=.008,.006,.004,.003,.002. For each ell=0,2,4 and each k=.1,.25,.5,1,2,4,8,16,32 compare native W-weighted nodal sum with exact weighted piecewise-constant cell reconstruction integrated against normalized Bessel functions, and continuum LX common scalar reference. 135 coefficients per route. Sampled relative Euclidean discrepancy (not continuum norm):
| dr | ell0 integrated cell | ell2 | ell4 |
|---|---:|---:|---:|
| .008 | .9324277709538783 | .6636184810631687 | .07510056161694842 |
| .006 | .887899900872093 | 2.028698677460194 | .10161575806985919 |
| .004 | .47035927125586746 | .8384822544236508 | .02940156700598675 |
| .003 | .5240899130842162 | 1.0996352737650386 | .04711180668233708 |
| .002 | .1493592976434534 | .07748461826136668 | .0020596914847759544 |

At dimensionless k=.1 continuous ell0=3.814416976520419e-6; reconstructed cell coefficients by dr=-.00037935241271824793,.02495164220446844,-.014191414207999742,-.016136321447220325,.0011560340135968739. Nodal coefficients nearly identical at this frequency. Cell-integrated dimensionless second moments .22815668582129933,-14.981403926055306,8.5256515380651,9.69287406907302,-.6921151747416736. Thus monopole cancellation defect persists even after replacing nodal Bessel quadrature by integrated test functions; actual FV source representation is responsible for this diagnostic, not just nodal evaluation. No claim of certified quadrature bounds or eigenmode/receiver contribution. Continuous reference from same analytic source, but default-branch scalar transform function not imported in this execution. Discrete Bessel test correspondence TESTED with failure of spectral consistency; actual eigenvector-to-continuous-test weld still OPEN.

Inspected #1530 warp_native_weighted_adjoint.py blob ed8c27a3ea8df73afcb5d515886824dcdd1e6bed and warp_adjoint.py blob 3a35f37e8534b56c85a0adf8a62a0769193c6e02. Original reverse SSPRK3 chronology reusable; their E4 observation covector uses axial Hxx, not corrected full reconstructed Delta3. Do not reuse that legacy covector for corrected #1527. E5 spatial covector already Laplacian, verify complete geometry and clock before integration. New executed scripts/check_f8_lxi_receiver_covector.py at 1ca2ac6e3ab75a6b269cac51c5f38bde0e81d7a1, local/remote blob 2b03c0fbe627c99ab5d3e3fba7ad73fa50fb3fdd. Local SymPy exact four-observation linear Jacobian, both dual-Weyl identities, both legacy axial difference identities, zero axial dependence, exact noncommuting rational SSPRK3 reverse product and finite intermediate-injection residual telescoping PASS. Corrected-minus-legacy E4=(Hxx-Delta3H)/(4t²). The Jacobian is with respect to six receiver-time history variables and spatial inputs, not yet full native state covectors. No new full propagation, donor transpose parity or time-indexed numerical ledger in this round. No Agda acceptance.

Next: reuse #1530 native transpose source and verify against literal current #1527 mode3 stage, including endpoint projection and original Newton clock. Construct corrected full-state injection from existing read_all cubic weights and stage tangent, compare to actual signed original receiver, then implement residual ledger using same aligned clocks A/C and LVII transfer including explicit tangent noncommutation. For source geometry, integrate against radial reconstruction basis reproducing constants and r²; higher-order conservative construction must be derived from same original source/action and retain support, not fit receiver. Compare native radial eigenvectors to common Bessel tests and quantify projection/transport separately. LXI.1 production source Bessel test executed PASS (accuracy FAIL); LXI.2 piecewise-constant representation defect isolated PASS; LXI.3 exact receiver covector and reverse algebra PASS; LX.6 native numerical transpose parity, LX.7 time-indexed radial ledger, LX.8 higher-order identification, physical convergence and coupled stability OPEN.


## Maximum-cut LXII–LXIII — 369 oriented hyperfabric / NS nonlinear temporal seam (2026-11-20)

Starting head #1527 26cf0f7dc6d0124f29e779bd0d0800324c097a64. Existing default-branch owners inspected at 116cd7de01b8a0da03703b3bb8db79c67fd15b50: OrientedThreeAxisBracket369Exact, RightHandRule369Exact, PathfindingTemporalFibreEvolutionExact, NSTriadKNPeriodicFourierTernaryTorusFibreBidiRound530Exact, NSTriadKNProjectedConvectionEnergyFluxExact, NSTriadKNCriticalResidualQuadraticVariationRound156Exact. Reuse orientation as ordered comparison incidence, not a physical time reversal or assignment of scalar radial modes to Cartesian directions. R530 exact sign quotient of integer Fourier modes and nine-trit triad address does not preserve addition or physical amplitude, nor identify T^3 with the radial carrier. R156 finite signed pairing CS budget is reusable, not its unpaid cutoff-uniform physical budget. Projected convection energy cancellation requires actual divergence-free physical carrier and projector; not inherited by arbitrary transfers. Retain #1444 actual weighted Gram and #1530 actual stage/adjoint owners.

For same-time identification I_n and next-time I_(n+1), seam r_n=I_(n+1) F_c(x_c)-F_f(I_n x_c). Quadratic affine F=A x+Q(x,x)+g splits exactly into linear commutator, nonlinear triadic defect I_(n+1) Q_c(x_c,x_c)-Q_f(I_n x_c,I_n x_c), and source mismatch. Linear gravity is Q=0 specialization only, not physical NS equivalence. For y=I_n x_c,z=x_f,e=y-z, bilinear Q gives exact secant L(y,z)e=Ae+Q(y,e)+Q(e,z), so next error=L e+r. For moving positive metrics W_n,W_(n+1), L*=W_n^-1 L^T W_(n+1); receiver backward recurrence L* lambda_next+w_n with observation covector represented in current metric. Signed pairing <lambda_next,r>_(n+1) is exact finite ledger term, absolute sum and Cauchy-Schwarz budget retain cancellation information. Reverse comparison exchanges the two paths in the SAME codomain; no inverse transfer asserted. For actual nonlinear SSPRK3 use stage-wise secant composition with Shu-Osher combinations, not claim the full RK map is quadratic.

Local SymPy 1.14.0 executed scripts/check_f8_lxiii_ns_seam.py (commit 3369e0e6218841a63e1df5842953e9e66238c974, local/remote blob 4824267ec0cc6d725df986e8f9d74b12b40a2ee9): 8/8 exact finite assertions on explicit rectangular nonnested time transfers, bilinear quadratic maps, signed seam decomposition, exact secant and error recurrence, moving weighted pairing and defect identity, path exchange, R156 finite Gram identity, nonadditivity of integer sign chart. Initial test incorrectly treated the adjoint matrix as the adjoint-applied vector; corrected and reran all assertions. This is an executable exact finite algebra fixture, not a native NS triad or gravity evolution run. No CI. No Agda check or actual hyperfabric same-object instantiation yet. LXIII algebra bridge PASS; LXI.8–11 remain OPEN. Next retain actual R530 mode addresses and physical triad values for NS, actual radial weighted carriers and stage-time coordinates for gravity; reuse existing donor transpose, corrected Weyl full-state injections, execute actual time-indexed radial ledger, and separately prove the same-action nonlinear matter/stress bridge and cutoff-uniform energy budgets. No physical convergence or NS regularity promotion.


## Maximum-cut LXIV — native mode3 stage and reduced-box radial time-fibre ledger (2026-11-20)

Starting head 07c0784a39be69f53c1a7288e72362f25f0b185a. Native solver blob 26f089b2aea202a82f19db7faa6c0e3eaa4554c5 inspected; literal stage function transcribed into local extracted-stage module (not full byte-identical solver). Actual source producer local blob dec4e79e3a4899952a5deceb786324bc0745982c and #1530 donor warp_stage_adjoint.py local blob 9a782292286ac4781ab0a924540c5a7203c5bfe0 exact. Donor copied without changes into #1527 at 6d104c90243fcd3356899c99d84a8d8f3dbeb7f8. Existing mode3 transpose used, not rederived. New executed scripts/check_f8_lxiv_native_fibre.py at 7c8963de03fb864224f1bd9a1dff24a62e5f8314, local/remote blob 59a9e6fcee91bcddc386d44e45fb892afdf5ec13. Local NumPy/Numba 0.65.1/SciPy, no CI. Reduced box prefix with dr=.008/.006, dy=.012, h=.0011998047821762945, eps=.04, pulse=.065, 16/21 radial nodes, 9 normal nodes, 40 steps plus one lookahead, receiver t=1.0348158150413098 and r=.08. Uses independent Brent clock inversion rather than original Newton iteration, transcribed SSPRK3 chronology and corrected full-spatial observation weights, not complete propagate/read_all. Source remains active at terminal time; E5 formula is only a diagnostic linear functional in this fixture, not a certified source-free physical Weyl observation. No physical causal interpretation. Native mode3 projected stage transpose 8/8 sampled pairings pass, maximum relative discrepancy 2.568479443358641e-15; SSPRK3 composed transpose 6/6 pass.

Weighted shell overlap I applied to all 42 coarse states (including initial and lookahead), zero extension and enforced zero outer node. Residual r_n=I x_c[n+1]-F_f,n(I x_c[n]) for 41 transitions. Backward donor transpose with corrected cubic full-spatial receiver covectors at nt-1,nt,nt+1. Euclidean covector coordinates here (equivalent to weighted dual only after metric conversion); no physical energy metric claim. Tangent observation uses fine stage Udot on transferred states, not separately transferred coarse tangent. Thus ledger telescopes the mapped-state fine observation difference; not yet total original coarse/fine receiver mismatch, which needs explicit tangent noncommutation and coarse observation correction. All 12 multipole/receiver ledgers close, maximum |signed-expected|/sum abs=6.228304920823993e-15. Results (ell, channel E4/E5/E4t/E5t, signed, sum abs):
- ell0: (-241.12985722036865,281.6951341723282), (497.97708746630815,548.9121287907823), (-242.7501212454334,282.91195293192874), (494.74714707083325,544.8990167317411).
- ell2: (-696.3530527911051,1297.437539655185), (602.0551743871868,1338.3565076170742), (-698.1746689037734,1293.8472207511907), (598.4453180507363,1318.5297398467699).
- ell4: (-38.11380513701736,104.03996713444424), (8.199353437687753,101.818937853478), (-38.08383900068225,103.43889457165507), (8.260731033458866,99.90519783416659).
Finite 369 oriented time seam now realized as numerical states/ordered paths and signed dual pairing in this fixture; no Agda typed hyperfabric instantiation claimed. LXI.8 numerical transpose PASS for tested mode3 prefix; LXI.9 corrected full-state injection and LXI.10 reduced-box ledger PASS for declared observation (not literal receiver parity/full physical box). Next actual A/C full-domain time-indexed execution with checkpointed forward history/reverse cursor, exact original Newton clock, independent original read_all parity, source vs transport split and explicit receiver/tangent mismatch; retain signed/absolute per-mode/time ledgers. Full physical convergence, stability, higher-order transfer, NS physical triad and same-action coupling remain OPEN. Prior full grid checkpoints unavailable in current runtime; no CI or full propagation claimed.


## Maximum-cut LXV–LXVI — conservative r²-reproducing weak radial source (2026-11-20)

Ownership reconciliation: #1527 starting head d85cb1c8360cb65a45afaf8be67f21ed3af5a4a8; #1530 c1c5982ca3b790b595548f23b255d7577ecaa6fc. #1527 owns production A/C radial ledger, Bessel/source projection, literal corrected receiver parity and explicit tangent-transfer mismatch; #1530 owns moving-frame/shell metric, TSVF/CMYKalpha, pants/excision and geometric dual representation. Reuse Euclidean native donor transpose and subsequent metric conversion, not a competing adjoint. #1444 weighted Gram and NS signed temporal seam remain shared donors.

New local diagnostic scripts/check_f8_lxv_source_basis.py at 9ab578ce7de0d454075bf5ce77fd664cc4c81f2d, local git hash-object and remote blob 4b44b551def486411f485b988a355a3f9f0c4664 match. Original source module local/remote blob dec4e79e3a4899952a5deceb786324bc0745982c. No CI. On each dimensionless interval [a,b], use psi_left=(b²-u²)/(b²-a²), psi_right=(u²-a²)/(b²-a²). SymPy exact partition of unity and reproduction of u² PASS. Weak load b_i=integral_0^1 u^(d-1) s_l(u) psi_i(u) du using original cell_mass and primitive integration by parts for second moment (ell4 includes the 27u² bump remainder). Candidate native FV coefficient is b_i/W_i, with W_i dimensionless native shell mass; dimensional scaling cancels in this quotient. No production emitter replacement. Exact reproduction implies M0 and M1 (not higher moments generally); all 60 numerical moment checks PASS over 5 dr x 3 ell x 2 moments x 2 Gauss-Legendre resolutions (128/256); all printed diagnostics agree under rtol=1e-7,atol=1e-8. Monopole M1 residual at dr .008,.006,.004,.003,.002 respectively -2.3092638912203256e-13,-3.2178131302672446e-14,-9.947598300641403e-14,-1.4210854715202004e-13,-4.263256414560601e-14 (256 nodes). ell2 M1=120B2≈11.449643915316; ell4 M0=27B2≈2.576169880946, M1=99B4≈3.165216776082. Only first two moments tested.

Same nine dimensionless Bessel test frequencies as LXI; compare actual FV nodal functional to new weak load nodal functional against continuum reference. Relative Euclidean sample discrepancy, NOT continuum weighted spectral norm or receiver error:
| dr | ell0 old/new | ell2 old/new | ell4 old/new |
|---|---|---|---|
| .008 | .9249001550/.8532702937 | .7239887562/.2163259068 | .0729890787/.0036949454 |
| .006 | .8732482677/.2196833584 | 2.0485401715/.1554553505 | .1106500248/.0105817117 |
| .004 | .6295992648/.1856396651 | .8603389204/.0587399081 | .0272397284/.0045581363 |
| .003 | .5738881406/.0533661873 | 1.1127445941/.0137300653 | .0463316157/.0013152915 |
| .002 | .1440562297/.0896248875 | .0740762243/.0111089314 | .0027136081/.0002892831 |

All 15 sampled errors decreased, not monotone under all refinement. At k=.1, monopole continuous 3.8144169765e-6; new values 1.4703005764e-6,5.8726306558e-6,4.4956486782e-6,3.9215736862e-6,3.7379330600e-6. Old FV fine .006 coefficient .0249515043246582; new 5.872630655767708e-6. Remaining higher-moment discrepancy not zero. Crucial support boundary: integral stops at physical epsilon=.04 but nonzero weak loads extend to final node at .042 on .006 and .003 meshes (node at .04 on other meshes). An actual nodal forcing or piecewise reconstruction can extend effective discrete support; must account for this and preserve causal margin before source acceptance. Weak functional and native FV diagonal Riesz identification is a candidate, not yet the consistent Galerkin mass/action or a proved TT-conserved reconstructed stress. No source fitting or filtering. No propagation, endpoint/receiver parity or full time-indexed ledger executed; earlier full checkpoint files absent. Existing LXIV fixture remains accepted only within scope.

LXVI.1 exact basis reproduction PASS; LXVI.2 first two moment cancellation/numerical quadrature PASS; LXVI.3 sampled spectral comparison improved (accuracy/convergence OPEN); LXVI.4 support/action/TT and causal geometry OPEN; LXVI.5 actual candidate source integration and same-clock A/C receiver comparison OPEN; LXIV.6–9 original time-indexed residual ledger, tangent mismatch, checkpoint transport, typed hyperfabric OPEN. Next factor out the tested weak-load producer, check native mass versus Galerkin Gram and support/causal bound, then run unchanged vs candidate source on original A/C carriers with actual production solver and checkpointed source/transport/receiver ledger. Do not independently develop #1530 frame geometry.


## Maximum-cut LXVII — stable reusable source, support and weighted Gram (2026-11-20)

Live starting heads #1527 13366fc202f9f35505045eacd797ab62108e80e3 and #1530 700012f6210b08fd34ae69f23233c9bcf102eb78. Inspected #1530 Docs/physics/KKRadialSourceMomentRefinement20261120.md: that lane separately owns minimum weighted L2 moment interventions and native operator-source variants, mode-4 source-bank compliance sweeps; its operator source can fail the support guard. Do not equate these with our weak-load source or reuse its mode-4 results as mode-3 propagation. Maintain distinct candidate constructors.

Original FV source byte-exact local blob dec4e79e3a4899952a5deceb786324bc0745982c, kept unchanged. New opt-in scripts/ksw668_f8_weak_source.py commit 71066652ea2e1882b6efda0486448ca185dd7811 blob 69f35c6569667034214035d810dee06251a6d2ad; executed scripts/check_f8_lxvii_gram.py commit bd9f08335bdc0637559e640d81a763b245c3301c blob d65412236cd7d21f36dcb13b895c5ba2d0f764c3; both local git hash-object == remote blob. Initial primitive integration coefficient-level quadrature check FAILED at ell4 origin, dr=.008 (128 versus 256 difference .00049494, 256 versus 512 difference .00552184). Original lambdified primitive contains numerically cancelling exponentials/rational factors. Do not relax tolerance. Use exact factored normalized TT derivative profiles P_l(u²) exp(1-1/(1-u²))/(1-u²)^8, evaluated using log of gap and direct weak quadrature on each radial interval. Local SymPy checks 3 factorizations + 3 original weighted primitive derivative identities PASS. This is the same analytic source, not a new profile. Reusable uniform-grid producer rejects insufficient source extent before outer Dirichlet node and returns native W^-1 weak load. 256/512 coefficient comparisons PASS on 5 meshes with rtol=1e-8,atol=1e-6; 30 moment checks PASS at tolerance 1e-8. Maximum monopole M1 abs 6.48015e-12 (256). This is numerical quadrature, not rigorous bound.

Full hat basis on [0,outer node], restricted zero outer Dirichlet dof, G consistent Gram, D full row sum then restricted, W original native FV mass. Exact origin D00/W00=2^(d+1)/(d+2), G00/W00=2^(d+3)/((d+2)(d+4)), 6 SymPy checks PASS. D/W maximum at origin 3.2,28.4444444444,315.0769230769. Actual normalized Gram W^-1/2 G W^-1/2 on 15 active meshes has positive minimum eigenvalue >1/3 in tested configurations (not a proved uniform lower bound); max eigenvalues ~1.892657453,10.359534737,84.024174654 by ell. Polynomial 16-node Gauss quadrature exact in exact arithmetic, numerical eigenspectrum only. Nonzero positive neighbor Gram and different D/W show G,D,W not interchangeable. D-G is a graph Laplacian (sum of positive interval offdiag weights times squared neighbor differences, zero outer value); weak source W^-1 b preserves native work pairing algebraically, not full Galerkin action equivalence or reconstructed TT conservation.

Original rx at t=12, inside_chord=.012, log(12) photon reach. For dr=.008,.006,.004,.003,.002 loaded node last=.04,.042,.04,.042,.04; shell edge margins .00845911117,.00745911117,.01045911117,.00895911117,.01145911117; reconstructed hat support margins .00445911117,.00445911117,.00845911117,.00745911117,.01045911117. All exceed dr/2 on these five meshes. This is geometric source-support guard only, not a finite-speed numerical theorem or far receiver causal-null acceptance. No changed production default. No full propagation or adjoint ledger in this audit. LXVII producer, factored profile exact bridge, numerical Gram and support guard PASS; mass/action consistency, TT reconstructed stress, original propagation and full time-indexed residual ledger remain OPEN. No CI or Agda acceptance.


## Maximum-cut LXVIII–LXIX — original-domain A/C source intervention (2026-11-20)

Starting head 53805768eb3d066fb4fbb72e4fa0c17dc13c6465. Production propagate opt-in weak_source_load implemented at 34e09726c0f4f27f452dbff47ac60c0c2c58ee26 (default false, requires conservative mode3, checks hat support guard, source provenance receipt, config flag). Native checkpoint producer hash extended at fafe38d05d93452eecca8635b1d89e1c51def495. Native checkpoint old identities intentionally incompatible after code/config changes; no acceptance of old checkpoints. Existing original mode3 stage, Newton clock, read_all and original source untouched in default numerical path. Source variant remains diagnostic; no action/TT equivalence promotion.

Local full-duration execution: complete solver unavailable in container and direct raw GitHub download failed DNS. Extracted native stage source local blob e46e91f7319b1483d1e349e94f28cbe6d77d782a, exact source producer blob dec4e79e3a4899952a5deceb786324bc0745982c, weak source blob 69f35c6569667034214035d810dee06251a6d2ad. Original Newton clock, mode3 stage and SSPRK3 chronology, cubic corrected full-spatial E4/E5 FD and tangent readouts transcribed into diagnostic replay. Local script initially imports native_stage, later equivalent extracted module name ksw668_f8_tt_multipole (completed C1 readback rerun). Committed replay scripts/check_f8_lxix_source_replay.py at 24a11ff295b06f554ce8fb717163d5663c317b8e, local final git blob f4cafa1a79d2559364da6ff14cdb6fce9d5afdce matches remote. Diagnostic checkpoints atomic rename with source array check, not full NativeCheckpoint identity; use separate workdir for replay. Native driver scripts/run_f8_lxix_native_source_matrix.py at 764d0d92a4baaf532838a3f2b435dd95053b54e0 is implemented but not executed end-to-end. Re-run exit75 with new native checkpoint directory, e.g. OPENBLAS_NUM_THREADS=1 python scripts/run_f8_lxix_native_source_matrix.py A1 --budget 12. No CI.

Four full-domain diagnostic replays A0,A1,C0,C1, dr=.008/.006, dy=.012, r_outer=3.01,y_outer=2.01, eps=.04,pulse=.065,final_t=12,dt=.0011998047821762945,2259 completed steps each incl lookahead (9036 total). Source representation alone varied within each mesh. All finite. A0 and C0 aggregate near E4 match previous LVI production values within 1.35e-18 and 1.06e-17 absolute respectively; this is scalar reference parity, not full endpoint equality or literal complete native receiver parity. Receipt Artifacts/ksw668/ads5_f8_LXIX_source_intervention_20261120.json committed at 378c3c0b5b1bc86c6fffed26843eb44137b39f60 retains all 96 signed per-mode coefficients (4 runs x 2 locations x 3 modes x 4 receivers).

| run | near E4 | near E5 |
|---|---:|---:|
| A0 | -2.7963989699297e-5 | -2.2844428402125e-6 |
| A1 | -2.7325210541697974e-5 | -2.009738818203833e-6 |
| C0 | -6.197097936602453e-4 | -1.843947415553618e-5 |
| C1 | -1.456021577829e-4 | -1.324166912931084e-5 |

Signed C-A refinement discrepancy reduction ratios (magnitude old/new): near E4 5.00305273, E5 1.43831299, E4t 5.00231340, E5t 1.41513040. Near E4 original -5.91745804e-4, weak -1.18276947e-4. Source intervention A +6.38779158e-7, C +4.74107636e-4. Original near E4 mode defects [-6.75851273e-4,+8.59370869e-5,-1.83161806e-6]; weak [-6.78086561e-5,-4.82315084e-5,-2.23678276e-6]. Thus monopole discrepancy improves substantially but quadrupole changes sign and hexadecapole worsens; no uniform improvement claim. Far refinement discrepancy E4 old +7.85209829e-6, weak -1.15862842e-6 (6.7770634 smaller magnitude); far receiver still nonzero, no causal-null promotion. Factorial relation new=old+deltaC-deltaA evaluated for all 24 mode/location/channel entries, maximum absolute numerical closure 8.131516293641283e-20. This is an endpoint identity, not time-resolved attribution.

LXVIX implementation gates: opt-in native source/config integration IMPLEMENTED (not end-to-end accepted); full-duration extracted-stage A/C replay PASS 4/4; prior near E4 scalar controls PASS; signed endpoint factorial arithmetic PASS 24/24 tested; native full production runs, all receiver and state parity, NativeCheckpoint resume/identity tests for new flag, same-action source conservation, physical stability/convergence and full signed time-indexed ledger OPEN. Next execute native driver on all four labels and compare 96 coefficients, then reuse #1530 transpose and corrected covectors for checkpointed source/transport/receiver time ledger, tracking coarse tangent noncommutation. No new moving-frame implementation. No physical convergence or Agda kernel promotion.


## Maximum-cut LXX–LXXII — Bishop/Paper 9 constructive weak-load enclosure (2026-11-20)

Donor reconciliation: #1529 f5e6dd37492a0808503ec9be5d8bdcd223085be9 controlling constructive constants / Klein j roadmap, #1478 fb374e50e59a98e2b8a1eee215c77428c5728b68, #1530 2a1fb409e7396b4dff5f8e799c33eaff12806312. Existing BishopOriginalExponentialUniformCompactTailExact.sourceExpUniformLimitError is the compact-uniform original factorial-series analytic owner; exact rational evaluator below is not yet an Agda import or same-object proof. Paper9 consumer-selected jet technique motivates source-covector-only accumulation, not a modular identity for F8.

New scripts/check_f8_lxxii_rational_load.py commit 5d043b3b49c8430df9aea62b94e5a6259f538a25, local/remote Git blob d80c9dcba76cd7480d99be21925bf70aed5018d2. Executed locally against original opt-in weak source blob 69f35c6569667034214035d810dee06251a6d2ad. Exact decimal dimensionless meshes h=1/5,3/20. Rational negative exponential via halving to [0,1], alternating degree-25/24 bounds, 80-bit outward dyadic squaring. Common factor v^-8 exp(1-1/v) has derivative sign 1-8v, bound by endpoint extrema plus v=1/8 maximum. Rational polynomial Horner interval, monotone radial power and r² hat interval products; integrate by interval rectangles on each mesh interval up to u=.99. Endpoint collar uses e<3, exp(1/v)>=v^-50/50!, v<=1/50, hence absolute integral <=3 |c| ||P||_1 50! (1/50)^42 times actual overlap length, independently for each hat. No float arithmetic in enclosure construction. Local 32/64 subdivisions per interval: all 39 weak-load enclosures nested and contain the corresponding floating producer coefficient multiplied by exact dimensionless W (membership check, not proof of correct rounding). Max 64-piece enclosure width per ell: A 674.4921551535892,1069.5138296493444,26.23302602855665; C 490.25892850580414,731.4999513814753,16.86060675462044. These broad interval enclosures are an initial certificate, not a useful precision or receiver-error acceptance. No claim of arbitrary-precision convergence of fixed 80-bit evaluator. Exact rational mesh versus float-native mesh discrepancy not separately bounded. No Agda kernel or rigorous native floating propagation error bound.

Consumer source sensitivity K=sum_(n,s) B_(n,s)^T p_(n,s), using homogeneous linear native stage and actual observation injections. For coefficient sensitivity K and dimensionless load b=W s, exact algebraic deltaJ=K^T W^-1 delta b, bound sum_i |K_i| eta_i/W_i if eta_i encloses error to chosen reference. Need actual K and certified arithmetic error before calling this a receiver certificate. Full temporal ledger retains stage insertions separately. Next tighten integration via derivative/Taylor or Bernstein interval quadrature and adaptive subdivision, retain original source normalization and exact endpoint collar, compare against existing oracle. Local full production solver still absent (extracted stage only), earlier LXIX four diagnostic checkpoints available. No new propagation, native restart or receiver parity acceptance. LXII–LXIX previous scope unchanged. LXXII rational enclosure implementation and finite containment PASS, sharp useful precision, native float mesh weld, Bishop kernel, consumer transport and physical convergence OPEN. No CI initiated.


## Maximum-cut LXXIII–LXXV — constructive Taylor source adapter (2026-11-20)

Reuse audit: BalabanClayCommonTaylorRemainderToEnclosureExact (ordered remainder transport, analytic premises separate), BishopNegativeExponentialQuarticBracketExact, BalabanP33BishopTaylorPolynomialFormExact, Docs/proofs/AnalyticKoenigsComplexCompositionMajorant20261110.md (positive finite Cauchy-composition majorant, not itself kernel acceptance). No duplicate general Agda Taylor calculus. New executable source-specific adapter scripts/check_f8_lxxv_taylor.py commit cc89ce5e9bcfe909329ebde1a2b5c16e11d251ea, local/remote Git blob 041f88a4c2b2a7880dd4a9e9c36ea4f8685b67cd. Imports existing rational enclosure evaluator d80c9dcba76cd7480d99be21925bf70aed5018d2 and compares original weak source 69f35c6569667034214035d810dee06251a6d2ad; both local hashes match. 

Panel coordinate u=c+Rw, R=(1-c)/2; recursively halve until r=(y-x)/(2R)<=1/8. A=1/(1-u²), A0=1/(1-c²); nonnegative reciprocal coefficients by two-term recurrence. E=exp(-(A-A0)) coefficients by nE_n=-sum_j j A_j E_(n-j). Truncated rational convolution degree N=20 for A^8, E, TT polynomial, radial measure and hat. Scalar prefactor exp(1-A0) enclosed by existing expneg. Positive majorant at s=1/2 uses A(s)^8 exp(1+A(s)-2A0), absolute TT polynomial, radial power and absolute hat coefficient sum. Geometric tail bound (r/s)^(N+1) times this full majorant; integrated error <= panel length times bound. Exact integration of even coefficients, odd terms cancel. Existing .99 endpoint collar retained. Classical power series identities justify the mathematical enclosure; original Bishop/Agda identification still OPEN. 

Executed exact script locally with timeout 90s, exit 0. A/C 39/39 floating source load membership PASS, exact decimal mesh assumption. Maximum widths for ell 0,2,4 respectively A 6.011287064899487e-6, 1.24824695125466e-5, 3.7028626733927685e-7; C 5.764663747625376e-6, 1.1998844710515312e-5, 3.5740422526794345e-7. Compared to prior LXXII reported maximum widths, improvement roughly 4.7e7–1.1e8 fold. No per-node nesting against LXXII rerun, no receiver sensitivity/error acceptance, no finite-precision native mesh or floating evolution certification. Original production emitter unchanged. Next: tighter degree/panel budget and exact moment compatibility, native adjoint coefficient sensitivity and weighted enclosure consumption; complete native propagation and checkpoint restart gates remain OPEN. No CI or Agda execution.


## Maximum-cut LXXVIII — 23 November 2026 live PR and exact joint-moment acceptance

Live branch audit (do not confuse earlier 20 Nov heads with latest): default branch `master`; #1527 starting head `fc5198a36e1309cfbcf358fdc32eb59cabc4082c`; #1529 `8c6dd40630689b0b12f08f9a2d21f6333b89b81c`, #1530 `01c6239e7d8a9dba1447a4d276eb311a3cbda5d9`, YM #1536 `3931b2598d501ba35756046cf6742630e8bcfcd5`, RH #1533 `287087f698f4e6fdaf60c8fd16a77314634ae049`. Existing Bishop exponential and #1529 positive-composition/dyadic machinery retained; not duplicated. #1530 owns adjoint kernels and native reverse stage; no new independent full gravity adjoint claimed.

Actual four-row exact rational homogeneous joint source system for b=(b0,b2,b4):
(1) sum_i b0_i=0,
(2) sum_i u_i^2 b0_i=0,
(3) sum_i b2_i=0,
(4) 9 sum_i u_i^2 b2_i -40 sum_i b4_i=0.
The last row is source-shared B2: 9*(120 B2)-40*(27 B2)=0, not physical C3 symmetry. Native dimensionless weak load b_i=W_i s_i; `u_i=i*h` exactly rational on idealized decimal mesh h=1/5 or 3/20. No replacement of source emitter.

New executable script `scripts/check_f8_lxxviii_joint_moments.py` committed at `d1d7ef5dae84ecf904a066d75116f998544f8eb2`, blob `3ff32a6240e134807aff176549a0bc50dfcc158c` remote readback true. Reuses existing `check_f8_lxxv_taylor.enclose` and `ksw668_f8_weak_source.weak_source`; records producer binary64 values as exact fractions and converts to exact rational shell-volume loads. Builds independent exact-error boxes and signed moment defects d=-M*bhat. Exact dual bound for arbitrary *rational* observation sensitivity c and multiplier lambda: c^T e <= sum_i max((c-M^T lambda)_i l_i,(c-M^T lambda)_i h_i) + sum_j max(lambda_j d_j^-,lambda_j d_j^+). This is an arithmetic consumer, not an actual native gravitational sensitivity yet.

Local equivalent-source regression (exact-rational Taylor and weak-source definitions reconstructed from committed prior source, full-volume native stage not used) ran under 90 s guard: h=1/5 18 variables, 4 constraints, max binary64 defect 5.7389206013518214e-12; h=3/20 24 variables, 4 constraints, max defect 5.90905404497877e-11. All exact row-versus-box consistency checks pass. Stronger than numerical HiGHS feasibility: both meshes have exact Fraction feasible witnesses, explicitly solved with a 4x4 rational pivot correction from interval midpoints and checked all box inequalities and all 4 exact equations; A pivot coordinates [5,4,11,17], C [6,7,14,22]. Independent nontrivial exact kernel control and rational signed dual tests including nonzero reference conservation defect PASS. Local run used a closely corresponding implementation; exact committed script blob was read back but not itself rerun directly from remote due container DNS. Scope: numerical floating source membership inside prior Taylor certificates was assumed from the regenerated 39 coefficient checks; complete remote exact-head script acceptance pending literal replay. The source loads' approximate binary64 geometry is not itself a certified input-rounding bridge. No source-specific B2/B4 independent enclosure or rigorous end-to-end receiver bound.

Remaining critical: restore/download full production solver locally; run original four-way A0/A1/C0/C1 `run_f8_lxix_native_source_matrix.py`, verify all 96 per-mode near/far receiver coefficients and native checkpoint restarts. Reuse existing #1530 native adjoint source sensitivity to supply real c=W^-1 K then consume the joint moment dual; do not substitute synthetic sensitivity or declare full temporal dual ledger complete. No new native propagation, CI, Agda kernel, physical convergence or stability acceptance in this round.


## Maximum-cut LXXIX — genuine native-stage radial source VJP and rational joint dual (2026-11-23)

Source-owner correction: #1530 `warp_native_weighted_adjoint.py` time-series kernels are derivatives with respect to *temporal amplitude*, not the spatial source coefficient. The existing original `ksw668_f8_tt_multipole.stage` mode3 has unique non-affine source Jacobian `d(Mdot[q,0,i])/d(src[q,i])=-4*amplitude/dy` (projected last radial node fixed zero). Reuse `warp_stage_adjoint.transpose` as the exact time-dependent homogeneous Jacobian transpose, and reverse the *actual SSPRK3 stage composition*; no new general transpose or unlicensed C3 physical symmetry. The spatial source VJP is accumulated at stages 0,1,midpoint with coefficients `h, h/4, 2h/3` against the proper adjoint substages. 

Committed `scripts/check_f8_lxxix_native_source_vjp.py` at `519b8eabd0d455319aab3f9a8a75d2f0374de8fc`, readback blob `33c6b69cd993fbce1e7c4c74434e54d8cd51bd33`. The script directly imports the original stage, existing #1530 transpose, native weak producer and prior exact rational Taylor/joint-dual owners, with no copied generic adjoint. The fixture observes *only the corrected full-spatial radial Delta3 part* at the selected radial interpolation node, not E4/E5 (time second derivatives and full receiver covectors are separately open), over five SSPRK3 stages. Test parameters dr=.008/.006, dy=.012, dt=.00018, three multipoles, six normal cells, 9 radial cells, source footprint 6/8, nonzero five-point temporal drive, 4 joint moment rows. The original source integration enclosures are dimensionless exact-rational-mesh bounds, not a binary64 geometry envelope. 

Locally independently transcribed native stage and existing transpose: large-valued bilinear transpose defect 2.3283064365386963e-9 absolute (relative control PASS), 5-step spatial-output source contraction error 2.7755575615628914e-17 absolute, corrected Delta3 spatial covector. Exact rational source VJP dual fixture, using actual forward/adjoint-derived float K treated exactly as rational input: A source-space error witness 2.407576685819063e-11, box interval [-3.671768719689926e-5,3.671765733436061e-5], joint-moment candidate [-3.5565484734833045e-5,3.556546145010743e-5]; C witness -3.360802227042941e-12, box [-1.2483056145128373e-7,1.2482341231257336e-7], joint-moment candidate [-3.821392462282717e-5,3.821399692777682e-5]. Both exact rational sign-consistency tests PASS. The C candidate is **worse**; choose the intersection or tighter of valid bounds and never force a benefit from projection. Signed floating conservation defects from LXXVIII preserved as exact binary64 rational data. Local script followed the committed mathematical structure, while the *literal exact committed remote blob* was not run directly (container cannot download GitHub); no exact-head execution PASS claimed.

Latest adjacent heads inspected: #1529 `8c6dd40630689b0b12f08f9a2d21f6333b89b81c` exact pi COMP3b selective prime valuations (finite identity PASS, performance negative control vs cross-GCD); #1530 `01c6239e7d8a9dba1447a4d276eb311a3cbda5d9`; YM #1536 `3931b2598d501ba35756046cf6742630e8bcfcd5`; RH #1533 `287087f698f4e6fdaf60c8fd16a77314634ae049`; default master. No cross-PR ownership overwritten.

LXXIX scope: native source-Jacobian interface DERIVED and original-stage finite regression PASS; genuine five-step source VJP versus forward PASS on local counterpart; A/C joint moment rational signed dual fixture PASS; end-to-end production 2259-stage clock, literal committed-source execution, full 96-coefficient observer adjoint including time/tangent, floating-adjoint arithmetic certification, native checkpoint restarts and physical convergence all OPEN. Next apply existing original `read_all` observation covectors at three endpoint times to the same SSPRK3 reverse path on full A/C physical clock, preserving all original code and shape; then compare to saved LXIX source-intervention receiver differences and calculate certified load-to-receiver interval with a numerical-adjoint rounding ledger. No CI or Agda kernel executed.


## Maximum-cut LXXIX — source-owner weld audit, independent local four-mesh negative control (23 November 2026)

PR #1530 at inspected head 01c6239e7d8a9dba1447a4d276eb311a3cbda5d9 owns existing native SSPRK3 receiver/adjoiner and a separate KSW/F8/YM/NS acceptance ledger. This PR #1527 owns the original source-integral, certified weak-load and exact four-row joint-moment calculation. Existing TOE physical non-promotion and time-indexed hyperfabric donors remain canonical; do not create a new ontology. Joint moment rows in scripts/check_f8_lxxviii_joint_moments.py are certified only for its own rational weak-load and enclosure premises. They must not be identified with cell-centred moments of the other native exact_cell_averages producer without a same-load bridge.

New executable regression scripts/check_f8_lxxix_fv_joint_row_diagnostic.py uses original ksw668_f8_fv_source_flux.exact_cell_averages with epsilon=.04, physical dr=.008,.004,.002,.001, extent .096, and normalized dimensionless shell loads b_i=s_i V_i/epsilon^(3+4q). Executed locally using reconstructed original source definitions, with 90-second process guard, exit 0. Monopole and quadrupole total masses near zero (max abs 2.85e-12 / 1.49e-12); fourth masses 2.5761698809461437, 2.5761698809432354, 2.576169880949745, 2.576169880942458. But applying 9 sum_i (r_i/epsilon)^2 b2_i - 40 sum_i b4_i to these *centred, native cell-average* loads produces 49.0013650981, 92.4978021863, -8.5564478470, -1.7087920221 respectively. These are NOT violations of the exact continuum identity: cell averages conserve their base shell moments but do not supply exact within-cell u²-weighted second moments; separate weak-source and native source producers may also differ. Native-to-exact source load identity, moment-corrected within-cell coefficient and certified receiver sensitivity are OPEN. Current float mesh observations are not rigorous interval bounds. No claim of continuum convergence or production physical sensitivity. Next compare the *same* exact source load arrays at each mesh, certify within-cell moment reconstruction (or export an additional conservative second-moment channel), then contract with #1530 native adjoint K through existing #1527 four-row rational dual. Keep separate radial/normal/temporal convergence gate OPEN.


## LXXX — P0 same-source within-cell moment repair (2026-11-23)

P0 priority: reuse the exact original source primitive, original native finite-volume source and original receiver adjoint; no independent source model, no ontology replacement or physical promotion. Four meshes dr .008/.004/.002/.001, epsilon .04, native coefficient loads s_(q,i)*V_(q,i)/epsilon^(3+4q). The previous 9 sum_i (r_i/epsilon)^2 b_(2,i)-40 sum_i b_(4,i) defects +49.001365, +92.497802, -8.556448, -1.708792 are expected negative controls: u_i^2 is not the within-cell moment of signed quadrupole load. From existing primitive p2 with p2'=u^6 s2, exact integration by parts on each support cell gives ∫[a,b]u² p2'(u)du=[u²p2]a^b-2∫[a,b]u p2(u)du. Same producer, no altered source evolution. Local quadrature using reconstructed owner gave corrected defects -6.96e-13,+1.19e-10,-1.56e-10,+1.40e-10; constant corrected moment ~11.449643915316 and native l4~2.576169880946. New scripts/check_f8_lxxx_secondary_moment.py reuses production functions; literal committed script execution still required, and these numerical quadratures are NOT rigorous rational bounds.

Cross-PR: #1530 source-active N=4 native reconstructed stage/receiver VJP, 39 unit source-cell directions, 6 channels and 3 output modes; local order3/4 max discrepancy 3.109e-15/3.553e-15; original source reconstruction 5.42e-20/2.71e-20. Failed first version from erroneously broadcasting a same-mode sensitivity across different multipoles, fixed by diagonal source/observed mode indexing. Original #1527 source certificate and #1530 native receiver should weld through same coefficient array and source-to-weak-load Jacobian C=K/W. Still OPEN: exact certified Taylor-enclosure to native double-array bridge, binary64 mesh rounding, rigorous floating source/adjoint accumulation bound, full production multi-time 96-coefficient receiver, strong trace/continuum, Agda P0 carrier instantiation and physical claims. YM remains limited to existing CMP102 owner; RH/NS P0 untouched.


## Maximum-cut LXXX — original four-channel, three-time Weyl source VJP (23 November 2026)

Reuse-first owner: original `scripts/ksw668_f8_tt_multipole.py` normal_order=3 source stage and corrected `read_all`; #1530 `scripts/warp_stage_adjoint.py` homogeneous transpose (not the temporal-amplitude kernel in warp_native_weighted_adjoint). LXXVIII four-row exact-rational source conservation remains the separate consumer. New `scripts/check_f8_lxxx_four_weyl_source_vjp.py` committed at `a3fa8a5e86ab1c9791d96304148ed10ce9ed8c4e`, readback Git blob `9eb35b18896a8a25eb737cbf064559209a3f9a6f`. This imports original stage/transpose rather than reimplementing those generic operators. No CI.

Build the *actual observer formula* for three terminal snapshots at n-1,n,n+1: the corrected full spatial laplacian Delta3 radial cubic interpolation in E4/E5; E4 factor -1/(4t²), E5 -1/(2t²); original S=sqrt(1+t²)/t and Se=-1/(t sqrt(1+t²)); temporal FD H_TT and H_T for direct readouts, and stage characteristic Udot=.5*((1+v)P+(1-v)M) plus its three-snapshot difference for the tangent readouts. E4 and E5 share timing, differ in 2S H_T and -Delta3 terms. Source derivative in original native mode3 is -4 amplitude/dy inserted ONLY at M[q,y=0,i]; SSPRK3 transpose accumulates three source injections each stage with the actual stage coefficients. The observation injects adjoint covectors at n-1,n,n+1 at the appropriate reverse-time locations. No radial C3 physical symmetry or old Hxx curvature substitution.

Independent local executed fixture `/mnt/data/check_f8_lxxx_weyl_3time_vjp.py` uses an exact transcription of the original stage and #1530 transpose (it does not import original entire production module, which cannot be retrieved directly by container DNS). Five SSPRK3 steps, 3 modes, 6 normal cells, 9 radial cells; dr=.008/.006, dy=.012, dt=.00018; nonzero pulse amplitudes on each stage and two independent source profiles. Near/far test radii 4.35dr/5.25dr are **fixture radii, not original physical near/far worldline**. For each mesh, 4 Weyl channels x 3 modes x 2 test radii=24 observations: independent direct three-snapshot readout vs constructed linear observer, observer forward vs discrete VJP, and source-intervention difference vs K dot delta source. A max absolute forward-VJP residual 3.608224830031759e-16, intervention 6.800116025829084e-16; C 2.3592239273284576e-16 / 2.185751579730777e-16. All 48 forward/intervention comparisons and independent scalar formula readbacks PASS under local numerical tolerance. This establishes the finite native-stage four-channel observer/source-space architecture only.

Important remaining gates: literal exact committed script replay with production imports (remote blob has been read back but not executed directly), actual t=12 physical clock and original near/far receivers, source intervention parity against all 96 previously recorded LXIX output coefficients, exact-rational moment-dual projection using *full production* source sensitivity, float numerical adjoint error enclosure, native A0/A1/C0/C1 production restart and checkpoint receipt. Do not promote finite fixture to full physical original Weyl acceptance, temporal provenance, Agda kernel or continuum convergence. No GitHub CI executed. Follow next with full production/checkpointed runs; verify all original numerics before attempting further abstract welds.


## LXXXI — P0 native FV / weak Taylor source nonidentity and frozen-adjoint interval (2026-11-23)

Reused existing original native finite-volume source, separate certified weak-source producer, Taylor rational enclosure, and native N=4 39-coordinate source VJP from #1530; no new physics or TOE carrier. Local original source arrays (3 x 13, epsilon=0.04, dr=0.008) differ: max array discrepancy 838.2672809129574 and normalized per-cell source load discrepancy 12.09776969178153. The N=4 exterior receiver at rx=0.073 differs between the sources: order3/order4 norm 2.939321888986697e-5 / 2.9297556802992786e-5, maximum coefficient 1.6600221520617364e-5 / 1.6546143844997105e-5. Exact binary64-rational K times binary64-rational source differences reproduces forward model switch to within 1.02e-20 / 2.37e-20 in native floating arithmetic. Both source sensitivity controls PASS.

Applied the existing #1527 Taylor rational h=1/5 enclosures to the separate weak-source producer, with 18 output rows and 39 native sensitivity coordinates. Exact Fraction box contractions with measured binary64 adjoint coefficients held fixed give maximum interval widths 1.7210384464403598e-11 / 1.715440344705584e-11 for normal orders 3/4. The native FV-versus-weak model discrepancy exceeds these widths by factors about 964547 / 964542. The separate weak-source interval is NOT a certificate for the original native FV source. Source membership, frozen-sensitivity linear contraction and exact rational arithmetic tested locally both orders within 90s; no CI.

Strict authority: frozen binary64 K is treated as exact rational DATA for this conditional algebraic result. The analytic Taylor enclosure is inherited from the existing source owner's assumptions; rigorous binary64 adjoint propagation, original FV emitter enclosures, exact floating mesh rounding, physical source-to-weak producer identity, full 96-component production readout, strong trace, and continuum accuracy remain OPEN. P0 next is to certify the ORIGINAL native FV coefficients using original compact-source primitive and within-cell moments, then contract them with native K and attach a floating propagation ledger. Do not change the original FV evolution, conflate weak and FV producer, or promote Agda/TOE/Clay physical claims.


## LXXXI.02 — original FV mathematical-source enclosure, strictly separate binary64-emitter check (2026-11-23)

New script scripts/check_f8_lxxxi_original_fv_interval.py committed on this PR. Reuses existing exact-rational expneg interval donor and the original compact-source primitive identities, not the unrelated weak-source interpolation. The three exact real primitive ratios to the common bump exp(1-1/(1-u²)) were derived with SymPy from the ORIGINAL source p0/p2/p4 forms. q0/q1 cell mass is p_q(b)-p_q(a); q2 is p4(b)-p4(a)+27 integral_a^b u² bump(u)du. Bump decreases monotonically for u>=0, so 256 rational panels enclose q2 integral using lower f(y), upper f(x) and exact integrated u² weights on each panel. Full exact interval arithmetic for all 18 nonzero mathematical FV source masses on h=1/5: max mass-box width 0.004861137431069842; the existing float original FV producer is NOT always inside the extremely tight bounds (max observed signed cell mass gap 1.277414293298663e-12). Do not claim emitter rounding coverage. When contracting these *mathematical original FV* boxes with frozen measured K from the separate native source VJP, 18 receiver outputs attain max interval width 2.1184097763629975e-10 / 2.1118369979323962e-10 for normal orders 3/4. Native float receiver estimates are in some cases outside these boxes by max 1.4524933446464144e-18 / 1.447753781417415e-18. These are measured mathematical interval-versus-producer differences, NOT rigorous float rounding bounds. Local equivalent source execution PASS for rational box construction; literal committed script replay and certified source/adjoint native roundoff bridge OPEN.

Interpretation: the large FV-versus-weak producer mismatch was a wrong-source substitution. We now have an original-FV-specific *real-arithmetic conditional* interval at fixed rational mesh and frozen K, but it still cannot certify native binary64 emitter membership, evolving nonfrozen arithmetic, original full physical production, continuum refinement or Agda proof. P0 next: rigorous float source emitter rounding (including SciPy quadrature), native-stage adjoint rounding ledger and the 96-coefficient production original guarded receiver; no alternate source or time ontology. Keep all physical/Clay/TOE promotions OPEN.


## LXXXII — P0 exact-rational a posteriori original-FV emitter receipt (2026-11-23)

Reuse #1527 canonical original finite-volume source, exact rational source boxes (LXXXI), original inverse radial shell-volume map, and #1530 native source-adjoint evidence (six channels, three output multipoles, three source multipoles, 13 radial coordinates). Added executable scripts/check_f8_lxxxii_emitter_receipt.py on this PR, accepts --panels and optional --adjoint-npz evidence. No new physical source, Agda owner, or duplicate roadmap.

Local Python NumPy/SymPy/SciPy/Numba fixture: eps=.04, dr=.008, idealized exact rational h=1/5, 39 source-array coefficients (18 potentially nonzero); source mathematical FV intervals formed from original compact bump primitives p0,p2,p4 and monotone fourth remainder. SymPy independent identity check: all three closed-form primitive coefficient ratios match original symbolic derivatives exactly; f'(u)/f(u)=-2u/(1-u²)² <0 on (0,1). Source interval mass bounds mathematically conditional on established rational expneg enclosure donor. The ORIGINAL emitted binary64 source array is treated as fixed exact rational data for this finite audit; previously saved native K for orders 3/4 treated as fixed exact rational data, and its original source-array identity checked bitwise.

For each exact native mass mhat and mathematical interval [l,u], use exact E_mass=max(|mhat-l|,|mhat-u|), then E_coeff=E_mass/W (ideal rational shell W). This yields an a posteriori absolute error bound |m_true-mhat|<=E_mass, subject to validity of [l,u] and the chosen grid identification; it does not assert correct rounding of the original SciPy emitter. For frozen source Jacobian c, sum |c_i| E_coeff_i bounds its linear receiver discrepancy for any mathematical original FV source admitted by the cell boxes. Tested locally with separate 90-second process guards and checkpoints, 256/1024/4096/16384 monotone bump panels. Each PASS on both normal orders, 12 binary64 emitter masses outside mathematical source boxes in all panel configurations, maximum required mass interval inflation 1.277414293298663e-12. Frozen 18-output max absolute receiver error upper:
- panels 256: order3 1.0624426837859848e-10, order4 1.0591459073587997e-10;
- panels 1024: order3 2.6500336516550148e-11, order4 2.641811193538773e-11;
- panels 4096: order3 6.621297079572602e-12, order4 6.6007530831764714e-12;
- panels 16384: order3 1.6550947396991658e-12, order4 1.6499594765865898e-12.
These are finite-grid mathematical-source vs measured binary64-emitter **conditional a posteriori bounds**, not an independent floating algorithm error proof. They cannot be used as rigorous production receiver numerical-error bounds while K itself is unbounded as a computed operator. Weak/FV producer discrepancy is not confused with emitter error. The existing original source mass conservation, VJP parity and finite receiver algebra remain previous local receipts only, not replayed production/Agda certificates.

Still P0 OPEN: source mathematical interval proof/admissibility of expneg donor in formal kernel, exact real grid-to-native binary64 geometry effect beyond idealized h, prospective IEEE/libm/SciPy emitter roundoff for arbitrary meshes, native evolving adjoint K and its floating error, original 96-output guarded production receiver, spatial and strong-trace convergence, literal Agda carrier and physical/Clay/TOE authority. Next cut: source-specific analytic higher-order enclosure for fourth remainder (improve first-order 1/panels), verified floating/native sensitivity ledger and full original receiver. No local shadow roadmap; this PR remains canonical.


## Maximum-cut LXXXIII — P0 second-order original-FV q4 rational interval (23 November 2026)

Source donor reuse, no new physics: script scripts/check_f8_lxxxiii_second_order_original_fv_interval.py reuses original FV primitive, existing exact-rational bump/expneg donor, native source exact_cell_averages, and separately supplied native source adjoint K. For f(u)=exp(1-1/(1-u²)), t=(1-u²)^-1 >=1, f''=f(4u²t⁴-8u²t³-2t²). Bound |f''| <= e(4·4!+8·3!+2·2!) < 444 using t^n exp(-t)<=n! for t>=1. On each rational panel [x,y], exact integrated u²-weighted linear interpolation coefficients and remainder <=37 y²(y-x)^3 bound integral u²f(u). Intersect this with the previous monotonicity enclosure (both intervals contain the same mathematical source integral). Retain original p0/p2 endpoint primitive masses and p4 endpoint plus 27 integral u²f. Rational interface shell weights and original K frozen binary64 as Fraction; not a floating-adjoint or PDE error certificate.

Local reconstructed donor executed with NUMBA_NUM_THREADS=2 and 90-second per-run process guard. Three confirmed exit=0 PASS checkpoints: panels 256 / 1024 / 4096. Fourth (16384) produced complete JSON/log giving 3.4139710372638343e-15 / 3.402994522927166e-15, but outer tool timed out before exit was observed; no PASS checkpoint, mark RECOVERED OUTPUT ONLY. Conditional frozen receiver absolute error maxima, normal orders 3/4:
256: 1.0869971480615892e-11 / 1.0835139289592307e-11;
1024: 7.617659723619397e-13 / 7.593209605628497e-13;
4096: 5.14675674520501e-14 / 5.130220856167713e-14.
Improved over first-order monotone only 4096: 6.6213e-12 / 6.60075e-12. Same 12 original binary64 source masses remain outside uninflated real mathematical intervals; maximum required mass inflation 1.277414293298663e-12. Conservative a posteriori interval-to-observed-error includes them via max endpoint difference. Mathematical expneg validity inherited; native float arithmetic, actual production 96-coefficient receiver, arbitrary meshes, convergence, Agda/TOE/Clay promotion OPEN. Source-owner PR #1527 carries the test; native K remains PR #1530.

Next P0: literal committed script replay on original source modules with pinned K NPZ, exact source-array equality, then emitter rounding, native adjoint rounding, guarded 96-output receiver and trace/spatial convergence. Numerical gains are conditional source uncertainty bounds, not physical accuracy.


## Maximum-cut LXXXI — 23 Nov 2026: 48-channel rational source-to-Weyl fixture dual and import gate

Local-only Python acceptance, NO GitHub CI. Repaired an authentic committed import incompatibility in `scripts/check_f8_lxxix_native_source_vjp.py`: LXXIX mistakenly requested `bounds_from_loads,dual_bound,rational_witness`, whereas the committed LXXVIII module exports `box_error,dual_upper,exact_witness` and returns four values. Fixed in commit `36f9072ba4831689b1b6bdd911ac85d040e93c85`; readback blob `c6f88a73bc0b0242c200a945a46b26eed816c13e`. Previous LXXIX literal exact-head runtime remained blocked before this fix. This is an actual API mismatch and correction, not an analytic physics obstruction.

New source-to-dual integration `scripts/check_f8_lxxxi_weyl_joint_dual.py` first created at `9111eb94da057edc50713afa9525753d01350f8a`, corrected repo LXXVIII/LXXX API bindings at `a7a4d24c2da58f9fe67b347adcc8800220ab3e6e`; final blob `318e6b99a1c60b13d667407b5d424ef2c91fd21f` equals locally executed `git hash-object` exactly. Imports the original-branch `check_f8_lxxx_four_weyl_source_vjp.observer/clock/source_vjp`, `check_f8_lxxviii_joint_moments.box_error/exact_witness/dual_upper`, `check_f8_lxxv_taylor.enclose`, and `ksw668_f8_weak_source.weak_source`. Local execution used thin import-API compatibility shims binding these names to the separately tested local transcription, not the original complete production module; the exact committed LXXXI file was executed locally with these shims.

For h=1/5 and 3/20, source-error coefficients have exact rational boxes, four homogeneous joint moments and exact rational moment defects from the floating source. The 5-step original-stage-transcription VJP provides every 4-channel x 3-mode x 2-fixture-place x 2-mesh coefficient. Choose a rational lambda from least-squares followed by rationalization, then evaluate the dual exactly as Fractions. Both the independent box and projected intervals enclose an exact rational feasible source-error witness; the intersection is never wider than the box. Executed 48/48 exact signed witness containments and 48/48 nonwidening checks under 90s local timeout. Moment projection tightens 16/24 A and 4/24 C fixture intervals, total 20/48; others are explicitly not assumed to improve. A largest selected width `5.0345760714305114e-06`, C `1.1887218785767855e-06`. Largest exact floating reference moment defect (locally reconstructed values) A `5.7820714093902305e-12`, C `5.995708842995583e-11`. Independent local LXXVIII moment fixture, LXXIX source VJP, LXXIX spatial-dual and LXXX four-channel test suites all rerun PASS. New LXXXI local script and committed blob hash match. These are rational enclosures conditioned on treating the computed float adjoint as an exact input; they do not certify its floating rounding or the original binary64 grid.

The A/C "near/far" in this five-step test are r=4.35 dr and 5.25 dr, NOT the physical t=12 receiver radii; outputs are not the 96 genuine LXIX signed coefficients. The complete production `scripts/ksw668_f8_tt_multipole.py` and native checkpoint dependencies are NOT mounted locally, and git/raw GitHub DNS resolution failed; full original A0/A1/C0/C1 2259-step runs and native checkpoint identity/restart therefore remain OPEN. Do not claim complete physical source-to-receiver certification, original time-ledger parity, Agda kernel or convergence. Prioritize acquiring an exact local checkout/pack of original production and execute original four-way driver in 90s checkpoint slices before further generic theorem construction.


## LXXXVII — original 96-output LXIX reference and fail-closed production replay gate (23 November 2026)

Live parent verified default master and original F8 #1527 branch, not closed #1530/Diamond MCG. The original historical receipt Artifacts/ksw668/ads5_f8_LXIX_source_intervention_20261120.json is byte-identical on master and this PR (Git blob b3dabf87ad70cc15db0cddf5b82ba461ea677d76). It is a 4 x 2 x 3 x 4 = 96 signed coefficient historical DIAGNOSTIC reference, explicitly self-labelled "extracted native stage, transcribed original clock and corrected receiver; not end-to-end native propagate; local diagnostic checkpoints." Parsing the literal file through the connected GitHub source gives 96/96 finite values, preserved signed mode labels and all four physical channel names E4/E5/E4_tangent/E5_tangent. 4 runs x 2259 recorded steps. Recomputed near E4/E5 aggregates A0 -2.796398969929727e-5 / -2.2844428402124863e-6, A1 -2.732521054169797e-5 / -2.0097388182038325e-6, C0 -6.197097936602454e-4 / -1.8439474155536148e-5, C1 -1.4560215778289454e-4 / -1.3241669129310839e-5. Source intervention C0->C1 near E4 +4.741076358773508e-4; radial original FV C0 vs A0 near E4 -5.917458039609481e-4. These are historic comparisons, NOT new native production PDE runs or convergence.

New scripts/check_f8_lxxxvii_native_96_receipt.py is a strict production JSON consumer. Requires all 4 original native outputs, explicitly matches normal_order, dr/dy/dt, source-representation flag, n=2258 physical steps + one receiver lookahead, original near/far receiver positions, original full spatial Laplacian readout, 3 ell modes x 4 signed readouts each receiver; rejects absent/NaN, sign/mode/channel mismatch rather than using historical receipt as self-sufficient PASS. The existing original native entrypoint scripts/run_f8_lxix_native_source_matrix.py still owns all actual physics and NativeCheckpoint identity. New scripts/run_f8_lxxxvii_native_96_local.sh calls it in 90s-guarded cooperative 12-second budget slices with restart on status 75, fail-closed on other errors, and performs full 96 compare only after all four original production JSONs exist.

Local fixture-only checks DONE: independent analytic F clock/rx/light-cone eligibility for A0/A1/C0/C1 (4/4), dr=.008/.006, dy=.012, t=12, actual dt=0.0011998047821762945, nt=2258 plus lookahead cursor2259, near receiver rx=2.5373657609619378, far=2.649365760961938; original source gap rx-eps-log(12)=0.012459111173937387, margin beyond dr/2 +0.008459111173937387 / +0.009459111173937388. Original r_outer=3.01, y_outer=2.01, spatial (nr,ny)=378x169 for A / 503x169 for C; all cubic stencils valid. Local schema test 4x24 synthetic mapped channels PASS, eight deliberately corrupted signed/NaN outputs REJECTED, wrong source labels rejected; this is NOT actual source propagation. Neither new committed script is claimed literal-byte locally replayed. Source code and historical receipt are readable in connected GitHub but container has no DNS access to raw GitHub and exact production original solver/checkpoint code is not locally mounted. Therefore original four-way end-to-end propagate, checkpoint restart parity, and 96/96 native-versus-diagnostic comparison are still OPEN. Do not relabel existing extracted-stage receipt as production or infer numerical curvature convergence. No CI, Agda, physical graviton, Clay or terminal TOE acceptance.

Next P0: obtain literal clean checkout of #1527 (including production dependencies) in a local execution host, run the already committed four-way cooperative native launcher, validate checkpoint identities and every signed result with this fail-closed consumer, then perform original FV/weak-source and A/C separated field/jet/strong-wall convergence at matched physical receiver and clock. Existing master has original full Delta3 intrinsic electric Weyl formula; conserve it, keep physical t and 369 chart k distinct. Record all actual runtime/environment hashes. Avoid another round of isolated coefficient precision optimizations before this complete physical gate.


### LXXXVII reproducibility addendum — original producer hash pin

Live file readback directly compared master and #1527 original production blobs: identical exact Git blob hashes for original solver 28f114fa2fd364a8569f04a7e2ace15e45ffe980, FV emitter dec4e79e3a4899952a5deceb786324bc0745982c, weak source 69f35c6569667034214035d810dee06251a6d2ad, original checkpoint 2ef1bfbd4df98c29168a8f626efbecb71cdf99, and original LXIX production runner 94e6303eab04823ab7f39244d21a32c98a300a07. Original 96 reference artifact blob b3dabf87ad70cc15db0cddf5b82ba461ea677d76 also identical on master/#1527. New local launcher script scripts/run_f8_lxxxvii_native_96_local.sh pins all five original producer blobs with git hash-object before starting; fail-closed on any mismatch. This means a clean local checkout of either exact source blob collection can be used; its original production code MUST NOT be silently reconstructed from snippets or substituted. Existing NativeCheckpoint identity includes producer hashes, arrays and runtime versions in addition to these preflight checks. The gate remains NOT EXECUTED on production until original modules are physically available in local host; neither branch identity equality nor historical diagnostic receipt is a literal source replay.


## LXXXVIII — P0 original source-support / causal-margin audit and native replay blocker (23 Nov 2026)

The originally requested LXXXVII production replay has NOT been promoted. The original GitHub producer remains available via connected GitHub content API, but raw GitHub cannot resolve in the numerical container and the original 22-kB production solver/checkpoint files are not mounted. Do not silently replace it with the transcribed stage. The LXXXVII fail-closed native driver/96-consumer is ready, source SHA-pinned and awaiting a literal original checkout on an execution host. Independent local reconstructed-source checks (NumPy/SciPy/SymPy/Numba, separate 90s guard and PASS checkpoint) tested all four actual source/mesh geometries A0/A1/C0/C1, eps=.04, r_outer=3.01, final t=12 and original near rx≈2.537365760962. A0/C0 original FV normalized mass moments (l0,l2,l4): (1.6941e-15, 1.0097e-14, 2.5761698809461437) and (6.7763e-14,1.0097e-13,2.576169880946142); A1/C1 separate weak source moments (1.6568e-12,1.0299e-12,2.576169880946075) and (-7.7792e-12,-1.0198e-11,2.576169880945724). All four satisfy original 1e-7 global source-moment preflight. Same mesh original FV vs weak coefficient arrays still differ strongly: max absolute 838.2672809129574 (A) and 858.4626385111335 (C); L2 norms 966.5563771017955 / 1312.4590790265179. Global moment equality does NOT imply local source-array or receiver equality.

Original compact-source support last centre indices 5 for A, 7 for C; original weak-source photon half-cell support at r_last+dr=0.048 on both grids. Actual near receiver clearance beyond light-cone logarithm and weak-hat support is rx-log(12)-(r_last+dr)=0.004459111173937422, i.e. above the required dr/2 only by +0.000459111173937422 (A1, dr=.008) and +0.001459111173937422 (C1, dr=.006). Both weak guards PASS but are close to their thresholds. This is a physically meaningful SUPPORT/receiver-gating sensitivity, not evidence of a changed bulk metric or proven explanation of the FV radial curvature nonconvergence; note that source distributions differ while total moments remain stable. Compare near/far readout under controlled receiver perturbations WITH the source support/guard fixed and track original radial field/first/second jets before attributing the large E4 discrepancy to true propagation. Do not infer continuum convergence from mesh moments or receiver guard positivity. New source-owner script scripts/check_f8_lxxxviii_source_causal_margin.py imports original source, original clock and source moments for literal checkout replay; locally exercised equivalent was reconstructed, not a byte-identical execution of the committed code.

The P0 acceptance is unchanged: original four completed production JSON files plus authenticated NativeCheckpoint restarts and all 96 original signed receiver output comparisons; original complete-clock adjoint, 3-level source/field/jet/trace convergence, numerical bound, Agda/TOE same-object and physical signal remain OPEN. Canonical roadmap remains this PR, not a local shadow copy.


### LXXXVIII near-receiver inward-shift guard negative control

Using the same original recovered source-support endpoints (not evolving new fields), inward receiver displacement of 0.0005 lowers the A1 weak-hat guard margin from +0.000459111173937422 to -0.000040888826062578, so A1 FAILS the guard; C1 retains +0.000959111173937422 and PASSES. An inward shift of 0.0015 causes both A1 and C1 to FAIL (C1 residual -0.000040888826062578). These are exact-geometry-algebra sign comparisons evaluated with binary64 coordinates, not new native readouts or rigorously enclosed physical clock. This motivates an independent near/far receiver-position and source-support robustness sweep, *before* attributing mesh differences to continuum gravitational curvature.


## LXXXIX P0 — original physical clock / near-cone geometric reverse solve (23 November 2026)

User priority: GitHub connector as original source owner, use local SymPy rather than CI, large geometry-forward bidirectional/reverse solve rather than more isolated precision tests. Exact original production owner script scripts/ksw668_f8_tt_multipole.py and historical diagnostic reference were inspected via connected GitHub, with original F(t)=asinh(t)-sqrt(1+t²)/t; near receiver r_near(t)=sqrt((F(t)-F(1))²-(1-1/t)²)-.012. Original weak-source support outer discrete edge is r_last+dr=.048 at BOTH A1 and C1. Exact SymPy differentiation of original F gives F'=sqrt(1+t²)/t²>0; for radial spacing dr=.008 or .006 the physical weak-hat margin g(t)=r_near(t)-log(t)-.048-dr/2. SymPy independently proved original Q(t) differential identity for Q=(F-F1)²-(1-1/t)². Numerical Brent reverse roots against this exact symbolic geometry (not validated intervals) give threshold t_A1=11.849758477173872 and t_C1=11.530087215431166; at t=12 original margins +0.0004591111739372285 / +0.0014591111739369704, common positive derivative 0.0030332732720420633. Exact symbolic margin difference g_C1-g_A1=1/1000 for ALL admissible t, because both weak source supports share the same .048 outer edge and radial half-cell differs by .001. Local SymPy script executes exit0; explicit sign-change controls around each root and prior inward receiver-shift negative controls. New source-owned committed executable scripts/check_f8_lxxxix_physical_guard_reverse_sympy.py at 6b3b6c59de966576a671bd55db32e6f4a340b586; the first commit used SymPy Float in NumPy ufunc root-bracket controls and was corrected before counting regression, no false pass. Local mathematically equivalent SymPy original clock execution PASS under 90s; the exact committed script itself was not byte-for-byte replayed in numerical container.

P0 source/physics boundary: guard reverse roots prove numerical eligibility thresholds for the original ORIGINAL physical geometry, not a signal arrival, source-impulse trajectory, strong trace, Weyl field solution or continuum limit. The large original FV near E4 radial-grid discrepancy -5.91745804e-4 remains unexplained. Source moment equality cannot imply source array identity, and original #1527 full time native 96-output+authenticated checkpoint replay remains OPEN because GitHub connector can FETCH source but the exact original multi-file checkout is not present on the local runtime; no CI, no substitute solver promotion. Next same-output receiver-position robustness across actual native checkpointed production (near and far) and 3-level original FV field/jet/source trace decomposition, after the literal production runner. Keep 369 chart index k different from physical t and preserve all signed/residual source labels, original E4/E5 full Delta3 geometry, and strict physical/Agda/TOE non-promotion.


## XC — original production receiver interpolation phase; exact quartic control (23 November 2026)

Connected GitHub audit: master at 00c158ad0563e302a47c984a44b66f41161415e7, active #1527 branch open and diverged. Original production solver, original FV/weak emitters, NativeCheckpoint, and LXIX driver Git blobs match master/#1527. The LXXXVII replay checker/launcher are only on #1527, not master. Numerical container has NumPy/SymPy/SciPy/Numba but no exact production checkout; independent guarded git ls-remote failed DNS. The GitHub connector allows inspection but not local binary installation. Hence complete original A0/A1/C0/C1 propagate, authenticated checkpoint restart parity, and native 96/96 receipt comparison remain OPEN.

Committed new source-owner SymPy executable scripts/check_f8_xc_receiver_phase_sympy.py. Original cubic stencil is nodes [-1,0,1,2] at fractional q=(r/dr)-floor(r/dr). Exact quartic test identity: q^4 - I3(q^4)=(q+1)*q*(q-1)*(q-2); exact SECOND radial derivative quartic interpolation residual is dr² * (q²/2-q/2-1/12) * f'''' for constant f''''. Evaluated at original physical t=12 and original receiver radii near 2.5373657609619378 and far 2.649365760961938. Near A spacing .008: j317,q .1707201202422, residual coefficient -9.86372567851e-6; near C spacing .006: j422,q .8942934936563, coefficient -4.70158753549e-6, ≈2.098× phase/mesh-factor ratio. Far A j331,q .1707201202422, coefficient -9.86372567851e-6; far C j441,q .5609601603230, coefficient -7.43310945936e-6. Local exact SymPy polynomial identity and four source-geometry cases PASS.

Original reconstructed spatial Laplacian on each ell is (r/eps)^ell [v''+(2ell+2)v'/r], so both first- and second-derivative receiver phase error matter. This fixture is a pure quartic TEST function, not actual original evolving field v or its fourth derivative. The phase difference does NOT establish the reason for original FV near E4 mesh discrepancy. Need physical full native states/jets and original temporal derivatives, plus independent spatial/strong-trace convergence. Keep source physical/TOE/Agda proof and end-to-end rounding OPEN; no model substitution or CI.

Next maximal original acceptance: literal production checkout with same original Git source hashes; run cooperative checkpointed four-way driver and compare 96 physical outputs; checkpoint original wall fields, radial first/second jets, physical/tangent derivatives at same near/far receiver; then mesh/receiver phase-controlled convergence.


## Maximum-cut XCI — reconcile full original LV/LVI production with XC phase (23 November 2026)

P0 correction to LXXXVII-XC language: the existing **master** roadmap already documents original literal full `propagate()` production acceptance on 2026-11-20: LV coarse native+affine source with in-process checkpoint resume (identical complete receiver JSON and nine checkpoint entries) and LVI eight DISTINCT full original-FV runs (nine labels with factorial-D=fine alias), seven new production meshes with separate-process cooperative restart, plus an independently replayed medium temporal pair. Do not say *no original production runs exist*. Instead the OPEN LXXXVII-specific gate is the *later four-way FV-versus-weak A0/A1/C0/C1 native run at matching dr/dy/dt with full 96 signed channel values and true replay against the LXIX historical extracted-stage fixture*. The historical LXIX 96-value reference alone is not production. LVI source was original FV only, not this weak-source intervention. No GitHub CI.

GitHub live master checked at d045efbdc66cac684e4a2091a53d91d4f4f6a6a7; #1527 open. Master and #1527 share exactly original LVI compact artifact Git blob 07c0950b5f9d7e8bfa25ad934ac228a5522c0ccf. Artifact provenance is explicitly a *compact transcribed selection from previously locally executed complete native JSON*, NOT the full source/NPZ bytes. Source and solver now differ in Git identity from their LVI versions: original LVI solver blob 26f089b2aea202a82f19db7faa6c0e3eaa4554c5 versus current master/#1527 original solver 28f114fa2fd364a8569f04a7e2ace15e45ffe980 (weak source mode introduced); original checkpoint blob 4e319596d9064e7c9238b4a6570401e94df8a521 versus current 2ef1bfbd4df98c29168a8f8b626efbecb71cdf99 (weak-source fingerprint). Source FV blob dec4e79e3a4899952a5deceb786324bc0745982c remains same. Do not claim an LVI historical checkpoint byte-identically replays under current source fingerprints; checksum mismatch is expected by design. This also explains why literal fresh current production comparison is still required for A1/C1.

New scripts/check_f8_xci_existing_production_attribution_sympy.py committed on #1527 consumes the ORIGINAL compact LVI receipt without source substitution, parses decimal lexemes as *exact SymPy rationals*, checks signed per-ell identities E4=-(H_etaeta+Delta3H)/(4t²), E5=-(H_etaeta+2H_eta-Delta3H)/(2t²) by algebraically reconstructing H_etaeta and H_eta from the recorded E4/E5/Laplacian, and checks the 2x2 factorial decomposition for the complete eight-row original FV campaign. This is an exact inversion of recorded algebra, NOT an independent trace/temporal derivative measurement, and it cannot certify accuracy or convergence.

Reused fixed-dt/dy A=dr.008 dy.012 and C=dr.006 dy.012 at t=12, both original FV. Local independent SymPy exact rational test of A/C three per-ell identity pairs PASS (6/6). Aggregated signed differences: Delta E4=-0.0005917458039609338, Delta E5=-1.6155031315295247e-5; Delta Lap=0.1708545735887322, inferred Delta H_etaeta=0.16999100949276563, inferred Delta H_eta=0.0027581065573858035. Spatial Delta E4=-0.000296622523591549 and temporal acceleration Delta E4=-0.0002951232803693848, signed shares 50.1267% / 49.8733%. Per ell0: Delta E4 -0.0006758512728380026 (spatial -0.00033612321855720393, acceleration -0.0003397280542807987). ell2: +0.000085937086937549 (spatial +0.00004034138821052278, acceleration +0.00004559569872702621). ell4: -0.0000018316180604801862 (spatial -0.0000008406932448678541, acceleration -0.0000009909248156123322). Thus radial discrepancy is not solely the XC cubic spatial reconstruction: equally large acceleration difference exists in SAME compact production data. It may arise from evolved field, source, wall time history, numerical radial phase or other production operations; attribution among these still OPEN.

Recorded controls: at fixed requested dt=.0012 and dr=.008, changing dy .012->.009 changes aggregate E4 by +1.0009154905408842e-6; at fixed fine dr=.006 dy=.009, requested time halving .0012->.0006 changes E4 by -6.760796018379436e-7 (recorded temporal refinement is not a certified order). The FV radial E4 effect is two/three orders larger than these controls; sources are same original FV across these comparisons. The old XC quartic polynomial interpolation coefficient ratio about 2.10 is exact on a TEST polynomial only, not a diagnosis of evolved fields or a bound on spatial Laplacian error.

P0 next: recover per-multipole *independent* actual production wall histories and H, H_r, H_rr, H_eta, H_etaeta at the same near/far physical receiver from source-hash-authenticated checkpoints; then controlled geometric phase shifting and three or more matched meshes on fixed source representation; and separately run new four-way A0/A1/C0/C1 weak intervention 96-signed readouts with current native fingerprints. Reuse LV/LVI finite-propagation evidence instead of rerunning coarse; G1-G6 strong Israel trace, stability/CFL, continuum, Agda/TOE and physics remain OPEN.


## XCII — original moving AdS5 to intrinsic 3+1 Lorentz cone (23 November 2026)

User explicitly recalled the pre-existing 3,1 signature derivation and causal cone. This cut searches and CONSUMES original owners: DASHI/Physics/Foundations/Lorentz31DirectionalProbeExact.agda, DASHI/Physics/Foundations/TSFVKKSameMetricTransportExact.agda, DASHI/Geometry/LargePosetContinuumLorentz31.agda, DASHI/Geometry/Signature31FromConeArrowIsotropy.agda, Docs/physics/TSFVConeArrowSUSYString369FibrationAudit20261118.md, and original KSW668BraneBulkLevinStringTSFVMaxCut20261115.md. Prior audit explicitly finds finite directional calibration and same-metric conditional but no fully realized observer-cone/continuum uniqueness witness. Do not promote conditional finite 3+1 sign counting to derivation of observed physical dimensionality; F8 independently SELECTS a 3+1 brane embedded in 4+1 bulk.

Exact original metric is g5=z^-2 diag(-1,1,1,1,1), with brane embedding (T,x,y,w,z)=(F(t),x,y,w,1/t), F(t)=asinh(t)-sqrt(1+t²)/t. Source-owned executable scripts/check_f8_xcii_induced_31_cones_sympy.py computes the Jacobian pullback J^T g5 J. SymPy exact matrix identity PASS: induced metric diag(-1,t²,t²,t²), because t²((dF/dt)²-(d(1/t)/dt)²)=1. The selected brane has exactly one timelike and three spacelike coordinate directions, with non-degenerate intrinsic Lorentzian quadratic form for every t>0. This is a concrete same-object induced metric, NOT proof that all possible admissible emergent spacetime candidates uniquely select 3+1.

Same-origin t0=1, t1=12 geometric causal comparisons, mpmath 70-digit: intrinsic brane-confined radial null reach integral dt/t=ln(12)=2.48490664978800031023. Ambient AdS5 is conformal to flat -++++ Minkowski in Poincare coordinates and has endpoint null-chord radial reach sqrt((F(12)-F(1))²-(1-1/12)²)=2.54936576096193804301. Difference 0.06445911117393773278. Original near receiver r=bulkReach-.012=2.53736576096193804301 therefore lies strictly OUTSIDE intrinsic brane J+ but INSIDE ambient bulk J+ (at equal selected endpoint t12); original far receiver r=bulkReach+.1=2.64936576096193804301 lies outside BOTH. Exact original near ambient interval margin squared +0.06104077826308651303; far -0.51987315219238760860. Causal endpoint inequalities and the positive-z Poincare chord make a kinematic bulk-causal bypass; no 5D superluminality, wave support, detector reception or AdS boundary conditions follow merely from cones.

The compact source occupies nonzero radial support, and the physical source-clearance guard includes epsilon=.04, radial half-cell and separate weak-hat placement. Therefore the point-origin cone comparison here is NOT a proof about all compact source support or that the near E4/E5 Weyl readouts are actual early signals. Retain existing finite original FV source, wall SAT, moving SSPRK3, 3 modes with distinct d=3/7/11; no new solver, no alternate physics and no CI. New 3+1 metric consumer does not equate spacelike-fibre KK reduced base with an arbitrarily curved embedded brane intrinsic metric, as explicitly warned by original KSW brane/bulk roadmap. The observed 3+1 signature is an INPUT embedding for F8, whereas TSFV observer-filtration realization, quadratic calibration, uniqueness, 5D metric matching and complete field dynamics are separate uninhabited obligations.

Next geometry-first P0: construct a native same-event map from physical original source support and the original trace/canonical U/P/M modes to near/far brane receiver with actual bulk Green support, preserve original metric and signed Lorentzian cones at each physical time, then prove original full field jets and Weyl from this same metric/state; independent strong trace, convergence and genuine source-to-observable propagation remain OPEN. Reuse F8 LV/LVI native production receipts and LXXXVII existing full 96 reference provenance; do not repeat earlier production nor confuse a compact extracted-stage 96 receipt with the current four-way full FV/weak execution.


## Maximum-cut XCIII — original compact-source spacetime causal reach and far-Weyl non-null obstruction (23 November 2026)

Reuses *existing* original 3+1 induced metric/cone and brane/bulk owner work (XCII, Lorentz31 directional probe, TSFV/KK same-metric conditional, KSW668 brane/bulk causal comparator); original production solver/source and original master LV/LVI full-FV receipt are source owners. This is NOT a new derivation of unique emergent 3+1. Same physical embedding z=b(T)=1/t, F(t)=asinh(t)-sqrt(1+t²)/t, induced metric -dt²+t² dx_i², ambient g5=z^-2(-dT²+dx_i²+dz²). Original compact TT/Israel drive is nonzero only during 0<T-T0<0.065, and source multipoles have radial support r<eps=0.04 (plus separately discretized FV cell support/hat). Original U/P/M data initially zero. Original far receiver r_far=Rbulk(1,12)+0.1 and near r_near=Rbulk(1,12)-0.012.

**Actual source-support causal bounds (not just a point source):** brane-confined null reach from ANY original source event <= ln 12 + 0.04 = 2.524906649788000310..., which is less than r_near=2.537365760961938043... by 0.0124591111739377328. Ambient bulk endpoint null reach from t_em=1,r_src=0 is Rbulk=2.549365760961938043... . The largest ambient bulk reach to any receiver from ANY original compact spatial source point at time T_em>=T0 is bounded by Rbulk+0.04=2.589365760961938043... . Original r_far=2.649365760961938043... is beyond that causal future by exactly **0.06** in the original coordinate construction. This is a strict continuum SOURCE-SUPPORT exclusion, independent of how the source samples radial angular modes. Pulse emissions at T>T0 only reduce available cone radius (d/dTem of squared ambient causal interval = -2(DeltaT+DeltaZ v_e)<0 since DeltaT>|DeltaZ| and |v_e|<1). Thus far receiver cannot be assigned an actual retarded wave from this source by t=12 in the continuum hyperbolic problem, provided the stated zero data and no independent external source. This is stronger than the historical descriptor "nonzero far control, not causal null."

**Physical-side bulk chord:** derivative of brane trajectory dz/dT=-1/sqrt(1+t²); d²z/dT²=t³/(1+t²)²>0 for t>0, exact SymPy. Moving brane is convex in (T,z). Straight ambient causal chord between same brane endpoints lies at or ABOVE z=b(T), hence in the ACTUAL production physical half-bulk z>=b(T), not in excluded z<b(T). This pays kinematic feasibility for the near event when pointwise ambient interval is timelike. It does not prove nonzero tensor Green kernel or correct Israel source coupling. The same-source near origin r_src=0 remains bulk-accessible only for first DeltaT<=0.01482322708158536 (~22.805% of original pulse); source-edge r_src→0.04 only for DeltaT<=0.06394294488951159 (~98.374% of pulse), but bump vanishes at the edge. Explicit strictly interior example r_src=.039, DeltaT=.06 has ambient squared causal interval margin +0.01111886364133352, demonstrating nonzero-support accessible interior. Numerically solved pulse thresholds are high precision, NOT certified interval roots.

**Independent production far-null *FAIL*:** master original source-owned compact LVI receipt Artifacts/ksw668/ads5_f8_LVI_corrected_refinement_compact_20261120.json, Git blob 07c0950b5f9d7e8bfa25ad934ac228a5522c0ccf (compact transcription from locally completed original FV production, not literal full native JSON) has nonzero far E4/E5 at all inspected grids. Coarse aggregate far E4 +3.91841903707828e-6 and E5 +1.19168365886760e-7; factorial-A(dr=.008,dy=.012) far E4 -1.1443228489860775e-6/E5 -3.939988906394528e-8; factorial-C(dr=.006,dy=.012) far E4 +6.707775439007797e-6/E5 +2.0911751026223317e-7; fine(dr=.006,dy=.009) far E4 +6.540873721793373e-6/E5 +1.9700976392194642e-7; fine-dt-half far E4 +6.541995270633349e-6/E5 +1.9464933269533302e-7. The historical finite-grid far-control readout is therefore NOT physically admissible as a nonzero early bulk signal from the compact source without a separately proved alternative physical source or support mechanism. It is an unresolved **discrete causality / reconstruction defect**. We have not isolated its cause (numerical propagation, SAT/outer boundary, readout jets, source support rounding, nonuniform grid or angular mode issues), nor demonstrated it vanishes under independent mesh/time refinement. The fine time-halving far E4 barely changes, so merely halving dt at fixed spatial discretization is not an answer. Do NOT interpret finite nonzero far curvature as gravity arriving beyond the bulk light cone.

Local separate stand-alone SymPy+mpmath script for the exact convexity and full spatial/time source support completed PASS; new source-owner script scripts/check_f8_xciii_same_source_cones_and_far_null.py on PR #1527 implements source support, endpoint and pulse guard and directly reads the existing master LVI receipt. The committed script includes an mpmath numerical tolerance instead of exact equality for a rounded numeric subtraction. It has NOT been literal-checkout replayed as committed against the local full repository; do not report committed exact-head execution. No CI, no model replacement.

**Next geometry-forward P0:** treat far non-null as a *negative acceptance control* requiring independently measured causal-support decay, not a benign "far signal." Recover same-source original native U/P/M fields and wall jets before interpolation (at far and near) and check whether the causal defect is in the bulk evolution, SAT boundary source support, high-order radial reconstruction, the finite spherical-mode projection or artificial outer boundary. Run at least three radial/normal resolutions and an independently half-dt control, keeping the actual source geometry, pulse and physical event fixed; checkpoint original source/receiver U, U_T, U_TT, U_r, U_rr, same-event Israel trace, E4 and E5, plus original coordinate-cone margin. Qualify continuum finite-speed/strong-trace only after a genuine *uniform* bound on forbidden support. Original A0/A1/C0/C1 current weak-vs-FV full native four-way 96-output equality, kernel, Agda/TOE and empirical gravity remain OPEN; preserve earlier LV/LVI finite original-FV production PASS under their own old blob identities.


## Maximum-cut XCIV — original full far-wall producer evidence and discrete causal graph (23 November 2026)

**Original ownership and previous art.** Reuse F8 XI Docs/physics/KSW668F8FullC3ThreeGridRadialMaxCut20261116.md, which already noted a nonzero far field and warned that the numerical discrete domain of dependence exceeds the continuum null cone. Do not represent this as a newly discovered physical phenomenon. Reuse current XCIII full compact-source exclusion: at t=12 the far receiver is 0.06 beyond the earliest bulk null reach even from all r<0.04 original source support. The far continuum retarded response from this source must be zero for the chosen zero-initial-data local hyperbolic problem unless an independently demonstrated other source exists.

**Actual original FULL production JSON available on master, not only a compact transcription.** Source-owned artifacts Artifacts/ksw668/ads5_f8_LVI_independent_medium_full.json (Git blob fcc651c5daeb00b906bcf291f544b4acbadc08a9) and Artifacts/ksw668/ads5_f8_LVI_independent_medium-dt-half_full.json (blob 17f39b9e7563c31cf76718e06220abe0ce61ef49) are separate completed original full propagate() receipts on original historical LVI solver blob 26f089b2aea202a82f19db7faa6c0e3eaa4554c5, not today's modified master solver blob. Both use original FV conservative source, normal_order 3, dr=.008,dy=.012; nt 1506/3011, dt=.0017989104901421466/.0008997539681680747. Their producer far_mode_values are ORIGINAL physical wall U after cubic interpolation and BEFORE curvature or any radial/time differentiation:
- Medium ell0/2/4: [1.8236485711217823e-8, 1.1314870648378137e-7, 4.34442550041895e-9].
- Temporal half ell0/2/4: [1.825798907556173e-8, 1.1306364450332146e-7, 4.3402089084162185e-9].
All six far wall fields nonzero. Relative half-dt changes per ell [0.0011791397029243123,0.0007517715677297572,0.0009705752814325279] (0.118%,0.075%,0.097%). Original far signed E4 and E5 also nonzero at both dt. The original source read_all forms each far_mode_values as (r/eps)^ell times a LINEAR cubic interpolation of four values of now_wall at the far receiver stencil, with no additive forcing. Hence any nonzero far mode proves AT LEAST ONE of the four underlying wall grid values nonzero: the far defect precedes the Weyl derivative stage. The actual original four raw wall entries are NOT in this JSON, only their interpolated result. Source's existing LVI fine grid far H had been reported previously; XCIV tightens independent two-timestep input provenance and pre-Weyl origin. Do not claim postreadout differentiation uniquely causes the defect, but also do not infer its unique numerical origin.

**Exact SymPy and conservative native stage dependency graph.** Reused original native stage equations: dU depends only on P/M at same r; dP,dM depend on local P/M and nearest-neighbour radial U, plus compact original P/M SAT source. Original 3-stage Shu-Osher SSPRK3 has frozen affine polynomial R(z)=1+z+z²/2+z³/6 and B(z)=1+z/2+z²/6=(R-1)/z. In the radial 2-block structural simplification, U must encounter 2D+1 first-order operator factors for radial hop distance D from P-source. Local exact SymPy confirms n=1..5 maximum nominal U radial hops [0,2,3,5,6]. Separate Boolean-semiring structural support simulation of original three stages is an OVERAPPROX (normal direction collapsed, couplings considered nonzero, no cancellation): medium source last FV centre index 5, original far cubic stencil [330,331,332,333], 325 radial links. Earliest allowed structural U step 218 (velocity 217), at deltaT=.392162486850988 for medium; time half earliest allowed 218 at deltaT=.1961463650606403. Fine dr=.006, dt=.0011998047821762945, source last j7, far stencil [440,441,442,443], 433 links, U first allowed step 290 at deltaT=.3479433868311254. All are long BEFORE physical terminal 1506/3011/2258 steps. Source amplitude at the exact initial clock is zero, and assuming it present in the Boolean first stage broadens this structural envelope; these are NOT actual measured first-nonzero times. The discrete graph is not confined to the continuum cone, and provides a feasible numerical path. It does NOT estimate amplitudes, prove the actual leakage mechanism, or show convergence.

Two new source-owned scripts on #1527:
1. scripts/check_f8_xciv_full_native_far_wall_and_rk3_graph.py parses ORIGINAL full master producer JSONs, checks all three signed far H/E4/E5 channels, derives exact SymPy RK3 source polynomial, computes fail-closed Boolean-stage structural support; physical far-causal-null explicitly FAILS. Direct connector inspection and comparison of the ORIGINAL full JSON were executed, as were independent local SymPy and Boolean dependency checks. Committed script itself NOT executed byte-identically in full checkout because raw GitHub is not mounted in numerical container, despite GitHub connector source access.
2. scripts/check_f8_xciv_checkpoint_wall_stencil.py is a fail-closed consumer of original saved NativeCheckpoint NPZ plus matching full production JSON. It authenticates checkpoint identity/config/dimensions/cursor and reports raw original wall stencil [w0=prev, w1=now, w2/w3=wall tangents] near/far and reproduces original cubic H per mode. Python syntax/local compilation PASS only; no original NPZ is present in GitHub or this session's container, so NOT native NPZ executed or checkpoint PASS.

**Priority next:** recover original old-version terminal NPZ or run exact old source with authenticated checkpoint and original full data; identify which raw far wall nodes and y-normal layers carry nonzero U/P/M; compare source pulse and discrete graph on actual time-indexed state. Then derive an actual uniform out-of-bulk-cone physical zero-error estimate across 3+ spatial mesh grids and independent timestep halving; without it numerical far readout stays failed negative control. The same source fields must connect to Israel/TT, independent wall jets and E4/E5; G1-G6, kernel, TOE and physical detector claims remain OPEN. No CI, alternative wave model or duplicate roadmap.


## Maximum-cut XCV — original far wall raw-stencil lower bound without NPZ (2026-11-23)

**No duplicate XCIV:** existing source-owned scripts/check_f8_xciv_full_native_far_wall_and_rk3_graph.py and scripts/check_f8_xciv_checkpoint_wall_stencil.py already provide original full-producer provenance, exact SSPRK3 polynomial/Boolean structural reach and fail-closed original NPZ consumer. Rather than reimplement them, this new cut derives an a posteriori **nonzero raw wall stencil bound** from the ORIGINAL full producer H readout without the absent terminal NPZ.

GitHub current master exact blobs (checked through connector): Artifacts/ksw668/ads5_f8_LVI_independent_medium_full.json SHA fcc651c5daeb00b906bcf291f544b4acbadc08a9 and ...medium-dt-half_full.json SHA 17f39b9e7563c31cf76718e06220abe0ce61ef49. Both source_git_blobs pin original LVI solver 26f089b2aea202a82f19db7faa6c0e3eaa4554c5, checkpoint 4e319596d9064e7c9238b4a6570401e94df8a521 and FV producer dec4e79e3a4899952a5deceb786324bc0745982c. They record original spatial near/far, original full physical grid and signed far H modes; unlike the compact LVI digest these are entire saved original producer JSONs (not NPZ). Their near/far field readout uses original **now_wall** before any Weyl derivative.

For far r=2.649365760961938, dr=.008, original cubic stencil indices [330,331,332,333], fractional q=0.1707201202422084, exact cubic Lagrange weights approximately [-0.043163310231437046,0.8879824300587555,0.18280495033459154,-0.027624070161910107], sum absolute weights 1.1415747607866942. For ell in [0,2,4], original H_ell=(r/eps)^ell sum_i w_i U_ell(i), so exact triangle inequality proves **at least one of these four underlying U wall cells must have absolute magnitude >= |H_ell| / [(r/eps)^ell sum_i |w_i|]**. Using decimal lexemes as exact SymPy rationals conditional on the original JSON numbers gives:
- Medium dr=.008 dt=.0017989104901421466: far raw-U nonzero lower bounds ell0 1.5974850126022847e-8, ell2 2.2593388954562983e-11, ell4 1.9774261974822575e-16.
- Same dr/dy with dt=.0008997539681680747: ell0 1.5993686706054706e-8, ell2 2.2576403887128284e-11, ell4 1.975506956494124e-16.
- Both exact source-pinned JSONs have far H strictly nonzero in every ell. Their relative far H timestep-change maxima ~0.118%. Nonzero raw wall-field is a **necessary mathematical consequence of the source-owned four-point linear readout**, not mere derivative amplification; actual raw U/P/M arrays, exact active far-grid cell, y-normal profile and wall Israel residual remain UNOBSERVED absent original authenticated NPZ. A production JSON can never determine a unique four-cell state from one interpolation scalar.

New source-owned scripts/check_f8_xcv_far_wall_lower_bound_sympy.py fails closed on missing original full JSON or wrong original source SHA, uses SymPy exact rational coefficients and positive triangle lower bound. Local identical finite mathematical inequality run on individually transcribed original selected GitHub values PASS; committed script NOT independently replayed byte-identically in clean checkout. No CI. A numerical forbidden-field value at far is a lower bound on **pointwise field error** IF the original continuum retarded source problem satisfies uniqueness and compact-support finite speed on same geometry and no external forcing; does not itself prove a uniform error estimate, quantify why it leaked or establish convergence. Earlier exact XCIII source-support far-exclusion and XCIV source-pulse graph remain intact. Do not call this a propagated complete energy estimate, physically early wave, Agda 3+1 emergence or TOE result.

Next maximum cut XCV+ is gated by actual original native terminal NPZ (or exact-blob local production rerun) and independently measured near/far wall histories; reuse XCIV checkpoint reader rather than duplicate. Test with fail-closed identity and exact old solver hashes, raw U/P/M across 3+ radial and 2+ normal layers, normal wall residual, radial derivatives and physical-clock alignment, and independent 3-grid support error decay. Physical far causal null still FAIL, source-to-receiver Green/Israel, uniform bounded continuum convergence, Agda/TOE still OPEN.


## XCVI — geometry/construction-first correction: native weak-SAT kinematic constraint seam (23 Nov 2026)

User direction: errors more likely inadequate CONSTRUCTION/GEOMETRY than primarily floating/numerical leakage. Preserve this as prioritization and testable hypothesis, not attribution of a unique cause. Reuse original 3+1 embedding, 16-component background Israel and conserved compact TT source already owned by Docs/physics/KSW668BraneBulkLevinStringTSFVMaxCut20261115.md. That owner supplies explicit brane FRW matter rho=sqrt(1+t^-2)-1, p=-rho-rhodot/(3H), kappa5²=6, sigma=1, and tensor normal BC n·∂H=-6 piTT. Do NOT propose that the model lacks Israel background stress or a consistent prescribed TT source: they exist. Global coupled perturbation/action, all-mode stability, source-to-brane Green and strong trace remain distinct unpaid welds.

Original SOURCE code scripts/ksw668_f8_tt_multipole.py normal_order=3 evolves U/P/M INDEPENDENTLY, with y=z-b(T), v=b_T, a=1+v, c=1-v, U_T=(aP+cM)/2, P_T=a D_yP + R, M_T=-c D_yM + R plus SAT penalties. The exact continuum/kinematic geometry identity is Q=(P-M)/2-U_y=0. At same one-sided lower wall D_y=(f1-f0)/dy, original stage targets m_target=[2 A-a P0]/(v-1), G=[a P0+(v-1)M0]/2, lower SAT on M_T =2c(m_target-M0)/dy. Exact SymPy difference calculation, common radial/warp R cancels:
  Qdot_lower=2(A-G)/dy.
At upper y_N wall original -2a P_N/dy SAT on P_T yields:
  Qdot_upper=-a P_N/dy.
Interior identical central derivative applied to all characteristic fields yields exactly Qdot_interior=0 for frozen v at this semidiscrete principal level. Both boundary Q sources vanish only if the actual discrete characteristic wall residual vanishes, which is NOT enforced strongly by mode3 (weak SAT), and q=U_y is not separately constrained. As a rational negative control (v=-3/5,dy=1/10,A=1,P0=M0=0), Qdot_lower=20 EVEN IF Q originally 0. Thus source forcing can produce kinematic mismatch in the discrete boundary trace; the model's moving-geometry enforcement requires a full wall+bulk compatible evolution/energy argument, not merely a scalar SAT normalization. This is a STRUCTURAL CONSTRUCTION/TRACE DEFECT and a plausible contributor to the far causal-null failure, but not measured attribution of actual original terminal far amplitude (NPZ still absent), nor proof of a continuum pathology. Original fully discrete time-dependent v requires additionally checking Q acceleration and consistent temporal updates, not assuming frozen-v algebra is full SSPRK3.

Crucial negative control: source normalization is NOT the gap. The exact original amp=-6 sqrt(1-v²)/b * pulse with v=-1/sqrt(1+t²), b=1/t satisfies [sqrt(1+t²)/t²] amp=-6 pulse. Therefore original G=A on-shell is exactly the same physical tensor normal Israel source n·∂H=-6 piTT, with the adopted orientation and source angular profile. Background original Israel all 16 components and prescribed TT source are previously constructed; no new gravity claim or inconsistent pure-tension assumption. The mismatch arises between independently evolved P/M, their derivative link to U and *weak boundary trace*, not merely coordinate normalization.

New source-owned executable scripts/check_f8_xcvi_original_sat_constraint_geometry_sympy.py reads these original stage formulas into SymPy, 5 exact identity/control groups PASS locally including lower, upper, interior, nonzero forced negative control and physical Israel coefficient (no CI). Corrected an initially wrong interior characteristic difference sign in the committed diagnostic before PASS; final file must be treated as source from final branch head. The SymPy witness is exact algebra from source, not a literal native dynamic replay or a proof the independent action-Galerkin reference succeeds at the full 96-output physical task.

Relevant prior independent owner: Docs/physics/KSW668F8YMNSNonlinearCurvatureRoadmap20261120.md already diagnoses "characteristic P/M prior stage has boundary compatibility defect" and contains an action-derived canonical momenta m=M U_T-v C U, p=U_T-vU_y, q=U_y, conservative PDE (w p)_T=(w(q+v p))_y-w k²U, weighted P1 Galerkin constructor, manufactured consistency and geometry-first E/h improvement but no full physical convergence. Reuse, do NOT create competing geometry or assert mere 3+1 signature solves source-to-Weyl. Docs/physics/KSW668F8FullCoupledWeightedSBPEnergyMaxCut20261115.md provides separate normal_order4 weighted SBP full coupled homogeneous energy and points out forced boundary state-dependent work, not automatically a G1-G6 source-to-pointwise Weyl bound. Compare these geometry-consistent reference constructions with original mode3 under the SAME compact TT/Israel source, source support, physical clock and near/far receiver, and record Q, boundary G-A, high radial/normal jets, E4/E5 and causal-support norm at each stage. Prioritize this construction comparison *before* further roundoff-only/stencil support certificates, while retaining XCIII continuum far-causal exclusion and XCIV/XCV finite far nonzero evidence as negative controls. No original terminal authenticated NPZ or new full native production was executed in this cut. Provenance, same-object, strong trace, uniform curvature convergence, Agda/TOE and empirical physical acceptance remain OPEN.


## XCVII — constraint-compatible face closure, source equivalent normal-subsystem SSPRK3 control (2026-11-23)

Builds on original XCVI exact original weak-SAT kinematic boundary defect and REUSES master original moving AdS5 / 3+1 metric, established Israel background+conserved TT source, and master action-Galerkin/weighted SBP4 source owners. Does not change original scripts/ksw668_f8_tt_multipole.py or the physical model.

Original independent characteristics P/M, field U, frozen face velocity v<0, a=1+v,c=1-v, prescribed *correctly normalized* Israel flux A, discrete q=D_yU. Correct same-source face algebra imposes BOTH Q=(P-M)/2-q=0 and G=(aP-cM)/2=A; exact 2x2 determinant v/2, unique iff v!=0:
    P_lower=(A-c q_lower)/v; M_lower=(A-a q_lower)/v.
At upper, incoming P_upper=0 and Q_upper=0 imply M_upper=-2q_upper. This is a CANDIDATE **stage-wise constraint projection**, not automatically a stable boundary condition; the solution divides by v, which is the original physical v=-1/sqrt(1+t²) and has amplification 1/|v|=sqrt(1+t²), about sqrt(145)=12.0416 at t=12, divergent as t->infinity. At source turn-on A=1 and q=0, this introduces P=M=A/v, large instantaneous characteristic corrections; the physical source is smooth and has a zero endpoint, unlike this deliberate off-shell negative test. Must check consistency with moving geometry, energy flux, original SAT stability, outer boundary, physical stress and full source-to-Weyl before adoption.

New source-owned scripts/check_f8_xcvii_stagewise_constraint_projection_sympy.py (commit bb855d820079e92b5aa9f5dafc41b93769bfe3fd) checks exact SymPy determinant, dual face constraints and velocity-conditioning identity, then executes **exact rational four-node normal-only original normal_order=3 semidiscrete principal stage** (original one-sided D_y, original lower/upper SAT residuals, THREE Shu–Osher SSPRK3 stages) using v=-3/5, dy=1/10, dt=1/100, A=1, zero initial states; radial and warp forcing deliberately set zero and v fixed. Original weak SAT wall Q at (initial, first, second, final): [0, 1/5, 21/250, 1591/9375]. Candidate projection at every completed stage imposes Q==0 for all four nodes at all four saved states in this **one controlled subsystem**. The candidate is not the already existing geometry-first action-Galerkin solution and does not certify original full 3D radial+normal+moving geometry. Local separate exact Fraction+SymPy harness PASS; new committed source test itself not byte-identically replayed in full numerical repository checkout; no CI and no physical signal. No claim of repairing far causal-null, independent native U/P/M leakage, strong trace or G1–G6.

Next genuine construction maximum-cut: use existing source-owned action-derived conservative PDE (w p)_T=(w(q+v p))_y-w k²U and normal_order4 weighted SBP full energy, implement matched original pulse+compact TT source with original 3+1 proper-time and moving wall; compare SAME geometry with original normal_order3 on (1) residual Q throughout all SSPRK stages, (2) true Israel G-A and incoming P_N, (3) positivity/energy and source-work ledger, (4) original far compact-support causal null and near nonzero Green response, and (5) independent radial/normal/time refinement. A zero boundary Q imposed algebraically is not a full geometric construction unless the interior constraint and forced energy preserve it. Physical and TOE/Agda promotion remain OPEN.


## XCVIII — action-variable, moving-wall trace compatibility (2026-11-23)

**Construction-first refinement of XCVII, not another 1/v projection.** Original baseline source owner remains scripts/ksw668_f8_tt_multipole.py, with a=t, T=F(t), b=1/t, v=b_T=-1/sqrt(1+t²), normal_order=3 weak SAT and its historic original-FV production receipts retained intact. The other ORIGINAL owner Docs/physics/KSW668F8YMNSNonlinearCurvatureRoadmap20261120.md already constructs geometry-first action-Galerkin momentum and compatible p=U_T-vU_y, q=U_y. Weighted SBP4 original source and 16-component background Israel/conserved compact TT owners are preserved. No physical/PDE model or origin of 3+1 dimensions is invented here.

Set W=U_T, q=U_y and physical linearized Israel characteristic G=((1+v)P-(1-v)M)/2=A, U_T=((1+v)P+(1-v)M)/2=W, where a=1+v and c=1-v. EXACT invertible field/flux reconstruction:
    P=(W+A)/(1+v), M=(W-A)/(1-v), q=(A-vW)/(1-v²).
The (P,M)->(W,G) matrix determinant is -(1-v²)/2. In the ORIGINAL moving t>=1 domain 1-v²=t²/(1+t²)>=1/2, and 1/(1+v) is maximal at t=1, 2+sqrt(2) ~3.4142; 1/(1-v)<=1. This *variable map* is uniformly bounded as t grows and is a better-conditioned representation than the XCVII algebraic solve of W from fixed (A,q), which divides by v and is unbounded as t->infinity. Important qualification: changing variables does NOT make a nodal boundary U automatically satisfy the Israel wall derivative q=D_yU. If q is independently prescribed by both fixed W,A and the already-selected D_yU, then the compatibility condition remains, and fixing U first recovers the original 1/v difficulty. A physical repair must evolve constrained field and trace together from one action/stable discretization, NOT separately force two overdetermined traces by post-hoc projection.

**NEW moving geometry obligation**: for qstar=(A-vW)/(1-v²), exact derivative wrt physical bulk time T is
    qstar_T=(A_T-v_T W-v W_T)/(1-v²)+2v v_T (A-vW)/(1-v²)².
Therefore constrained wall kinematics requires
    qstar_T-D_y W = 0
with a compatible time-dependent boundary D_y and phase-time source (and, in a fully moving mesh, include the operator derivative D_y(T) U if the discrete trace operator moves). The original v_T=t³/(1+t²)² is positive; omitting it from stage-level constraints is a geometric error. Exact SymPy negative control v=-3/5,A=1,W=0,v_T=1/4,A_T=W_T=D_yW=0 gives qstar_T-D_yW=-375/512 !=0 despite the instantaneous qstar/Israel reconstruction being algebraically satisfied. This is NOT an observed physical far field, but falsifies "face projection alone propagates the moving trace." Upper P_N=0 becomes W_N=-(1-v)q_N and must also be checked as a dynamical boundary relation.

Original physical boundary energy identity: with p=U_T-vq, physical wave energy work (without transverse radial term) p*q+(v/2)(p²+q²) equals [2 A W - v(A²+W²)]/[2(1-v²)] under Israel G=A. The moving-boundary term cannot be discarded or automatically assumed sign-definite; the full original weighted action includes radial/warp flux, source work and outer boundary. Confirm this ledger and the full forced stability estimate before interpreting a face closure as correct. Earlier XCVII exact four-node rational SSPRK3 candidate is only a boundary algebraic demonstration; this moving-time trace requirement is *additional* and does not imply full SSPRK3 compatibility.

New source-owned scripts/check_f8_xcviii_action_boundary_dynamic_trace_sympy.py on active F8 #1527 (commit b317e9358ab238332efb6f7938904ed62ff8afec) checks 14+ original symbolic identities/controls including invertible field/flux map, normal derivative, original t-dependent v_T, exact time derivative of the trace, explicit negative control, signed physical wall energy work and bounded maps at t=1 and t=12/infinity. A mathematically equivalent standalone local SymPy script executed PASS in the numerical container; this committed script was NOT byte-identically replayed from exact Git checkout, no GitHub CI, Agda kernel or original full production run. It does not prove a stable new boundary algorithm or resolve original far causal-null.

Next ORIGINAL construction max-cut: extend the existing *action-Galerkin* same-brane discretization, include the prescribed original compact TT/Israel pulse, evaluate qstar and D_yU on the SAME moving stage with actual D_y(T), correct W/U temporal updates, compute the full forced energy/source-work ledger and source-cone far null. Compare against existing mode3 SAT and existing weighted SBP4 over independent dr,dy,dt and physical near/far receiver. Preserve source hashes, record every intermediate Q and G-A stage, use original LV/LVI source and original 3+1 Lorentz cone as negative controls. Full constrained Green, strong trace, curvature convergence, 96-output FV/weak production, Agda/TOE and physical signal acceptance OPEN.


## XCIX — existing AdS5 z^4 exact manufactured moving-trace geometry control (2026-11-23)

Retain the original source-owned AdS5 moving geometry, background Israel tensor and the prior repo's manufactured exact H=z^4 (NOT the physical compact TT pulse). This test is designed to separate (i) correct continuum geometry, (ii) finite first-order normal trace derivative truncation and (iii) inaccurate dynamic discrete constraint transport. It does not invent a new physical solution or replace current normal_order=3/weighted-SBP/action-Galerkin source operators.

H(z)=z^4 solves the original radial-free 5D TT scalar bulk equation H_zz-3 H_z/z=0 exactly. With original moving brane z=b(T)=1/t, y=z-b(T), v=b_T=-1/sqrt(1+t²), U(T,y)=(b+y)^4, q=U_y=4(b+y)^3, W=U_T=4v(b+y)^3, P=W+(1-v)q=4(b+y)^3, M=W-(1+v)q=-4(b+y)^3. Hence Q_CONTINUUM=(P-M)/2-U_y=0 and Israel flux G=[(1+v)P-(1-v)M]/2=4(b+y)^3, with original physical time derivative D_T=(d/dt)/F'(t), F'=sqrt(1+t²)/t². At wall G=A=4b³ is an EXACT prescribed nonhomogeneous manufactured boundary, distinct from real compact TT pulse.

The ACTUAL original normal_order=3 lower forward one-sided derivative D_y^+U=[U(h)-U(0)]/h gives
   Q_h=(P0-M0)/2-D_y^+U = -6 b² h-4 b h²-h³.
Its exact physical T derivative is
   d_T Q_h = -12 b v h -4v h²
but original normal_order3 SAT algebra yields Qdot_lower=2(A-G)/h=0 on the exact manufactured Israel trace G=A. The discrepancy is O(h) and not a floating-point error. This proves that the scheme's semidiscrete boundary kinematic identity is *not simply the exact time derivative of the sampled continuum field's one-sided discrete trace* at finite h; it is a **consistency/truncation requirement** that must be separated from any persistent nonvanishing off-cone physical source response. Nonzero discrete Q alone does not diagnose a wrong underlying continuum metric; nor does a zero stage Q from face projection alone certify a correct moving time trace.

Exact rational witness t=4/3, b=3/4, v=-3/5, A=27/16, W=-81/80: (h,Q_h,d_T Q_h) = (1/10,-737/2000,141/250), (1/20,-1411/8000,69/250), (1/40,-5521/64000,273/2000). Every expression verified exactly with local SymPy in the container, test PASSED. New original-owner code scripts/check_f8_xcix_manufactured_moving_wall_trace_sympy.py committed on #1527 at c6284eaa1e5cd078d37fefc1193a3d13d9235c40; mathematically equivalent local script actually executed; final committed-byte replay has not been established, GitHub CI not run.

This witnesses a critical next geometry CONSTRUCTION requirement: compare original characteristic SAT **truncation-corrected** Q_h and Qdot against independently assembled action-Galerkin canonical q_h and field history, preserving source work and time-dependent v_T. A robust compatible discrete trace does not mean enforcing zero Q_h for arbitrary sampled smooth field with one-sided derivative; instead require consistency order, stability, exact Israel residual budget and physical far-causal-null decay under independent mesh refinement. The action-Galerkin / weighted SBP4 source owner already contains manufactured bulk positive controls and needs stagewise SAME-GEOMETRY coupling; don't duplicate those owners or claim a full physical solution. Physical original-FV LV/LVI outputs remain valid finite numerical receipts, not continuum/Agda/TOE or detector acceptance. Next P0: coupled original source/action/energy near-far, independent dr,dy,dt and quantified source-to-Weyl output error; far continuum causal negative control still FAIL, exact-bulk compact-source receiver Green/Israel remains OPEN.


---

# F8 P0 INTEGRATED EXECUTION DECISION — supersedes rolling microcuts (2026-11-23)

**STOP SMALL BITES.** XCVI–XCIX and all earlier symbolic/truncation diagnostics are evidence and controls, NOT four more separate next steps. User directive is a construction/geometry-FIRST maximum cut, using the original AdS5 / induced 3+1 background, the already-existing matter and source, the ACTUAL original F8 production solver, and the repository's independently constructed action-Galerkin and weighted SBP comparators. No GitHub CI. Do not report finite results as continuum or detected gravitons. This is the CURRENT controlling roadmap for the next substantial packet; earlier sections' many individual NEXT lines are superseded.

## 1. Source owner reconciliation; don't redo solved geometry

At audit: default master c36aa4a423091063bb3741cc74044726279b47c4 and PR #1527 open/draft at d1c49e12fe5bf4dcbe2405f0428c155047f3f2c1 before new packet. Compared with master, PR #1527 had diverged: +55 / -~85,260 commits, 26 changed-file entries (mostly new source consumer scripts and canonical roadmap). The PR title/body still describe XL/YM S3 while branch contains later source P0. DO NOT force-update or blind merge a very old PR branch into master. Confirm exact source blob at actual final head; if later integrating to master, use a clean master-based transplant of only still-new accepted files.

PREVIOUSLY PAID in different original owners:
- Original 5D Einstein-AdS source, original moving a(t)=t induced 3+1 metric, all 16 background Israel components, conserved prescribed compact TT matter and source physical-clock pulse: Docs/physics/KSW668BraneBulkLevinStringTSFVMaxCut20261115.md and original scripts/ksw668_f8_tt_multipole.py / ks...fv_source_flux.py. 3+1 is a SELECTED brane embedding, not a unique emerging dimension from finite cones; distinguish KK projection and induced path cone.
- Original geometry-derived independent action momentum p=U_T-vU_y and q=U_y, finite-element variational and two-stage Gauss reference: Docs/physics/KSW668F8YMNSNonlinearCurvatureRoadmap20261120.md; scripts/check_f8_geometry_variational.py, check_f8_geometric_constraints.py, check_f8_gauss_action.py, check_f8_gauss_trace_diagnostic.py. This reference has physical constructor and finite test records but no same-source complete G1–G6 proof.
- Full original source-lifted weighted SBP and radial hierarchy: Docs/physics/KSW668F8FullCoupledWeightedSBPEnergyMaxCut20261115.md, scripts/ksw668_f8_full_coupled_weighted_sbp_energy.py, ks...characteristic_constraint_maxcut.py, ks...radial_sobolev_hierarchy.py. Homogeneous mode4 semidiscrete E'< =5E, sourced lift E'< =6E+0.5||F||² recorded under premises; fully discrete coupled SSPRK3, forced dynamic Q and pointwise second-derivative receiver H4+epsilon estimates OPEN.
- Historical original original-FV LV/LVI complete production, separate-process checkpoint runs and medium/time-halved full producer JSON exist on master at their OLD exact solver blobs. LXIX A0/A1/C0/C1 96 signature is an extracted-stage diagnostic, not a complete current weak-source native replay. LXXXVII native runner/checker and XCIV original terminal NPZ consumer exist on #1527. Far Weyl/field nonzero violates continuum compact-source null at far (by coordinate support bound) but its finite numerical mechanism is NOT proved.
- XCVI–XCIX already establish original weak SAT Q boundary residual, source flux normalization PASS, artificial 1/v projection risk, regular W/A characteristic variable map, unclosed moving v_T trace, and manufactured H=z4 one-sided O(dy) truncation. A nonzero discrete Q alone does NOT prove wrong continuum geometry. Do not re-derive these again.

## 2. One reproducible local ORIGINAL execution packet

Source-owned new script scripts/run_f8_p0_integrated_local.py consolidates existing owners, no surrogate solver, and writes separate atomic JSON ledgers and logs. Invocation from a literal checkout of this PR, with master source files present:

    python scripts/run_f8_p0_integrated_local.py --phase preflight --timeout 90
    python scripts/run_f8_p0_integrated_local.py --phase native --timeout 90 --max-rounds 64
    python scripts/run_f8_p0_integrated_local.py --phase compare --timeout 90

Preflight fails closed on five original producer Git blob identities and four historical source receipt files. It runs the **existing** original coupled characteristic constraint, full weighted SBP energy, same-action geometric constraints, local Gauss construction, radial Sobolev, XCVI–XCIX moving SAT/trace, XCII/XCIII cones, and XCI/XCV source-backed full producer readout decompositions. Each module exits 0 to PASS within a 90 second local budget; missing/timeout/unsupported imports remain BLOCKED/FAIL. This meta-runner has not been executed from an exact checkout in this container. GitHub commit/readback and independent local SymPy controls do not substitute for it.

Native phase delegates only to existing original run_f8_lxxxvii_native_96_local.sh and source-version-locked run_f8_lxix_native_source_matrix.py, cooperative 90s maximum slices, original NativeCheckpoint, A0/A1/C0/C1 two meshes, two source representations, near/far 3 physical ell modes x E4/E5 + tangent channels = 96 SIGNED original production outputs. Run may take many bounded slices; it is explicit opt-in on a machine with the actual checkout. Fail on changed source/checkpoint fingerprint, missing producer JSON, failed native exit, or full signed historical comparison. Historical parity is DIAGNOSTIC, not a physical certification.

Compare phase checks all 96 outputs and optionally authenticated old full-native NPZ against exactly corresponding historical original FV full producer JSON via XCIV. Do not pass new weak-source checkpoint into old FV NPZ consumer. Missing NPZ is NOT_RUN, not forged. No output from this entire runner can mark physical far null, fully discrete coupled energy, independent continuum convergence, source-to-physical detector or Agda kernel PASS. Source pins are identity checks, and genuine future source changes need a separately recorded source version migration.

## 3. Actual large research weld D1–D5: matched geometry and SAME physical state

Compare three ORIGINAL construction alternatives, NOT three different physics models:
A) native normal_order=3 independent characteristic SAT U/P/M;
B) native normal_order=4 AdS weighted source-lifted SBP;
C) existing action-derived U, canonical momentum, q Galerkin/Gauss, where q is constructed from field rather than free independent characteristic drift.

All three must use IDENTICAL moving AdS5 (T=F(t), z=1/t, v=b_T, physical brane induced -dt²+t² dx_i²), identical real TT compact prepotential and original radial effective d=3/7/11, identical pulse, physical Israel source, near/far event clock, radial/normal domain and outer boundary assumptions. Keep source FV and separate weak-source intervention as explicit contrasts with their own source distributions; matched global moments do not imply same source or same receiver.

At EVERY original substage and physical checkpoint, retain signed:
- U,P,M or U,W,q, including two normal wall layers and 4 radial interpolation nodes; same-object Q=(P-M)/2-DyU, Q_T and original v_T, boundary physical G-A, upper incoming P_N, source work and strong wall trace;
- full weighted z^-3 radial+normal moving energy, negative wall squares, source-lift work, constrained trace and original flux, including all sign and source/clock incidence;
- raw H, radial H_r/H_rr, temporal H_T/H_TT and normal jets BEFORE intrinsic 4D and projected 5D electric Weyl reconstruction, at physically fixed near/far receivers;
- true source cone support, forbidden far-field amplitudes and independent propagation/outer-boundary effects. Do not confuse a point cone with full compact spatial and temporal source.

Acceptance requires 3+ independent radial resolutions, 3+ normal resolutions and 2+ independent time step values, common physical event/source and negative source-off controls. Measure nonzero far H BEFORE Weyl and quantify decay/error as mesh changes, not only parity of 96 signed numbers. To promote physical both-Weyl pointwise trace require a FULL moving forced/constraint-compatible energy and H4+epsilon trace/control, with source-to-Weyl and forbidden exterior source support bound, not merely first-order E or polynomial manufactured identities. Reuse existing formal FIO/microlocal and radial Sobolev owners rather than invent a new signature/369 geometric equivalence.

## 4. One STOP/GO gate table

| Gate | Definition | True status |
|---|---|---|
| D0 already-owned source/geometry | 5D metric, induced 3+1, 16 Israel, TT prescribed source and clock | HISTORICALLY ESTABLISHED, do not reprove |
| D1 compatible full construction | same-source native SAT/SBP/action, including dynamic Q, flux, strong trace | OPEN |
| D2 full discrete control | forced coupled time-dependent energy, SSPRK3/Gauss stability and trace error | OPEN, partial semidiscrete source-lift PASS |
| D3 current 4-way native | A0/A1/C0/C1 original source code, authenticated checkpoints, complete signed 96 outputs | OPEN; old FV-only LV/LVI production separately completed |
| D4 actual same-field receiver | independent normal/radial/temporal original jets, near/far H/E4/E5 with provenance | OPEN |
| D5 causal + continuum | forbid far source signal, quantitative uniform exterior error, 3x spatial axes + independent time | FAIL/OPEN |
| D6 physical theorem/experiment | true tensor retarded Green, source-to-detector coupling, pinned Agda/TOE and empirical evidence | OPEN |

**STOP additional new numbered microcuts until a genuinely integrated source-local execution closes or materially falsifies a D1–D5 gate.** The next honest output should be a consolidated signed test ledger from actual local original runtime and a single geometry-compatible source-to-Weyl comparison, not another tiny exact identity. Original authors / attribution preserved (Caldwell–Langlois, Thorne, Israel and other cited physical/variational/SSPRK3/SBP prior work).
