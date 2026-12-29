# TG157 candidate — consumer-relative phase twist with explicit native transition leakage

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry PR #1589 f5c7f5c7876eefb5640ae8f3f0b795e90fede4cb. Reuse [TG156 PO1–PO9](YMClayP408RelativePhaseOccupation20261214.md), [P.96](YMClayTerminalReferenceCornerErasure20261208.md), actual C3 rotation, existing common conserved fibre, and Docs/SourceAttributionPolicy.md. User-supplied dashi_geometry_correspondence.html SHA256 99ca7615fab28638d08b8f62eaedfcc9e7102d5776fe1ae0090c67cf9e67b87a: correspondence explorer, stabilizer quotient, Sona ordered four-port word and lossy circuit closure, complementary projections and native clock. Original DASHI geometry owners are linked in that viewer, including DASHI/Foundations/Base369Ternary27HypervoxelFabricGeometryExact.agda, C3NineSiteAlternatingOrbitExact.agda and DASHI/Combinatorics/Sona369TransitionFibreExact.agda. Sona cultural credit remains Lunda-Cokwe and neighbouring practitioners; mathematical inspirations Paulus Gerdes, Chavey and Lorenzo Traldi (as attributed in supplied viewer). These motivate retaining transition identity, not physical identifications. Wilson DOI 10.1103/PhysRevD.10.2445; Luescher DOI 10.1007/BF01614090. Classical spectral character projections and Cauchy–Schwarz. New DASHI extension: compensated phase with exact native leakage budget; independent spectator obstruction for unconditioned character. Neither a new gap criterion nor physical producer closure.

## 1. Global-character obstruction

For K=K_A tensor K_S, H=H_A tensor I, U=U_A tensor U_S, uncut z_H/M_H=(z_A/M_A) Tr(U_S K_S^N)/Tr(K_S^N). This is a stronger diagnostic than TG156's trivial spectator action. Take a three-configuration spectator K_S proportional to I+t J, t>0, J all ones, U_S cyclic shift. K_S is strictly entrywise positive and positive definite. The trace ratio is r=((1+3t)^N-1)/((1+3t)^N+2), strictly between zero and one at fixed N. With m independent copies it becomes r^m. Active geometric marked weights are unchanged after summing identical spectator states. This refutes a volume-independent absolute character lower bound based solely on positivity, C3, a charged active mark and tensor independence; it does not refute a Wilson-specific estimate. For exact cancellation of the marked transition measure use uncut energies or active-relative cut; do not claim cancellation for a high cut on total energy.

## 2. Compensated twist and leakage

Use the actual TG156 spectral variables, original K,U,H, normal multiplication mark H of nonzero charge c, thermal weights omega_i=lambda_i^N/Z and joint cut Q. Let V be ANY unitary of order dividing three commuting with K and U, not necessarily with H. Work on complete joint eigenspaces of K,U,V, with phase labels q_i,v_i and V eigenvalue zeta^v_i. Modified phase p_i=q_i+v_i mod 3 corresponds to U'=UV. No altered transfer or denominator. The original H_ij vanishes unless q_i-q_j=c. Split native edges into good v_i=v_j and bad v_i != v_j. Good edges retain p_i-p_j=c; all nonzero bad edges violate that condition.

Write C=[V,H]. On each bad edge |C_ij|^2=3|H_ij|^2, zero on good edges. Set
    C_out=Tr(K^N Q C Q C* Q)/(3Z),
    C_in =Tr(K^N Q C* Q C Q)/(3Z).
Both are nonnegative actual cut marginal weights. By Cauchy–Schwarz, the total geometric bad-edge weight on QxQ satisfies
    L_Q=sum_bad sqrt(omega_i omega_j)|H_ij|^2
       <= sqrt(C_out C_in) <= (C_out+C_in)/2.
Use actual L_Q if available or its upper L. No commutation of H or C with Q is assumed. For uncut Q=I these are ordinary thermal commutator norms. All formulas are invariant under changes of basis inside complete joint eigenspaces.

## 3. Packet reopening and relative character

Let J be TG156 high-high near-static pairs with both endpoints in Q and |E_i-E_j|<=nu. Use common energy bins of width Delta>nu with uniform offset s. Allocate m_k,p=Tr(R_k,p K^N |h|^2)/Z, where R is the Q, energy-bin, UV-phase joint projector. Normality of H gives identical incoming and outgoing complete endpoint capacities. Good within-bin edges are bounded by F_V(s)=sum_k,p sqrt(m_k,p m_k,p-c), by TG156 block Cauchy; nonnegative offset averaging gives
    sum_J g_ij <= avg_s F_V(s)/(1-nu/Delta)+L.
Retain native leakage outside the packet quotient. In fact L can be restricted to J and never receives a packet-boundary penalty.

With M_k=sum_p m_k,p, z_k=sum_p zeta^p m_k,p, the actual TG156 deficit yields
    F_V(s)<=sum_k (M_k-|z_k|^2/(2M_k)).
Zero-mass terms are zero. Thus
    sum_J g_ij <= (M_Q-avg_s sum_k |z_k|^2/(2M_k))/(1-nu/Delta)+L
               <= (M_Q-|Tr(Q UV K^N |h|^2)/Z|^2/(2M_Q))/(1-nu/Delta)+L.
The last step uses weighted Cauchy and the complete packet partition. Take the minimum with TG156 V=I and other admitted bounds, including the unbinned phase-only variant with no reopening penalty. No positivity of a spectral cut kernel or compensated twist kernel is asserted.

For an exact spectator choose V=I_A tensor U_S*, which commutes with K,U,H. Then C=0 and U'=U_A tensor I; uncut z/M is exactly active-relative. Conversely V=U* makes U'=I and F_V=0 for c!=0, but every nonzero original marked edge is bad, so L pays all its geometric mass. This negative control rules out artificial improvement by deleting the original charge.

## 4. Backward receiver and precise physical payment

Set A_nu=4 sinh^2(ba nu/2) exp(a nu |u-v|). TG156 PO1 gives D_J<=A_nu [avg F_V/(1-nu/Delta)+L]. A slow witness E_BC5/D<=epsilon with high-high D share >=xi forces
    avg F_V/(1-nu/Delta)+L >= [xi-epsilon/(4 sinh^2(ba nu/2))]_+ D/A_nu.
This is a native marked-transition budget with tunable V, not an independent required lemma. To improve the unbinned unmodified mass cap M_Q, for example, it suffices that L < |z'_Q|^2/(2M_Q). With bins compare the same reopening factor on the two sides. A physical construction must supply V on the original carrier (or a controlled noncommuting approximation with additional errors), a nonvanishing relative character or packet imbalance, and sufficiently small leakage on the same calibrated original D. A local partial spatial rotation generally does NOT commute with K; cannot apply the exact theorem to it without proving a new guard. A scalar normalized marked seam likelihood relative to the twisted partition alone cannot recover absolute z/M unless the unmarked twist ratio is controlled. P.96 likewise distinguishes disappearance of reference-only response from actual retained interaction. Low-band signed margin remains separate. Common B2/L5, P.408 and both Clay flags remain open/false.

## 5. Verification scope

Local OPENBLAS_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_relative_twist_leakage.py: 25,464 exact rational assertions PASS; SHA256 9808e1c8551e1a3553a4efe87546face9d36a8a9ed6122e1f5e71783add7509b. Charged normal cyclic tensor matrix fixtures, genuine equal/unequal phase reassignments, positive rational thermal weights, exact integer-bin reopening and character-deficit upper, commutator leakage and spectator ratios. These are finite algebraic diagnostics, not Wilson ensembles or kernel replay. No continuous Wilson integration, Agda/Lean kernel acceptance, independent review, manual CI or master mutation. This note is a scoped analytical extension, not a promotion of any Clay gate.
