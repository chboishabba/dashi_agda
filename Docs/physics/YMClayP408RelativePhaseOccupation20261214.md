# TG156 — relative phase/energy fibres and packet-specific marked occupation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 87e0c0632c13d263c00a7cd01ee773176acd3562, 795 commits, mergeable at inspection. Follow Docs/SourceAttributionPolicy.md. User supplied two geometry viewers as inspiration: dashi_geometry_viewer.html (SHA256 39809a160757c4b1ea59969dcd2c4d9e918813a1d590635a5ff444e9b73e9f76; native addresses versus projected fibres, rank versus depth, native twelve-step return retained under macro display), dashi_monster_phase_visualizer.html (SHA256 2e6b75bec1502b6bab3fce53843ffcbe9d697a27b4fc6daedf2eba1527fa28f6; sections 54-dimensional residual discriminator and missing 54/moving role frame: dimension is not character, simultaneous role/site rotation differs from independent rotation). Credit these as user-supplied geometric motivation, not a physical identification. The latter's macro clock illustration is not used to replace the native clock; no Monster/Griess action, finite field embedding or continuous braid is asserted for Wilson theory. Original owners [Base369Ternary27HypervoxelFabricGeometryExact](../../DASHI/Foundations/Base369Ternary27HypervoxelFabricGeometryExact.agda), [C3NineSiteAlternatingOrbitExact](../../DASHI/Foundations/C3NineSiteAlternatingOrbitExact.agda), [BalancedTernaryPointedDepthRefinementExact](../../DASHI/Foundations/BalancedTernaryPointedDepthRefinementExact.agda), #1291 and the existing physical TG84–85 (YMClayP408RetainedBridgeAmplification20261210.md), TG143–145, TG149, TG154 and [TG155 RF1–5](YMClayP408MixedRowThermalFold20261214.md) are reused. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Classical finite character projection (Serre, Linear Representations of Finite Groups, DOI 10.1007/978-1-4684-9458-7), Cauchy–Schwarz/Hölder, spectral Jensen and interval incidence. New DASHI application: packet-matched two-sided marked occupation bounds on the literal BC5 trace and the complete mixed row, with an actual marked twisted-seam trace discriminator. No new compulsory criterion, no separate spectral gap for a hyperfabric projection. Preserve distinct JMD, donor, meta-introspector and reviewer credits.

## PO1. Exact relative phase and original clock

Use TG84's actual cyclic spatial-axis rotation U on the admitted original cubic periodic physical carrier, commuting with normalized positive injective transfer K, U^3=I. Set zeta=exp(2 pi i/3), P_q=(1/3) sum_j zeta^(-qj) U^j. These are the actual character projectors, not the replica C3. Use one admitted gauge-invariant slice mark H (multiplication by a bounded complex h) of spatial charge c, U H U*=zeta^c H, for example the original TG84 linear combination of rotated marks. Keep the charged mark and its adjoint in the admitted paired family; a real neutral mark has c=0. Neither the finite visualizer addresses nor its clock are substituted for physical eigenstates. In a common eigenbasis of K,U, H_ij=0 unless q_i-q_j=c mod 3. At finite cutoff the underlying positive transfer spectral degeneracies are retained; the projectors below use complete joint eigenspaces and do not split degeneracies by arbitrary basis choice.

Keep original BC5 even b>=2, u,v>=0, L=u+v+2b, N=2L, Z=Tr K^N. In LA1 l=u+b-1,r=v+b-1 so L=l+r+2. Write lambda_i=exp(-a E_i), omega_i=lambda_i^N/Z. For each ordered pair define the positive geometric mark weight

    g_ij=(omega_i omega_j)^(1/2) |H_ij|².

For the original D,E squared contrasts (not normalized by a new partition) the exact entry weights are

    D_ij=4 sinh²(ba(E_i-E_j)/2) (lambda_i/lambda_j)^(u-v) g_ij,
    E_BC5,ij=16 sinh^4(ba(E_i-E_j)/2) (lambda_i/lambda_j)^(u-v) g_ij.  (PO1)

For LA1's ||V||² and ||A||² the factors are respectively sinh²(a(E_i-E_j)) and 16 sinh^4(a(E_i-E_j)/2), with the tilt (lambda_i/lambda_j)^(l-r). These are exact entrywise factorizations, including unequal pads, no inverse operator is applied and no original time cell is contracted. In the original BC5 quotient the two factors yield the pointwise E_BC5,ij/D_ij=4 sinh²(ba(E_i-E_j)/2) on nonzero D entries. The zero contrast drops equal-energy entries. On |E_i-E_j|<=nu the tilt is at most exp(a nu |u-v|), or exp(a nu |l-r|) for LA1. Equal pads have no penalty; using an algebraic midpoint does not automatically establish its literal continuum admission.

## PO2. Matched packet estimate, including boundary reopening

Fix a common spectral cut Q (e.g. E>=E0) on BOTH endpoints, and J the original joint high-high near-static set min(E_i,E_j)>=E0 and |E_i-E_j|<=nu, or any further admitted spectral restriction. Put nu>0, choose a physical bin width Delta>nu and uniformly offset bins I_k(s)=[s+k Delta,s+(k+1) Delta) with s in [0,Delta). The packets are p=(k,q) with joint projector Q P_q 1_(I_k(s))(H_a); H_a=-log K/a. Let R_p(s) denote this projector. Optionally retain any genuinely conserved label commuting with K,U and H/H* in both endpoints; do NOT assign spectator labels merely from geometric analogy. Define actual marked endpoint masses

    m_out(p)=Tr(R_p K^N H H*)/Z,
    m_in(p)=Tr(R_p K^N H* H)/Z.

Each is nonnegative by spectral diagonal expansion. For multiplication H, normality gives m_out=m_in=m, with m=Tr(R_p K^N |h|²)/Z. For a more general nonnormal marked operator keep the two measures separately. Define p-c=(k,q-c), with any conserved label unchanged.

For the pairs within J whose energies lie in the SAME bin, Cauchy in each matched block gives

    sum_(i in p,j in p-c, (i,j) in J) g_ij
      <= sqrt(m_out(p) m_in(p-c)).

Proof: g_ij is the geometric mean of omega_i |H_ij|² and omega_j |H_ij|². Sum those two marginals only over the permitted entries, then enlarge them to the respective complete row and column capacities. Put

    F(s)=sum_p sqrt(m_out(p) m_in(p-c)),  Fbar=Delta^-1 int_0^Delta F(s) ds.

For a pair of distance d<=nu the measure of offsets keeping it in one bin is Delta-d; countable nonnegative sums justify Fubini/Tonelli. Thus the exact triangular reopening identity and upper are

    sum_J (1-|E_i-E_j|/Delta) g_ij <= Fbar,
    sum_J g_ij <= Fbar/(1-nu/Delta).                        (PO2)

The triangular factor must be retained; no independent random phase or temporal reweighting occurs. In particular no loss from arbitrary fixed-bin boundaries is ignored. Compatible nested packet refinement (common subdivisions of each matched pair, including retained labels) decreases the SAME-BIN upper F by Cauchy on the subpacket masses. It need not decrease Fbar/(1-nu/Delta) when the bin width changes, because the reopened boundary fraction changes. A coarse charge-only bound without bins, with no boundary factor, is also valid by the same Cauchy argument; take the minimum. This is an upper bound on selected physical transition weight, not a reconstruction or spectral-spacing assumption.

Combining PO1–2,

    D_J <= 4 sinh²(ba nu/2) exp(a nu |u-v|) Fbar/(1-nu/Delta),
    ||1_J V||² <= sinh²(a nu) exp(a nu |l-r|) Fbar/(1-nu/Delta),
    ||1_J A||² <= 16 sinh^4(a nu/2) exp(a nu |l-r|) Fbar/(1-nu/Delta). (PO3)

All masses have the original full-period normalization. One may estimate F(s)<=sqrt(sum m_out sum m_in) by actual marked moments, and for normal slice marks sum m <= w_Q^(1-1/n)||h||_(2n,mu)^2 as in RF4. The matched bound can be much sharper than ordinary occupation when one of the required phases is missing; no claim of strict improvement on all calendars. The new part is the phase/energy matched moment affinity and native boundary reopening, not the old selection rule.

## PO3. Exact C3 marked character deficit and actual uncut seam

For normal multiplication and c=1 or 2, in each fixed energy packet k let m_q=m(k,q), M=sum_q m_q, z=sum_q zeta^q m_q. Then

    M - sum_q sqrt(m_q m_(q-c))
      = (1/2) sum_q (sqrt(m_q)-sqrt(m_(q-c)))²
      >= |z|²/(2M),                                      (PO4)

with zero convention when M=0. Indeed (sqrt(m_q)+sqrt(m_(q-c)))²<=2M and sum_q (m_q-m_(q-c))²=2|z|² by the three-character identity. The actual readout is z=Tr(Q 1_(I_k(s))(H_a) U K^N |h|²)/Z. This is a MARKED character trace, not the dimensions of the Hilbert sectors. Uniform masses give zero deficit; a single occupied phase gives full deficit. At c=0 there is no such phase deficit. Refinement gives sum_k |z_k|²/M_k>=|sum_k z_k|²/sum_k M_k; it retains genuine phase-energy correlation rather than requiring independent charge and energy.

The uncut full marked trace z_all has a literal original Wilson twisted seam:
    z_all = int |h(x)|² K^N(R^(-1)x,x) dm(x)/Z,
where R is the actual axis permutation acting on the raw spatial slice, U f(x)=f(R^(-1)x). Use the gauge-projected original kernel on raw slice Haar; K annihilates nonphysical gauge directions, so the trace equals the physical trace. K^N smooth and positive, |h|² phase invariant, h nonzero: z_all>0. The untwisted marked mass M_all uses K^N(x,x). In the standard original Wilson convention the spatial half-action is invariant under R and the normalized real trace of each electric plaquette lies in [-1,1]. If there are n_link spatial links, comparing the first row for R^(-1)x versus x at fixed y and temporal frames gives K(R^(-1)x,y)>=exp(-2 beta n_link) K(x,y). Positive composition yields the same comparison for K^N. Thus
    exp(-2 beta n_link) M_all <= z_all <= M_all.             (PO5)
Upper also follows from |Tr U C|<=Tr C for C=K^(N/2)|h|² K^(N/2)>=0. This supplies a literal finite-cutoff Wilson producer for the marked character, with an intentionally crude extensive seam cost; it gives NO common physical lower bound. The new twist is a boundary condition in the original trace, not a claim of a Monster action. Energy-cut kernels need not be pointwise positive, so do not apply this argument to individual packets or Q. For a common high-energy Q the identity z_all=z_Q+z_(I-Q) and |z_(I-Q)|<=M_(I-Q) yield |z_Q| >= [z_all-M_(I-Q)]_+. By PO4 the high packet deficit summed over bins is at least |z_Q|²/(2M_Q). This is a conditional lower bound, not an assertion that it remains significant at physical calibration. The actual marked twisted seam relative to the late D, including the retained energy projector, is the next physical producer on this route. No inference from the abstract 54-dimensional equality.

## PO4. Allocate the existing folded row moment over actual packets

Use TG154/155's complete signed row A=K_(G_h), charged by the same c as h by equivariance of the bi-invariant Hessian and actual action under physical rotation. For complex marks use the reflected conjugate row A*, not a self-adjointness claim for the charged operator. M_h=K^(l+1) A K^r/sqrt(Z). For each ordered pair the geometric weight for this width-one insertion is (lambda_i lambda_j)^(L-1)|A_ij|²/Z, with tilt (lambda_i/lambda_j)^(l+1-r). The natural packet capacities are
    C_out(p)=Tr(R_p K^(N-2) AA*)/Z,
    C_in(p)=Tr(R_p K^(N-2) A*A)/Z.
These are positive diagonal sums, not ordinary occupation. The same block Cauchy and boundary reopening yield
    ||1_J M_h||² <= exp(a nu |l+1-r|)/(1-nu/Delta)
                  * avg_s sum_p sqrt(C_out(p) C_in(p-c)).   (PO6)

Rather than bound every packet by the whole row moment, refine RF2 itself. Fix n=2^k>=2, N>=2n, v=N/n-2. Define positive F_A=K^(v/2) AA* K^(v/2), F_A*=K^(v/2) A*A K^(v/2). Let
    w(p)=Tr(R_p K^N)/Z,
    r_out(p)=Tr(R_p F_A^n)/Z, r_in(p)=Tr(R_p F_A*^n)/Z.
Spectral Jensen in each K eigenvector gives (F_A,ii)^n<=(F_A^n)_ii. Then scalar Holder on the packet (with the actual K weights) gives
    C_out(p)^n <= w(p)^(n-1) r_out(p),
    C_in(p)^n <= w(p)^(n-1) r_in(p).                        (PO7)
Indeed C_out is Tr(R_p K^(N(1-1/n)) F_A)/Z. No commutation between F_A and R_p assumed, and zero weight packets give zero. The positive r allocations sum over a complete partition to Tr(F_A^n)/Z, bounded by RF2 and the actual same-period row moment E_mu |G_h|^(2n). For Q a proper cut the sum is at most this global bound. The adjoint moment has the same bound under actual reflection or use separate moments for the two orientations. Do not interpret each r_p individually as a positive classical conditional path moment; these are positive operator diagonal weights with a path-moment upper on their total.

Define
    W(s)=sum_p sqrt(w(p)w(p-c)),
    R(s)=sum_p sqrt(r_out(p) r_in(p-c)).
Sum (PO7) after taking square roots and use Holder over matched packets to get the quantitative retained row estimate
    ||1_J M_h||² <= exp(a nu |l+1-r|)/(1-nu/Delta)
                   * avg_s [W(s)^(1-1/n) R(s)^(1/n)]
                <= exp(a nu |l+1-r|)/(1-nu/Delta)
                   * Wbar^(1-1/n) Rbar^(1/n).             (PO8)
This uses the original TG155 fold once per orientation, not once with a full moment cap for each bin. W<=w_Q and R<=E_mu |G_h|^(2n), but actual phase and energy mismatch may make either much smaller. No spectral multiplicity or shorter-period normalized trace enters. With equal LA1 pads l=r the tilt here is exp(a nu), not 1, because the original row has width one. Take min with RF3 where useful. RF3/PO8 concern the entire mixed row, not the isolated excitation piece or the entire acceleration. All other virial terms remain signed before physical norm. The original coincident fixed-stencil UV moment admission for RF2 is required; no independent generated law or uniform calibrated extensive moment asserted.

## PO5. Common conserved fibre and backward boundary

If an ACTUAL conserved common label s commutes with the transfer, phase and marked operator, marked pairs never mix labels. It may be retained in p and p-c in PO2–8 without extra boundary penalty; Cauchy under refinement cannot increase the same-bin affinity. As a diagnostic, for independent K=K_a tensor K_s, H=H_a tensor I, U=U_a tensor I, retain the identical spectator eigenstate index and use active-relative energy bins/cut, or the uncut energy sum (E0=0) with uniformly translated absolute bins. Each slice marked capacity on that fibre equals omega_s times its active counterpart. A literal width-one row A=A_a tensor K_s also gives F_A=F_Aa tensor K_s^(N/n), so each folded-moment capacity has exactly the same omega_s factor. In each affinity the factor is omega_s, which sums to one. Averaging offsets commutes with the common spectator energy shift modulo Delta. This shows exact spectator cancellation for these bounds in that diagnostic, not for a high cut on total absolute energy (which changes with spectator), and not a claim that Wilson factorizes. If no conserved common label is available keep the actual interacting carrier; never delete physical detail based on count or display alone.

For a slow witness E_BC5/D<=epsilon, PO1 gives D_(|E_i-E_j|>nu)/D <= epsilon/[4 sinh²(ba nu/2)]. Thus if the entire high-high part carries fraction xi>0 of D, its near-static J must carry fraction at least [xi-epsilon/(4 sinh²(ba nu/2))]_+. PO3 now forces a necessary marked matched-phase/energy affinity relative to the original D:
    Fbar >= (1-nu/Delta) [xi-epsilon/(4 sinh²(ba nu/2))]_+ D
            / [4 sinh²(ba nu/2) exp(a nu |u-v|)].           (PO9)
A genuine relative upper strictly below this on a common physical calendar excludes the claimed high-high share. No claim that the character imbalance, actual packet moments or calibrated twisted seam attain such a bound. Uniform sector masses can erase the phase gain, and distinct states of almost equal energies still have arbitrarily small BC5 contrast. PO5 is too weak on its own under extensive refinement. The remaining P0 is the actual marked relative occupation and low-absolute-band signed physical margin, or direct P.408. Do not promote sector symmetry or the attached geometry to a mass gap. Preserve TG141's 60-row A0.1, A0.2/C1, conditional B1/B3, G1, H04–06, V01–04. Both Clay flags false.

## Verification

Actual local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_relative_phase_occupation.py: 54,198 exact rational assertions PASS. Git blob 96d25200358e2c5906cf0b8402d2ce5c4d26dc8e matches remote. Exact integer-energy offset incidence, nine-state charged matrix fixtures and unequal-pad velocity, Cauchy capacity and compatible subdivision, 3-character deficit, common spectator clock, positive folded moment allocations for charged six-state row matrices, exact original BC5 D/E weights, and positive cyclic configuration-kernel twist fixtures. Radical upper checks use rigorous rational square-root enclosures, not floating tolerances. Discrete integer-energy offset fixtures are tests of the incidence algebra, not continuous Wilson field computation. No Agda/Lean executable on local PATH, no kernel replay or independent acceptance, continuous Wilson integration, manual CI, subagents or master mutation. No common physical margin or calibrated marked character estimate certified.
