# TG167 — Collective magnetic increment through the original electric midpoint

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/pull/1589) 4b4a847b205a2e6bb16c1511db32b12f5a1e3521. Continue [TG166 §§3,5–7](YMClayP408LocalPolarContact20261214.md), [TG165 MC1](YMClayP408ModularScore20261214.md), [TG55](YMClayP408RetainedBridgeAmplification20261210.md), [P.205](YMClayTerminalSignedPlaquetteSusceptibility20261207.md), [original UV moments](YMClayTerminalAllGroupUniformMarkedUV20261204.md) and [TG143 TB3](YMClayP408TerminalBandCut20261214.md). No new compulsory route. Original physical sources: Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090; Peter and Weyl DOI 10.1007/BF01475409; classical Clebsch–Gordan rule (Fulton and Harris, Representation Theory, §11); modified Bessel recurrence [DLMF §10.29](https://dlmf.nist.gov/10.29). Ordinary trace cyclicity, weighted Cauchy–Schwarz and product-support commutation are classical. The same-period polar increment Gram, sparse local commutator bound and original UV moment application are the DASHI deductions. Preserve earlier JMD, donor, reviewer and meta-introspector attribution under the [source policy](../SourceAttributionPolicy.md).

![The original midpoint, full signed square and sparse local commutator](figures/YMPolarIncrement.svg)

## PI1. Exact original-period increment before any local absolute bound

Work on the defining SU(2) original spatial lattice, nonaliased plaquettes, actual physical invariant Haar space. Use K=M C M with M=exp(-s B/2), 0<=s<=beta, original temporal electric convolution C at beta>=1. At isotropy s=beta. The raw C is a product of link convolutions and preserves the invariant space. Gauge-integrated original row traces may be represented on this space, or by the raw product with the gauge projector and temporal gauge variables as in TG165. Keep the actual integer period N>=2, Z=Tr K^N and rho=K^N/Z. Set

    C^(1/2) M = U K^(1/2),
    W=U rho U* = C^(1/2) M K^(N-1) M C^(1/2)/Z.

The state W is a positive normalized electric midpoint state. It is not an independent Gibbs law, a probability distribution on spin labels alone, or a stationary vacuum substitute. No fractional full magnetic time row is inserted.

For a real bounded plaquette multiplication O commuting with M (also any finite real sum of such multiplications), use on the finite harmonic core

    T=C^(1/2) O C^(-1/2),
    T*=C^(-1/2) O C^(1/2),
    A=T-T*.

These are generally unbounded. They are NOT asserted to have bounded norm or an inverse on the full Hilbert space. The polynomial spin bounds and actual state moments in PI2–3 justify every quadratic form below on the polar states. Write ||V||_W²=Tr(W V* V), using quadratic forms. The original one-step increment of TG166 is

    Delta_O=1/2 E[(O(x_1)-O(x_0))²]
           =Tr(K^N O²-K^(N-1) O K O)/Z >=0.

All temporal frames and the actual closing arc remain. Because O commutes with M, polar multiplication gives

    Tr(W T*T)=Tr(K^(N-1) O K O)/Z,
    Tr(W T²)=Tr(rho O²),
    Tr(W (T*)²)=Tr(rho O²).

Thus, using (T*)T and the order of all factors, exactly

    Delta_O + (1/2)||A||_W² = (1/2) Tr(W [T,T*]).           (PI1)

Indeed T²+(T*)²-2T*T+(T*-T)(T-T*)=TT*-T*T. This is the sign of the complete square, not the sign of each mixed term. In particular, do not treat the two ordered products of TG166 §3 as cancelling pointwise.

For the actual spatial deficits O_p=1-t_p, define T_p,A_p correspondingly. For real coefficient vectors c use Delta(c)=Delta_(sum c_p O_p). Let Delta, G, J be the real symmetric matrices of the following quadratic forms (by polarization):

    c^T Delta c=Delta(c),
    c^T G c=||sum c_p A_p||_W²,
    c^T J c=(1/2) Tr(W [sum c_p T_p, sum c_q T_q*]).

Then

    Delta + G/2 = J,       0<=Delta<=J,   0<=G<=2J.       (PI2)

Here inequalities are positive semidefinite ordering of finite matrices over original face labels. Since C is a raw product, T_p and T_q* commute whenever their link supports are disjoint. Gauge restriction preserves the equality. Therefore J has zero entries off the face-overlap graph. In particular Delta_pq=-G_pq/2 there, not an assertion of independent increments or a sign on each covariance. The complete skew Gram may have long-range entries, but it is positive and is subtracted from J when computing Delta. Its cost is controlled by the same sparse positive J. This is an exact original collective relation for the actual same one-step clock.

## PI2. Polar state local spin moments are original row insertions

Let D_l be the positive S³ Laplacian on original link l, eigenvalue j_l(j_l+2). For every fixed nonnegative integer k,

    Tr(W D_l^k) = Tr(K^(N-1) M D_l^k C M)/Z.              (PI3)

This uses commutation with C and has no earlier-period normalizer. At fixed finite cutoff the electric coefficients decay factorially; polynomial derivatives of the convolution are bounded integral kernels. The identity follows directly by positive trace factorization for D_l^k, or finite spin compression followed by monotone convergence of the positive quadratic form. The right side is the original temporal plaquette insertion (D_l^k c_beta)(g)/c_beta(g) under the actual full periodic law, with the original temporal gauge frame g. This is a signed kernel insertion even though its integrated value is nonnegative.

On SU(2) set t=Re Tr(g)/2, y=1-t², c_beta(g) proportional to exp(beta t). On functions of t, D=-y partial_t²+3t partial_t. Conjugating by the exponential gives the exact jet recurrence

    f_0=1,
    f_(k+1)=-y d_t² f_k+(3t-2 beta y)d_t f_k
                    +(3 beta t-beta² y) f_k,
    f_k=(D^k c_beta)/c_beta.

When y is retained as a polynomial variable, d_t=partial_t-2t partial_y. Every monomial beta^p y^q t^r has p-q<=k, p<=2k and q,r>=0. Induction: each derivative lowers the y power by at most one, the leading second-derivative coefficient restores one, and multiplication by beta² y raises p-q by one. Terms with vanished derivatives are omitted. The claim follows from f_0 and each listed term. There are only fixed finitely many terms for each k. Since |t|<=1 and 0<=y<=2(1-t), the original temporal deficit moment bound gives

    Tr(W (1+D_l)^k) <= C_(G,k) beta^k                     (PI4)

at isotropy on the admitted original all-set UV calendar, uniformly in l and volume. This uses the actual temporal plaquette moments, not a Gaussian or independent midpoint field approximation. Without the UV admission the pointwise jet bound gives Tr(W (1+D_l)^k)<=C_k beta^(2k), for every finite spatial restoration s at fixed temporal beta>=1. No spatial-coupling uniform UV moment is silently imported.

The commuting link Casimirs have an ordinary joint spectral probability under W. Therefore for any fixed collection of at most four links, Holder gives the product moment bound of order beta to the number of factors for products of (j_l+2)² on the isotropic calendar; use (j+2)²<=4(1+j(j+2)). The same argument with the pointwise bound gives beta to twice that number along the whole finite-cutoff restoration. The distribution need not factor across links.

## PI3. Control the local conjugations before summing plaquettes

The defining plaquette trace t_p is bounded by one, and its multiplication shifts the four incident link labels j_l by ±1 (the reversed-link representation has the same SU(2) tensor rule). Decompose into the at most 16 shift components by orthogonal raw link representation-degree projections. Each component has operator norm at most one, since for a fixed shift distinct input sectors have orthogonal output sectors. This works before gauge restriction, and the Casimir projections and complete trace preserve gauge invariance. Ignore nonexistent negative labels. The identity contribution to O_p cancels from A_p.

For the one-link c_j=I_(j+1)(beta)/I_1(beta), Bessel recurrence and the decreasing ratio used in TG166 give

    1<=c_j/c_(j+1)<=1+2(j+2)/beta.

For an allowed four-link shift sigma put r_sigma²=prod_l c_(j_l+sigma_l)/c_(j_l). With x_l=2(j_l+2)/beta, Q=prod_l(1+x_l), we have 1/Q<=r_sigma²<=Q, and

    |r_sigma-r_sigma^(-1)|² <= (Q-1)²
                              <=15 sum_(empty!=I subset supp p) prod_(l in I) x_l².

Indeed Q-1 is the sum of the 15 square-free monomials and Cauchy bounds its square. The multiplier for A_p on this shift is r_sigma-r_sigma^(-1). Summing shifts by Cauchy, then using PI4 on the original state W, proves

    ||A_p||_W² <= C/beta     (isotropic UV calendar),
    ||A_p||_W² <= C          (finite-cutoff spatial restoration).    (PI5)

Every term in the first bound has at least one x factor squared, and the fixed-order spin product moment pays beta^(-|I|). No factor of the number of spatial links occurs. All these operators on finite harmonics have polynomial growth in the incident spin labels by the same ratio bound. For products with several fixed plaquettes the degree remains finite. For the finite sum defining O at fixed volume this gives a polynomial bound with finite constants. Each polar eigenstate U phi_i=C^(1/2) M phi_i/sqrt(lambda_i) lies in the domain of every such polynomial. Equation PI3 bounds their W-weighted squares, including any fixed products needed for PI1, so finite spin cutoffs converge in the corresponding weighted norms by dominated convergence. The two expressions for T and its formal adjoint agree with the core calculation on these domains. In PI1, T² on a polar eigenstate equals C^(1/2) O² M phi_i/sqrt(lambda_i), since the bounded O preserves the finite-shift polynomial domains and C^(-1/2) is only used on its indicated range. The adjoint expression for (T*)² is consumed as the conjugate quadratic pairing. This supplies the trace manipulations without assuming bounded conjugation by C^(-1/2).

The other norm can be bounded using the original physical eigenbasis, not a pointwise comparison of midpoint states. For Hermitian O_p, weighted arithmetic–geometric mean gives

    ||T_p||_W²=Tr(K^(N-1) O_p K O_p)/Z
              <= Tr(rho O_p²).

In the eigenbasis use lambda_i^(N-1) lambda_j <= ((N-1)lambda_i^N+lambda_j^N)/N and the symmetry of |O_p,ij|². This bound also follows from the original nonnegative increment. Thus ||T_p||_W<=C/beta by the admitted original spatial deficit second moment at isotropy; <=2 otherwise. Since T_p*=T_p-A_p, PI5 gives

    ||T_p*||_W <= C/sqrt(beta)   (isotropy),
    ||T_p*||_W <= C              (full finite restoration).

These bounds do not substitute a midpoint distribution for the original UV law.

## PI4. Collective bounded-incidence cost and the existing TG166 receiver

For overlapping faces, Cauchy in the same W state yields

    |Tr(W [T_p,T_q*])|
       <= ||T_p*||_W ||T_q*||_W + ||T_q||_W ||T_p||_W
       <= C/beta

at isotropy, and <=C throughout the finite restoration. For disjoint faces the term is exactly zero by PI2. On the nonaliased cubic spatial inventory each link occurs in at most four spatial faces and each face has four links. A safe bound on the number of overlapping faces including itself is 16. Thus using 2|c_p c_q|<=c_p²+c_q², the full signed quadratic satisfies

    0<=Delta(c)<=C ||c||_2²/beta,   ||A_c||_W²<=2 C ||c||_2²/beta
                 (isotropic UV calendar);
    0<=Delta(c)<=C ||c||_2²,         ||A_c||_W²<=2 C ||c||_2²
                 (all finite spatial restoration, beta>=1).        (PI6)

The constants depend on the fixed representation/geometry, and on the admitted UV constants in the first line. At isotropy also retain the original TG166 separate moment bound C ||c||_1²/beta² and take the minimum. This result includes the full interacting exterior in W and the negative square; no spatial factorization of W or product field approximation is used. For real c,d, the increment bilinear form is bounded by C ||c||_2||d||_2/beta at isotropy by positivity and Cauchy, and analogously along the finite restoration. On disjoint support the exact identity Delta_cd=-G_cd/2 holds. The lower bound from P.205/TG166 is unchanged. For m unweighted spatial faces the original lower order m/beta² and the new upper m/beta leave one power of beta unpaid; the volume order now matches. For fixed small stencils keep the sharper previous beta^-2 upper bound.

Return to the actual magnetic ordered-product receiver of TG166 §5. There J_O (the filtered squared rows there, NOT the sparse matrix J here) is <=2 Delta_O. Consequently the first term in Gamma can now be estimated on the complete collective source T=sum c_p O_p as

    ||H|| sqrt(2 Delta_T) <= C ||H|| ||c||_2/sqrt(beta)

at isotropy, or <=C ||H|| ||c||_2 all along finite restoration. Take min with the previous l1 bound. For log-isotropic coupling T=beta B this costs O(||H|| sqrt(beta m)), whereas the former separate-moment cost was O(||H|| m). For spatial-only T=B the cost is O(||H|| sqrt(m/beta)) at isotropy and O(||H|| sqrt(m)) on the full finite restoration. These are improvements in the actual contact norm estimate, not a bound after division by sqrt(D). The OTHER ordered product ||T|| sqrt(2 Delta_H), finite pad correction ||H|| ||T||/(12 alpha), and electric term in TG166 are retained. We do not infer a uniform bound on the full contact or cancel these with an unrelated source. On an admitted overlap of two plaquette sums the above bilinear bound applies to their true increment, but not automatically to the BC5 triple spectral response.

## PI5. Backward edge and next exact remaining calculation

The same physical TB3 witness still demands E>=delta_G D or sufficient direct P.408. PI6 removes the quadratic-in-inventory overcount from the original magnetic increment, including at intermediate spatial restoration couplings, and gives a new exact local-minus-collective-square ledger for the original row. It does not suppress the signed high-intermediate-state terms in TG166 or supply a uniform ratio derivative. The microscopic increment is not the calibrated physical contrast. In particular retain TG166's fixed-mark countercontrol and the earlier intermediate-crossing recovery control. The surviving next calculation is the complete signed pairing of the two ordered products and the original bulk S with the actual BC5 witness, retaining the PI2 negative square before any spatial sum. Do not demand that the entire unmarked score have a uniformly bounded norm. No new mandatory criterion; TG143 and the direct original P.408 remain primary. Preserve the same-H B1/B3 conditional adapters, A0.1 applicability, A0.2/C1, G1, H04–06, V01–04 and all 60 historical IDs. Both Clay flags false.

## Verification

[Python/SymPy checker](../../scripts/check_ym_polar_increment.py) locally executed with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 14,878 exact rational/symbolic assertions and 520 numerical Bessel diagnostics PASS. Executed Git blob 5c4b87428dba04ef75af6e5efa68a62bdabeca0a. Twenty-four original-period finite product-spectrum fixtures with commuting magnetic multiplication, overlapping and disjoint supports, all signed coefficient vectors in {-1,0,1}^4; exact polynomial jet recurrences to order eight, shift factors and two negative controls (nonproduct electric spectrum and noncommuting magnetic multiplication). These test the finite algebra, not a four-dimensional continuous Wilson integration or numerical proof of the spin moment admission. [Rendered and inspected diagram](figures/YMPolarIncrement.svg), blob 02c5d3f2dd44ef64bee6aa5dc990d574cc44e124. Existing [Lean owner](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) and [Agda owner](../../DASHI/Physics/YMCollectiveColumnWeld.agda) extended with noncommutative and scalar algebra only. No local Agda/Lean executable, kernel replay, CI, subagents, independent review or master mutation. Maintain [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg167--collective-polar-increment), [Paper 3](../papers/live/Paper3YangMillsClayDraft.md), and [remaining-lemma ledger](../roadmaps/YMClayTerminalRemainingLemmaLedger20261204.md).
