# TG165 — original Wilson logarithmic coupling tangent and exact bulk-to-contact transport

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [PR #1589](https://github.com/chboishabba/dashi_agda/pull/1589) c5c1fbcdb4f1f9728d69b89a264135cf30e3f9d8. Continue [TG55–64 and BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG163 EJ1–5](YMClayP408ExcursionJumpBudget20261214.md), [TG164](YMClayP408WallFrequency20261214.md), [TG127](YMClayP408ShiftedScore20261214.md) and [TG143 TB1–3](YMClayP408TerminalBandCut20261214.md). This evaluates the complete existing coupling tangent by a different algebraic decomposition; no termwise equality with separate JS2–3 potentials and currents is asserted. Not a new compulsory route. Physical source: Wilson DOI 10.1103/PhysRevD.10.2445 and Lüscher DOI 10.1007/BF01614090. Classical matrix logarithm divided differences: Daleckii–Krein, see R. Bhatia, Positive Definite Matrices (Princeton, 2007), chapter 2, p.60 onward, [accessible text](https://www.cmat.edu.uy/~lessa/tesis/Positive%20Definite%20Matrices.pdf); standard operator-monotone logarithm, polar decomposition, Duhamel differentiation, Schur product/Fourier positivity and trace cyclicity. Hyperbolic partial fractions and products: [NIST DLMF §4.36](https://dlmf.nist.gov/4.36). The actual Wilson polar score, its positive double-commutator decomposition, domain-controlled contact transport, and BC5 witness-relative estimates below are DASHI deductions. Preserve original JMD, donor, meta-introspector and reviewer provenance according to Docs/SourceAttributionPolicy.md.

![One periodic trace, bulk correction and original mark contacts](figures/YMModularScore.svg)

## MC1. Original electric and magnetic tangent on the same physical transfer

Use defining SU(2), at fixed nonaliased finite spatial volume and finite positive beta. On the physical invariant Haar subspace C is the actual normalized electric convolution, with the original SU(2) link character multipliers I_(j+1)(beta)/I_1(beta), and B>=0 is the full original spatial deficit multiplication. With M=exp(-beta B/2), K=M C M, fix L=-log K (dimensionless absolute energy, NOT the mesh-divided Hamiltonian). The link multiplier normalization and any overall positive scalar on K do not change BC5 D,E or their ratio when normalization is consistent. Work with C a positive contraction. K is positive injective on the physical subspace, C^(1/2)M has dense range and zero kernel, and its polar decomposition is C^(1/2)M=U K^(1/2), U unitary there. No inverse of K is applied as a bounded operator. Set A=-log C, electric derivative E_el=beta partial_beta log C of TG55, P=U* E_el U. The electric generator commutes with C. The actual fixed-mesh tangent (dot=beta partial_beta) is

    dot K=-(beta/2)(BK+KB)+K^(1/2) P K^(1/2).              (MC1)

TG163 implies 0<=E_el<=(800 beta+1) A as forms for beta>=1. Operator monotonicity of log on positive operators, by regularization in the injective compact case, gives

    K<=M²,  beta B<=L;
    C^(1/2) M² C^(1/2)<=C,  U* A U<=L;
    0<=P<=c_beta L, c_beta=800 beta+1.                     (MC2)

These are absolute-energy form estimates; the extensive Perron energy may NOT simply be subtracted from their right sides. Gauge restriction is performed on the same physical subspace for each factor. The actual electric character coefficients give trace class K^p for every p>0 at fixed spatial volume, since the SU(2) coefficients have factorial decay at fixed beta, with polynomial representation multiplicities, the spatial tensor product is finite, and the bounded M factors preserve singular-value decay. No uniform spatial-volume estimate inferred.

For fixed-temporal spatial restoration K_s=exp(-s B/2) C exp(-s B/2), use ordinary partial_s, keeping C and original mark fixed. Then dot K=-(BK+KB)/2, with the same formulas below replacing beta B by B and setting P=0. This is the actual sign when B denotes deficit, not trace; their difference is an additive constant in the score. This version also applies to a fixed bounded magnetic perturbation B_w in the original exponent (commuting multiplication), with signed coefficients allowed, at a fixed base coupling. Do not conflate partial_s and the isotropic log-coupling derivative. A changing physical calibration or changing raw mark has an additional literal derivative, not included here.

## MC2. Positive double-commutator correction

At a fixed parameter let lambda_i>0 be the eigenvalues of K and h_i=-log lambda_i. In any finite spectral compression freeze its projection when taking derivatives. Write omega=h_i-h_j, and define even continuous functions

    F(omega)=(omega/2)coth(omega/2), G(omega)=(omega/2)/sinh(omega/2),
    F(0)=G(0)=1,
    m(omega)=(F(omega)-1)/omega², m(0)=1/12,
    e(omega)=(1-G(omega))/omega², e(0)=1/24.

Daleckii–Krein, applied to the actual tangent MC1, gives

    dot L_ij=beta F(omega) B_ij-G(omega) P_ij.
    S=beta B-P,  R_ij=beta m(omega) B_ij+e(omega) P_ij,
    Q_ij=omega R_ij,
    dot L=S+[L,Q]=S+[L,[L,R]].                            (MC3)

The diagonal of the tangent is exactly the diagonal of S, including repeated eigenvalues. Q is skew-adjoint in the finite matrix. No singular relative-energy division: both m,e are regular at zero and Q vanishes on the equal-energy blocks. For the spatial-only derivative replace beta B by B, P=0. This is an exact local derivative in the original coupling, not a new physical Hamiltonian or a perturbative approximation.

Both m,e are Fourier transforms of finite positive even measures. Indeed the coth partial fraction gives m=2 sum_(n>=1) (omega²+4 pi² n²)^(-1), a positive mixture of Fourier transforms of exp(-2 pi n |t|). The total mass m(0)=1/12. The sinh infinite product gives G=prod_(n>=1) (1+omega²/(4 pi² n²))^(-1). This is the characteristic function of the sum of independent centered Laplace variables with scales (2 pi n)^(-1), converging in L², variance 1/12. Equivalently it has logistic density (pi/2) sech²(pi t). For any such symmetric probability nu, (1-G(omega))/omega²=int nu(dt) int_0^|t| (|t|-r) cos(r omega) dr. Thus e has a positive even Fourier measure of mass 1/24. Schur multiplication by these kernels is positive, and is averaging of conjugations by exp(itL). It preserves upper operator bounds by functions of L with the corresponding mass factor. Consequently

    R>=0,  R<=(1/12+c_beta/24)L,
    ||R_B||<=beta ||B||/12, R_B=beta m(ad L)B.            (MC4)

In the signed local spatial perturbation replace the last bound by ||B_w||/12, without requiring R_B>=0. For general unbounded P these statements are form inequalities: P=L^(1/2) T L^(1/2) with bounded positive T<=c_beta I; the Schur average of T commutes with the outer L^(1/2) in that formula. No claim of uniform operator norm for the full R.

## MC3. No unbounded commutator is silently moved through a trace

The following finite spectral compression proof suffices at fixed cutoff; it does NOT require an operator-norm differentiable log of the original compact K. Let q_m=omega m and q_e=omega e. For real omega, |q_m|<=1/2 by the coth identity and exp(|omega|)-1>=|omega|; |q_e|<=min(|omega|/24,1/|omega|) off zero, since G is between 0 and 1 and e is positive definite with mass 1/24. For the actual columns of Q_B, sum_i |(Q_B)_ij|²<=beta² ||B||²/4. For the electric part use P_ij=sqrt(h_i h_j) T_ij. Uniformly in i at fixed j, h_i |q_e(h_i-h_j)|²<=C(1+h_j): if h_i<=2h_j+2 use |q_e|<=1, otherwise |h_i-h_j|>=h_i/2 and use 1/|omega|. Therefore

    sum_i |Q_ij|² <= C [beta² ||B||²+c_beta² h_j(1+h_j)].

For every p>0, Q K^p and K^p Q are Hilbert–Schmidt by the actual trace of positive powers with polynomial log weights; the latter is minus the adjoint of the former. These are limits of the finite compressed products in Hilbert–Schmidt norm. In particular K^p [Q,H] K^q for any bounded mark H and p,q>0 is a well-defined padded limit: write the two terms with K^p Q or Q K^q first. No standalone bounded Q or [Q,H] asserted.

For n>0 integer let

    B_n=-int_0^n K^(n-t) S K^t dt.

S is form bounded by (1+c_beta)L in absolute form norm. The integral is trace-norm convergent: on t<=n/2 factor the form as K^(n-t) L^(1/2) W L^(1/2) K^t, with W bounded, use the trace norm of the left factor and the O(t^(-1/2)) operator norm on the right. Reverse at the other endpoint. Finite spectral compressions converge by dominated convergence and trace-class approximation. The same products with n/2 pads show [K^n,Q] is trace class. The direct integer tangent dot K^n is trace class from the bounded magnetic multiplier and actual electric character derivative (factorial tail at fixed beta). The finite matrix Duhamel identity, passing to this trace-norm limit, is

    dot K^n = B_n + [K^n,Q].                               (MC5)

For spatial restoration the same argument is simpler because S=B bounded. Fractional powers inside the integral are functional-calculus interpolation of a derivative, NOT inserted as fractional physical Wilson rows. The full physical clock, all integer placements and original period are untouched.

## MC4. Exact transport to both mark contacts

Take an original trace with two bounded literal marks H,H*, each with its actual padding, positive integer arcs n,m, N=n+m and common Z=Tr K^N. For a path insertion keep its literal kernel, total widths and explicit parameter derivative. For the fixed slice mark C(t)=Tr(K^(N-t) H K^t H*)/Z, MC5 gives the two bulk insertions B_(N-t),B_t plus the contact replacements

    H -> [Q,H], H* -> [Q,H*].

Indeed in finite dimensions the commutator terms on the arcs equal the negative of those on the marks in the complete trace of [K^(N-t) H K^t H*,Q]=0. The signs displayed are the resulting ones. Since Q*=-Q, [Q,H*]=[Q,H]*; the original adjoint is preserved. The unmarked commutator contributes exactly zero to dot Z, leaving dot Z=-N Tr(S K^N). By the preceding trace/pad estimates this identity survives removal of the auxiliary spectral cutoff at fixed original finite lattice. For a finite product the same Leibniz sum holds at every actual mark. All corrections between unmarked factors have been accounted for by the two endpoints of each arc. No separate sum of absolute intermediate current costs. Keep the complete signed finite difference before taking a norm. Normalization terms cancel exactly in dot E-(E/D)dot D.

This reassembles the complete original coupling response, including the parts separately represented by TG59–64's potential/current/endpoint/contact/mixed decomposition. It does NOT assert that the JS3 potential or current separately vanishes or that the remaining bulk insertion S has a favourable sign. A bare multiplication mark H commutes with B, but not necessarily with Q or P. Contact terms may not be deleted on the basis of [B,H]=0. Moving marks must include their explicit actual derivatives.

## MC5. Backward-weighted contact sensitivity on BC5, including the fast tail

Return to actual BC5 X=K^(u+b/2)(H K^b-K^b H)K^(v+b/2)/sqrt(Z), b even, N=2(u+v+2b), with u,v positive and on the literal admitted late calendar. D=||X||², E=||Y||² for the complete second contrast, r=E/D, and multiplier f(omega)=4 sinh²(b omega/2). Let X_c be the SAME BC5 first-contrast linear map applied to [Q,H], using its two-sided padded meaning from MC3. For the contact part alone with K fixed,

    dot r_contact = 2 Re <(f(ad L)-r)X,X_c>/D,
    |dot r_contact| <= 2 sqrt(Var_rho(f)) ||X_c||/sqrt(D). (MC6)

Here rho is exactly the original probability |X_ij|²/D on energy pairs. These formulas follow by differentiating both complete squared norms and keeping the normalization. They require the second multiplier moment (finite on the stated padded/late scope); they are not a bound from raw mark size or a normalized auxiliary measure. For the actual TB2 folded positive reference A_*, y=exp(-b|omega|), f=(1-y)²/y, j>=2 and 0<v<1,

    Var_rho(f) <= int f² d rho
               <= f(v) r + 2 v^(j-2) F_*/D.              (MC7)

On y>=v use f²<=f(v) f; on y<v use f²<=1/y² and the original 1+y^J<=2, with F_*=int dA_*. This uses the same reference cap and nonzero compact witness D>=c_word r_ref^j of TG143 (r_ref>v) in the prescribed mesh-first/late order; its fast term tends to zero there. No assumption that all absolute energies are low. This is a relative sensitivity estimate for the actual mark contacts, including unequal pads and both orientations. It still requires a bound on the physical padded contact norm ||X_c||/sqrt(D), which is not inferred from a bound on the unpadded mark or from variance tending to zero. A simultaneously moving tiny D is not controlled by the tail without the stated reference admission.

## MC6. Actual relative-energy moment estimate for the modular correction

For the original X, with dX=[L,X], the full second contrast gives directly, using 4 sinh²(z/2)>=z² and >=z^4/12,

    ||dX||² <= E/b²,   ||d²X||² <=12 E/b^4.

On any finite spectral compression transfer the two commutators onto XX*: by the product rule, trace-norm of d²(XX*) is bounded by 2||dX||²+2||X||||d²X||. For any bounded R_B (in particular the actual magnetic filter),

    |Tr(XX* [L,[L,R_B]])|/D
       <= 2||R_B||/b² (r+sqrt(12 r)).                    (MC8)

Here the trace pairing can be defined by this trace-norm product and its finite compression limit; no differentiation of the spectral projection. A scalar shift of R_B cancels. For a fixed bounded magnetic perturbation B_w this is <=||B_w||/(6 b²)(r+sqrt(12 r)) in the spatial derivative, and an additional beta in the log-coupling derivative. Thus at b a_mesh->tau>0 and bounded r, the contribution of the modular correction to this actual marked-density test of the physical generator L/a_mesh vanishes for a fixed bounded weighted spatial source (e.g. a single plaquette), even with logarithmic beta. This is a local, relative, no-raw-mark-cap estimate. It does NOT bound the full derivative of the ratio or the complete extensive magnetic score. For the full original source ||B|| can grow as spatial volume. Do not multiply this estimate by the full inventory and declare a uniform limit.

For the positive full R with R<=C_beta L, the same identity before absolute values gives the weighted version, on the original padded spectral carrier:

    |Tr(XX* [L,[L,R]])|
       <=2 C_beta [||L^(1/2) dX||²
                    +||L^(1/2) X|| ||L^(1/2) d²X||],
    C_beta=1/12+c_beta/24.

All fixed-cutoff weighted sums are finite with actual positive pads; at moving mesh they are genuine absolute-energy costs. They include the unnormalized Perron energy and cannot be replaced by normalized relative energy without proving the missing cancellation. These estimates apply to this marked-density pairing, not by themselves to the full Duhamel bulk derivative in MC5. Preserve the original actual signed covariance and contact terms.

## MC7. Exact remaining physical cut

The forward edge now has the actual logarithmic tangent with two positive filters, a complete trace transport of the commutator correction, and a relative contact sensitivity controlled by the original contrast variance. The original BC5 backward edge remains TG143 TB3: prove common positive physical relative-band share, or E>=delta_G D, or direct P.408. The surviving actual signed bulk insertion S=beta B-P (spatial-only S=B), integrated with the original common two-arc signed combination, and the actual padded contact norm are not paid by the absolute form bound MC2 or by MC6–8. In particular positive R does not give a sign of its double commutator, and MC8 for a local source cannot be summed without a collective estimate. Do not introduce a mandatory modular tangent route; this is algebra of the original response already under study. No proof of actual coherent physical attenuation, common B2/L5, or source/reconstruction/group/acceptance changes. Preserve TG141 OG5's 60 historical rows and both false Clay flags.

## Verification

[Python/SymPy](../../scripts/check_ym_modular_score.py), local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 1,663 exact rational/symbolic assertions and 2,408 numerical diagnostics PASS. Executed blob b6def52c4fd89a5f9f30a81714e62524dccf9424. Exact trace/contact and double-commutator identities for arbitrary finite matrices, positive folded variance and tail estimates; numerical 48 positive finite noncommuting transfer fixtures plus four reduced SU(2) class-function Galerkin cases, equal and four unequal pad configurations, both complete derivative and ratio comparisons, positive Fourier filters and physical moment estimates. These are finite-dimensional diagnostics, not certified continuum integration or original four-dimensional Wilson data. Rendered and inspected [diagram](figures/YMModularScore.svg) blob 1087635071bbe21ff3ac851ba9a83144b0f54879. [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) noncommutative trace-contact algebra and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) scalar moment algebra source-written; no local Lean or Agda executable, no kernel verification, independent review, CI, subagents or master mutation. Update [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg165--original-coupling-bulk-to-contact-transport) and [Paper 3](../papers/live/Paper3YangMillsClayDraft.md).
