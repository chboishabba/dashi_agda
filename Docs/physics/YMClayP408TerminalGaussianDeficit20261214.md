# TG170 — terminal Gaussian pressure obstruction, including the colour-singlet projection

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/pull/1589) 428e3603d3ce6e31d03aefcf0ae41048dfc659be. Directly reuse [the physical two-period purity criterion and signed flow](YMClayTerminalPeriodicThermalMarkWeld20261207.md), [TG100 EP1](YMClayP408EndpointSwapPurity20261213.md), [TG135 pressure comparison](YMClayP408RecursivePressure20261214.md), [TG143 TB3](YMClayP408TerminalBandCut20261214.md) and the free Wick-square controls already in [P.408](YMClayTerminalFixedSmearUrsellCylinder20261208.md). Not a new compulsory route. Original physical source: Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. The Gaussian spectral calculation is standard Fourier diagonalization and Mehler's harmonic oscillator formula; the singlet projection is the standard Haar average of the symmetric Fock character. The matched-torus full reference enclosure and its explicit signed correction requirement are DASHI deductions. Credit Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood, Tristan Romanov, Ikailo John Sessford and Sanjeevan Singha Roy for the separate [finite-volume criterion preprint, v4 posted 8 December 2026](https://www.preprints.org/manuscript/202611.1282). The abstract rechecked 14 December expressly leaves the inequality above its strong-coupling threshold unresolved. No external mass-gap proof imported. Preserve earlier JMD, donor, reviewer and meta-introspector attribution under [source policy](../SourceAttributionPolicy.md).

**Result and limit.** Even the massless free transverse reference after global colour-singlet projection violates the existing sufficient two-period threshold by a fixed amount, independent of the bare coupling and physical cube size. This gives an explicit obstruction to closing that criterion by perturbative reference matching or period-linear pressure estimates alone. It is not a counterexample to the actual Wilson theory, not a necessary condition on every possible mass-gap proof, and not a proof of B2/L5. Do not open additional mandatory milestones.

![Direct terminal test and the colour-neutral reference obstruction](figures/YMTerminalGaussianDeficit.svg)

## GD1. Same spatial torus and exact transverse quadratic reference

Let the periodic spatial lattice have even side L=2T>=4, measured in lattice units, and compare temporal periods T and 2T on this SAME spatial box. Take a positive bare beta. Use the noncompact linearized quadratic reference with three independent Lie-algebra colours (the dimension of SU(2)); remove longitudinal modes by the linear gauge quotient and explicitly omit the spatial zero momentum. This removes flat directions in this reference; it is not an assumption about the original compact Wilson zero-mode measure. The remaining real transverse Fourier degrees have two polarizations per momentum per colour. Counting all k in the discrete Fourier cube counts real degrees correctly: opposite non-self-conjugate momenta supply sine and cosine coordinates, and the self-conjugate momenta are real.

For one real oscillator with k!=0 write

    ell_k^2=4 sum_i sin^2(pi k_i/L),
    epsilon_k=2 asinh(ell_k/2)>0.

The electric Gaussian convolution of variance 1/beta and the spatial half-multiplications give kernel proportional to

    exp[-beta(x-y)^2/2-beta ell_k^2(x^2+y^2)/4].

Compare with the Mehler kernel exp[-alpha((x^2+y^2) cosh epsilon-2xy)/(2 sinh epsilon)], taking alpha=beta sinh epsilon and cosh epsilon=1+ell_k^2/2. Hence successive eigenvalue ratios are exp(-epsilon_k). The common vacuum eigenvalue is irrelevant to the ratio of periods; no fractional lattice time is inserted. The same bare beta is used for both periods; it changes the coordinate scale, not epsilon. With the zero modes omitted there are finitely many spatial oscillators and the thermal trace is finite.

Write q_k=exp(-T epsilon_k). Divide the transfer by its vacuum eigenvalue to normalize the vacuum to one; this cancels from the two-period defect. Its unprojected reference satisfies exactly

    Psi_free(T)=2 log Z_free(T)-log Z_free(2T)
               =6 sum_(k!=0) log((1+q_k)/(1-q_k)).             (GD1)

The six first-shell momenta k=±e_i are distinct for L>=4. Since asinh x<=x and sin x<=x for x>=0, T epsilon_ei=L asinh(sin(pi/L))<=pi. Thus q_ei>=exp(-pi)>1/24; log((1+q)/(1-q))>=2q. The first shell alone gives Psi_free(T)>36*2/24=3, independent of beta and T. This uses only the nonzero transverse modes, not a spatial zero mode or unphysical longitudinal polarization.

For the prescribed mesh-first limit with aT tending to fixed tau>0, at fixed integer k we have T epsilon_k->pi |k|. On the principal cube |k_i|<=L/2, sin(pi |k_i|/L)>=2 |k_i|/L and asinh x>=x/sqrt(1+x^2)>=x/2 for 0<=x<=sqrt(3). Thus T epsilon_k>=|k|. The summand of GD1 is dominated by a constant times exp(-|k|) on nonzero integer vectors, a summable majorant. Extending by zero outside the principal cube permits dominated convergence. Therefore

    Psi_free(infty)=6 sum_(k in Z^3, k!=0)
                       log((1+exp(-pi|k|))/(1-exp(-pi|k|))).  (GD2)

The exact rational enclosure in GD4 gives 5.829789<Psi_free(infty)<5.829790. The scale independence is a property of this massless quadratic reference at the chosen aspect ratio, not a prediction of the original compact Wilson theory.

## GD2. Global colour-singlet projection is not a remedy

A physical neutral reference must not simply count isolated coloured particles. In the transverse free space additionally impose global SU(2) invariance acting by the adjoint SO(3) rotation on the three colours. This is a well-defined projector commuting with the free transfer; it is NOT claimed to be the full original nonlinear Gauss projection.

There are 12 real spatial/polarization modes in the first shell. In the Fock space the 78 vectors

    sum_(c=1)^3 a_(i,c)^* a_(j,c)^* Omega,  1<=i<=j<=12,

are nonzero and linearly independent (different unordered spatial-mode pairs have disjoint occupation supports). All are colour singlets of energy 2 epsilon_ei above the vacuum. Even the subset with opposite momentum and fixed common polarization gives nonzero total-momentum-zero singlets. Let Z_s denote the vacuum-normalized singlet trace at period T. The previous first-shell bound gives Z_s(T)>=1+78 exp(-2pi)>1+78/576=109/96. For every normalized excitation weight z_i in [0,1], z_i^2<=z_i; therefore

    Z_s(2T)/Z_s(T)^2 <= 1/Z_s(T)<96/109,
    Psi_s(T) >= log Z_s(T)>13/109.                             (GD3)

The last inequality uses log(1+x)>=x/(1+x). This already violates the existing sufficient threshold 1/4097, for every even L>=4, even without computing the rest of the spectrum.

For completeness the actual full projected free trace admits a positive one-dimensional character integral. With SU2 eigenangle theta in [0,pi], adjoint eigenvalues are 1, exp(2i theta), exp(-2i theta). The trace of q^number times the adjoint action on the symmetric Fock space of one colour triplet is [(1-q)(1-2q cos(2theta)+q^2)]^(-1), by the geometric sums on its three complexified eigenvectors. There are two polarizations per k. Haar projection therefore gives

    Z_s(T)=int_0^pi (2/pi) sin^2(theta)
            prod_(k!=0) [(1-q_k)(1-2q_k cos(2theta)+q_k^2)]^(-2) dtheta.
                                                                    (GD4)

All factors are positive. The product is bounded above by the unprojected trace, and the same summable exp(-|k|) bound from GD1 implies uniform convergence of the logarithm over theta in the continuum reference, hence convergence of the integral. For 2T use q_k^2 throughout. This is the full global-singlet trace on the specified reference, not a projection on a truncated set of low states.

## GD3. Positive series for a certified full singlet trace

In the continuum reference q_k=exp(-pi|k|), put x=cos^2(theta) in [0,1] and r_k=4 q_k/(1+q_k)^2. Then the integrand excluding the Haar density equals

    A prod_(k!=0)(1-r_k x)^(-2),
    A=prod_(k!=0)[(1-q_k)(1+q_k)^2]^(-2).

The Haar moments are integral x^j dHaar=Catalan_j/4^j, by the beta integral of cos^(2j) theta sin^2 theta, or the elementary recurrence from integration by parts. In a finite retained spatial momentum set define

    F(x)=prod_k(1-r_k x)^(-2)=sum_(j>=0) c_j x^j,
    c_0=1,   j c_j=sum_(l=1)^j (2 sum_k r_k^l)c_(j-l).

The coefficient recurrence follows by differentiating the product logarithm. All coefficients are nonnegative. Since q_k<1/20, r_k<1/5 and F(2) is finite for each retained set. The series remainder after order J on [0,1] is at most 2^(-J-1)F(2). These are exact positive bounds; no cancellation of nearly equal floating-point characters or heuristic angular quadrature.

Truncate the momentum cube at max norm R. The omitted shell of max norm m has 24m^2+2 integer vectors. For these q_k<20^(-m) (use exp(3)>20 and pi>3). The unprojected log trace of the omitted modes is at most (120/19) sum_(m>R)(24m^2+2)20^(-m); the two-period unprojected deficit tail is at most 18 times the same sum. Both geometric sums have closed rational enclosures. For the singlet trace the omitted vacuum is an invariant state, giving the retained trace as a lower bound; for the upper bound, in GD4 the omitted factor is pointwise bounded by its value at identity, the unprojected extra trace. Thus the complete singlet integral is no greater than the retained singlet integral times the unprojected extra trace. For the small positive upper log tail t<1, use exp(t)<=1/(1-t). Do not use a spurious equality of singlet projections on interacting factors.

The checker evaluates this at R=10,J=48, using Machin's pi identity with alternating arctangent series, rational integer square-root enclosures, alternating exp series with range reduction, positive log/atanh series with geometric tail, and outward-rounded integer interval arithmetic for positive products. It proves the exact rational bracket

    1.8142718 < Z_s(T) < 1.8142720,
    1.0003648 < Z_s(2T) < 1.0003649,
    1.1910037 < Psi_s(infty) < 1.1910038.                       (GD5)

Printed decimal diagnostic endpoints are approximately 1.1910037181691842 and 1.1910037184858435. The assertion uses the stated rational endpoints, not the printed floating-point conversion. The full singlet result remains far above 1/4097. The finite-volume lower bound GD3 does not require a limit or this tighter enclosure.

## GD4. Backward payment on the original direct terminal route

Use the existing P.408 and two-period purity owner, including its actual source and threshold admission. This calculation does not replace the marked physical TB3 alternative or strengthen the sufficient criterion into a necessary property of every gapped theory.

At any fixed same spatial torus write the exact difference of log partition functions from the specified vacuum-normalized colour-singlet reference as R_t=log Z_W(t)-log Z_s(t) for t=T,2T. Either trace may be rescaled by a common per-time factor; this changes R_t by a term linear in t and leaves the following unchanged:

    Psi_W(T)=Psi_s(T)+2 R_T-R_(2T).                            (GD6)

To satisfy the already selected sufficient bound Psi_W<=1/4097 requires

    R_(2T)-2 R_T >= Psi_s(T)-1/4097.                           (GD7)

Along the fixed physical aspect-ratio continuum reference, GD5 forces a liminf of the signed nonlinear correction at least 1.1910037-1/4097>1.19075 if that sufficient bound is actually achieved in the corresponding limit. This is not a perturbative lower bound on the Wilson correction: it is the amount the actual Wilson source would need to supply on this route. At finite cutoff GD3 already yields a uniform strictly positive required correction. Exact period-linear normalizations and disconnected bulk pressure cannot supply it. An o(1) error in the matched two-period reference would instead force the nonzero free deficit, not the selected gap threshold.

This quantifies why the existing local Gaussian pressure comparison and UV ingress do not complete the argument. No claim that R is small, large, sign-definite, or a controlled approximation to the actual compact source has been made. The full nonlinear gauge constraint, interactions and zero modes are precisely not represented by this reference. The established local Wick-square control already shows that a massless free fixed-smear decrement has no positive physical exponential; do not duplicate it or conflate that marked diagnostic with the partition-only route.

**Bidi reconciliation.** Forward: actual Wilson transfer, exact two-period swap/purity identity, local UV/reference geometry and existing TG165–169 signed response. Requirements: establish the actual nonlinear physical-scale signed interaction (GD7 if the purity route is used, otherwise the existing actual marked TB3/P.408 floor). Backward: common positive physical spectral exclusion on the same reconstructed Hamiltonian. The reference-only inference is refuted, not the physical theorem; the two routes remain alternatives. In particular no new compulsory Gaussian approximation, singlet projector or pressure correction is required on the direct marked route. No mathematical closure of B2/L5, no source/group/acceptance promotion. Preserve TG141 OG5's 60 rows and both false flags.

## Validation and implementation

[Checker](../../scripts/check_ym_terminal_gaussian_deficit.py) executed locally with OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 14,552 exact rational/integer assertions PASS; executed Git blob da8643e1772c9c2aa1427364bf2293531b2dc410. Includes rational pi and exponential bounds, shell multiplicities, exact tails, first-shell singlet lower bound, positive coefficient recurrence and both partition periods; this is not continuous Wilson integration or a numerical measurement of a Yang–Mills gap. [Rendered and inspected figure](figures/YMTerminalGaussianDeficit.svg), blob dc2eceec2ac70564a0884a266cae0cc03ac3a6b4. [Lean owner](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean) and [Agda owner](../../DASHI/Physics/YMCollectiveColumnWeld.agda) receive the elementary exact budget algebra, not a kernel proof of the analytic or continuum estimates. No Lean/Agda executables on PATH; no CI, subagents, master mutation or independent acceptance. Parent: [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg170--terminal-reference-obstruction), [Paper 3](../papers/live/Paper3YangMillsClayDraft.md), [remaining ledger](../roadmaps/YMClayTerminalRemainingLemmaLedger20261204.md).

### Subsequent initial-datum scope correction (TG171)

[Sharp fractional ascent](YMClayP408SharpFractionalAscent20261214.md) consumes the existing 8 December relaxed initial datum and gives its sharp scalar contraction basin. GD7 above concerns achieving the raw final threshold at the same T. It is not necessary to attain it at the initial T of the optional enlargement. The concrete 1/207 initial defect certificate requires signed reference correction greater than 1.18616 instead of 1.19075 at that initial scale, conditional on actually achieving that sufficient initial bound. Neither bound on the Wilson correction is established. Direct marked P.408 remains unchanged.
