# TG161 — overlapping original-law column sweeps and the common slow sector

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/pull/1589) dbf82545dca67423d51f07eb57b933e446d62c13. Continue [TG160 CW1–9](YMClayP408CollectiveColumnWeld20261214.md), [TG113](YMClayP408GeneratedColumnHessian20261214.md), [TG112](YMClayP408AllTimeColumnSoft20261213.md), [P.408 transverse.1–3](YMClayTerminalFixedSmearUrsellCylinder20261208.md) and [TG143](YMClayP408TerminalBandCut20261214.md). Physical source: Kenneth G. Wilson, *Confinement of quarks*, DOI 10.1103/PhysRevD.10.2445; Martin Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories*, DOI 10.1007/BF01614090. Classical conditional expectation, random-scan heat-bath operators, spectral theorem, Gaussian conditional integration and geometric series retain attribution; no priority claim for these general tools. New DASHI weld: the literal same-original-law application of CW4–5 to many overlapping conditional operations, a logarithmic temporal collar budget, common all-colour slow spectral representation of separated signed physical pairings, and the resulting constraint on an auxiliary relaxation route. Preserve the original donor/JMD/meta-introspector/reviewer credits and Docs/SourceAttributionPolicy.md. This is not a new mandatory gap criterion.

![Original-law sweeps and two different clocks](figures/YMOriginalColumnSweep.svg)

## OS1. Cover all links without reusing a modified action

Keep the original nonaliased finite periodic Wilson law mu_a and its all-set moment admission. For each of the three spatial directions colour the transverse conflict graph of spatial columns, connecting two whenever a spatial face contains both parallel links. Degree at most four, so five colours suffice even on odd periodic sides. Select each colour at all times. Conditional on its full raw complement, every selected column is an independent block, and each has a one-face omitted-root anchor (W=b=1 in transverse.1). Thus TG160 applies uniformly for that family. It is unnecessary for distinct colours to be nonincident with each other.

For temporal links colour the spatial base graph (degree at most six, seven colours suffice), repeating each colour at all times. Each temporal face contains two spatially neighbouring temporal links at the SAME time base, and no spatial face contains a temporal link. Thus no original face touches two selected links of such a family. Conditional on the complement their singleton laws factor, and integration of any mark depends only on its old support and the original incident plaquettes. Temporal support expands by at most one time step with complete endpoint conventions. Two time-separated marks with disjoint selected dependencies have zero conditional covariance for this family. No all-time spatial-column switch is needed here.

Use c<=22 nonempty families, partitioning all raw links. For family i, let P_i=E_mu[.|Q_i] on the SAME original history space and set P=c^(-1) sum_i P_i. This is positive self-adjoint, Markov, norm at most one, commutes with time shifts and reflection of the full periodic histories, and preserves gauge invariance. Each conditioning field is stable under these actions (temporal reflection inverts and shifts temporal links, without changing their spatial base family). Distinct P_i need not commute. For every f in L²(mu),

    <f,(I-P)f> = c^(-1) sum_i ||(I-P_i)f||².              (OS1)

This follows from orthogonal projection, not from factorization of the exterior marginal. Fixed functions of P are fixed by every P_i. At finite cutoff the positive smooth Wilson density is equivalent to finite product Haar. Hence such functions, up to null sets, are independent of each link separately, because every link is in a deleted family. The product Haar conditional projections onto individual link complements commute; their product is expectation onto constants. Thus the common fixed space is constants, also on the physical gauge-invariant subspace. This is no quantitative bound on the rest of the spectrum.

## OS2. Repeated overlapping operations with a controlled temporal collar

Let F,G be bounded original raw marks, with their complete dependencies contained in disjoint intervals on the original periodic time circle. Write d for the smaller blank-arc lattice separation, absorbing a fixed stencil margin into its definition. Set B_F=||F||_infty and B_G=||G||_infty. All support statements include complete gauge frames and forest paths. For spatial family i, TG160 CW4 at a separated placement bounds

    |<P_i f,G>-<f,G>| <= B_F B_G [exp(-K exp(-R))+64 sqrt(min(1,m_i exp(-K)))],

when ||f||_infty<=B_F and the two actual support intervals admit K nested switches. The expression is the conditional covariance in the original law. For temporal families the difference is zero when the selected dependencies are disjoint.

Take a deterministic containing interval I_j for f_j, initially f_0=F. For spatial families define L_(i,j)f_j=E[f_j|H_(i,j)] using CW5's complete local exterior window inside I_j enlarged by r steps at each end, with K_loc>=r-C and uniform fixed stencil C. For temporal families use the exact P_i f_j, which is local in the enlarged window for r>=2 (increase C if needed). Then

    f_(j+1)=c^(-1) sum_i L_(i,j) f_j

has support in I_(j+1), is bounded by B_F, and has the same original mean as F. For m=max_i m_i and uniform R from W=b=1, CW5 gives

    ||P f_j-f_(j+1)||_1 <= B_F L_r,
    L_r=2m[exp(-(r-C) exp(-R))+exp(-(r-C))].

As P is an L1 contraction, induction yields ||P^k F-f_k||_1<=k B_F L_r. For k r<=d/2, every current interval is separated from G by both original blank arcs of length at least d/2. Use CW4 on f_j (not on the unlocalized P^j F) at each step with K>=floor(d/2)-C. Write

    A_d=exp(-K exp(-R))+64 sqrt(min(1,m exp(-K))).

The one-sided telescope gives |<f_k,G>-<F,G>|<=k B_F B_G(A_d+L_r). Replacing the final localized mark by the exact P^k F costs only the stated L1 error. Therefore

    |<P^k F,G>-<F,G>| <= k B_F B_G(A_d+2L_r).             (OS2)

All operations refer to mu_a itself. No repeated application of original Wilson switching to a generated action, no factor multiplying the mark norms at each step, and no assumption of uniform operator contraction on unbounded marks. The estimate grows linearly in the number of projection steps, not exponentially. If d a is bounded below by a positive physical distance, m and both B's are polynomially bounded mesh-first, choose r=ceil(C_L log(1/a)) with C_L sufficiently large for any specified power L. For k=2n with n=floor(d/(4r)), the bound is O(a^L), with constants at fixed physical calendar. In particular n is of order 1/(a log(1/a)) at fixed physical gap (where d is also of order 1/a). This improves a single sweep to a diverging number of arbitrary overlapping original-law average updates. For the variable-width forest setting one must keep R(a) and choose a larger collar; this conclusion uses fixed width and congestion. No uniformity in the subsequent late limit is inferred.

## OS3. Common all-colour slow subspace, without a physical transfer replacement

P commutes with the actual history shift U and reflection, but is NOT the physical positive transfer K. Let R_epsilon=1_[1-epsilon,1](P) on the original history Hilbert space, 0<epsilon<1, and f^slow=R_epsilon P^n f. Spectral calculus and self-adjointness give

    <f^slow,g^slow>=<P^(2n) R_epsilon f,g>,
    |<P^(2n)(I-R_epsilon) f,g>| <= (1-epsilon)^(2n)||f||_2||g||_2.

Use OS2 for 2n operations. On the same separated placement,

    |<F,G>-<F^slow,G^slow>|
       <= 2n B_F B_G(A_d+2L_r) + (1-epsilon)^(2n)||F||_2||G||_2.  (OS3)

The slow vectors obey the actual simultaneous relative conditional budget

    sum_i ||(I-P_i)F^slow||² <= c epsilon ||F^slow||².     (OS4)

In addition, without any hard spectral projection,

    sum_i ||(I-P_i)P^n F||² <= c ||F||²/(2n+1).

Indeed for 0<=x<=1, (2n+1)(1-x)x^(2n)<=1-x^(2n+1)<=1 by the finite geometric sum. These are original probability-space norm bounds, NOT physical reflected norm bounds. Taking epsilon=L' log(1/a)/(2n) for sufficiently large L' makes the tail in OS3 algebraically small to any requested fixed order; epsilon=O(a log²(1/a)). If the original complete marks have means, retain them exactly or center them first. The common slow subspace includes the constant; centered marks remain centered.

Apply OS3 simultaneously to the five actual separated BC5 placements in TG160 CW8 (choose the minimum positive blank and common n,epsilon). Since time shift commutes with P and R, the same F^slow represents the slice mark on every translated placement. Each pair error is at most e; D and E differ from their corresponding full signed slow-history combinations by at most 4e and 16e. The same statement applies entrywise to the original CW6 reflected mixed-row Gram, with the literal reflected adjoints and common n,epsilon, including complete signed mark sums. Reflection commutes with the update and spectral filter. The exact filtered marks are generally nonlocal on the whole history, so no independent reflection positivity of them is claimed. The localized f_j have controlled windows; do not conflate them with the exact spectral representatives. All comparisons are to original positive physical D,E. On a fixed-j mesh-first witness with nonzero admitted compact-band contribution, errors vanish before the late limit. For a simultaneously moving D the absolute error alone is not sufficient. OS4 gives no bound relative to physical D. It says that the surviving calibrated separated response can be carried in a common sector almost invariant under ALL original conditional families, rather than just one selected exterior. A uniform actual signed physical margin is not inferred.

## OS4. Actual constraint on the auxiliary gap; positive-mass comparator

For centered F,G with a separated covariance of magnitude >=d0>0 after mesh-first normalization and polynomial caps, choose n,r so the first error in OS3 is <=d0/2 (no spectral cutoff required). If g_a=1-||P|| on the centered history space, then

    d0/2 <= (1-g_a)^(2n) B_F B_G,
    g_a <= log(2B_F B_G/d0)/(2n).                        (OS5)

Use -log(1-g)>=g. Thus on such a fixed separated noncollapse calendar g_a=O(a log²(1/a)), or O(a log(1/a)) for bounded relative norm/correlation ratio. This is an upper bound on the actual auxiliary relaxation gap, not an upper bound on the physical mass. It excludes trying to pay the separated physical problem by uniform rapid auxiliary mixing: the same argument would erase nonzero separated massive correlations as well as any massless ones.

An exact Gaussian control makes the distinct clocks explicit. On a periodic even spatial torus in spatial dimension d_s, use real Gaussian field precision L_t+L_x+(am)^2, m>0, L the usual nearest-neighbour positive lattice Laplacians. Given the other spatial parity, the whole-time columns of one parity are conditionally independent with column precision L_t+2d_s+(am)^2. The conditional mean solves this exact linear equation with sum of its spatial neighbours as forcing. For temporal lattice Fourier frequency theta and spatial momentum k, the two parity linear readouts are transformed by the average of the two conditional projections as the two-by-two matrix

    (1/2) [[1,gamma],[gamma,1]],
    gamma=2 sum_j cos(k_j)/(2d_s+(am)^2+4 sin²(theta/2)).

The parity amplitudes use the full lattice Fourier phase at their actual positions (or the equivalent two-sublattice folded chart); choose the branch near k=0 for the following statement. At zero momentum and temporal frequency, its symmetric eigenmode has loss

    1-lambda_sweep = (am)^2/[2(2d_s+(am)^2)] = O(a²).

Yet the original positive Gaussian transfer has zero-spatial-momentum energy E_a=2 asinh(am/2)/a -> m>0: the decaying root of the original scalar time recurrence satisfies 2 cosh(aE_a)=2+(am)^2. More generally at k=ap, theta=a omega, a^(-2)(1-lambda_sweep) tends to (m²+|p|²+omega²)/(4d_s). In particular finite physical modes of a genuinely massive field are slow for the unrescaled auxiliary sweep. This is an analytical comparator, not Wilson data or a transfer of Gaussian mass to compact Yang–Mills. The full Gaussian model is not assumed to have bounded raw marks; the comparator is an independent exact operator calculation, not an invocation of OS2.

## OS5. Controlling remaining physical payment

The new common slow subspace and OS5 locate the residual collective interaction without a repeated-decimation assumption. They rule out paying the physical gap by fast unrescaled original-law sweep convergence. They do NOT rule out controlling the original physical signed midpoint or directly proving P.408. Keep TG143/TG159's target of a common positive relative compact-band share or E>=delta_G D on the actual calibrated late witnesses, with low/mixed absolute energies, both pads and signed mixed rows intact. Do not introduce a separate mandatory auxiliary gap or a Gaussian closure premise. The local conditional operations do not discriminate between physical finite-mass and massless coherent modes. The next substantive calculation is still the actual Wilson coherent signed propagation at physical scale on that common surviving sector, or a direct sufficient P.408 producer. Source/reconstruction/group/acceptance rows of TG141 and TG143 remain at their exact previous scopes. Both Clay flags false.

## Verification

[Checker](../../scripts/check_ym_original_column_sweep.py) local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s: 21,798 exact rational/symbolic assertions PASS, executed Git blob b2372ae84b7aedaa632dbdbc685ceaac6fc19164. Twelve positive full-support 16-state laws with overlapping conditional families; reversibility, projections, common residual budget, power smoothing, two-sided pairing and fixed-space connectivity; 784 collar inventories and exact scalar/geometric tests; 96 massive Gaussian rational parity matrices and symbolic rescaled limits. TG160 checker independently rerun: 7,502 exact assertions PASS, matching prior blob 01fa242da496bc4ff80e3b9356d65111b1d9881d. Initial larger test completed its assertions but exceeded the command budget; final optimized run completed successfully. Rendered and inspected SVG (illustrative sampled curves). Extend [Lean](../../Artifacts/ym-terminal-frontier/YMCollectiveColumnWeld.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) with scalar power/collar algebra; analytical operator and Wilson premises are not kernel claims. No Agda/Lean executable on local PATH, no continuous Wilson integration, CI, independent review, subagents or master mutation. See [roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg161--original-law-sweeps-and-common-slow-sector) and [Paper 3](../papers/live/Paper3YangMillsClayDraft.md).
