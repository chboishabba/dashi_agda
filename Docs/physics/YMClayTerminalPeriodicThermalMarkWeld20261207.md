# P.29 — fixed-reference thermal spectral exclusion and same-period four-word weld

7 December 2026. Johl Brown / DASHI; separate JMD/meta-introspector provenance retained. Entry #1557 9716c087; #1536 4a6e4cca, #1444 9e51dfa5, #1559 f735e506, #1291 e637a9a2, #1567 23f1febc metadata checked. Actual master physical-cube CMP116 and OpenAI source max-cut notes, #1444 physical cube note, #1536 R445 two-mark W3 cut, #1557 P.15–18, P.24–28, uniform marked UV, weighted Perron, generated physical endpoint and §56–57 reopened. Targeted audit, not exhaustive proof replay. The goal is the same selected H and P.45, not completion of every sufficient route.

## P.107–108: actual same-period four-word bound
Use the P.18 original normalized positive physical transfer P, doubled S=P tensor P, Z=Tr S^L=Z_P(L)^2, original complex marked kernel A of length f, D=A tensor P^f-P^f tensor A. On an admitted even period L=2f+r+t, r is the fixed positive reference blank arc, t its complement. At large physical period set v=t-L/2=L/2-2f-r>0. Set Y=S^(v/2) D S^(r/2), M=YY*, B=D S^r D*. Then
    R=Tr M²/Z=Tr(B S^v B S^v)/Z.
The products have four marks of length f, two short gaps r, two gaps v, total 4f+2r+2v=L. At any admitted fixed short gap d with 0<d<=v,
    Tr(B S^v B S^v)<=Tr(B S^d B S^(2v-d)).
In the positive transfer eigenbasis the coefficients are |B_ij|², symmetric in i,j. Pair the two exponents, apply arithmetic/geometric mean; zero eigenvalues vanish on strictly positive arcs. Finite-cutoff bounded marked kernels and positive trace powers justify HS products. The upper trace is on the SAME period, with four separated intervals in a fixed physical window followed by a long blank arc. Expand D and D*: at most 16 signed terms, products of original normalized separated word moments in independent copies. Retain the actual reflection, adjoint, smear and placements; unmarked slots carry P^f. The reviewed donor's separated moment convergence in the prescribed mesh-first, period-next order bounds this finite expression for each admitted fixed smear with mutually separated supports. Thus limsup_period limsup_mesh R<infinity, conditional only on that already-used source moment/placement identification. No assertion of raw Euclidean short-slab L² or overlapping point moments. Take the width limit only after band exclusion for fixed smears, using P.18 fixed-moment convergence.

## P.109–110: fixed-reference long-arc thermal projection
For any spectral projection Q of S, w_Q=Tr(Q S^L)/Z. The actual P.18 positive marked mass restricted to long-arc index i in Q is
    C_Q(r)=sum_(i in Q,j) |D_ij|² lambda_i^t lambda_j^r/(2Z)
          =Tr(Q S^(L/2) M)/(2Z).
HS Cauchy-Schwarz and Q²=Q, QS=SQ give
    4 C_Q(r)²<=w_Q R.
For positive eigenvalues let e_i=-log(lambda_i)/a, h actual physical separation increment, x=exp[-h(e_j-e_i)]. For a nonnegative bump phi supported in [exp(-h m),exp(-h delta)] with 0<delta<=m, Q_(delta,m) consists of initial indices i for which some j has delta<=e_j-e_i<=m. With actual mesh rounding use slightly enlarged fixed energy interval. Positivity and 0<=1-x<=1 imply
    integral phi(x)(1-x) dmu_(a,p,b) <= ||phi||_infty sqrt(w_Q R)/2.
Hence vanishing thermal occupation of the bad initial set suffices for direct P.45 at fixed reference; no growing-separation exp(m p) amplification, exact stationary/periodic continuum identification, or separate short-slab norm. The condition may overcount unmarked transitions; direct marked P.45 remains an alternative, not a compulsory new prerequisite.

## P.111: grouped near-vacua and actual thermal tail
Suppose the physical one-transfer energies on actual spatial boxes lie in [0,epsilon_(a,p)] union [M_G,infinity), M_G>0 uniform, epsilon tending to zero in the admitted order. Doubled energies lie in [0,2epsilon] or [M_G,infinity). If 2epsilon<delta and m<M_G-2epsilon, every transition in [delta,m] starts in the high long-arc sector (both low cannot cost delta, low to high costs too much). High initial indices then belong to the product union of the two one-copy high sets, of weight <=2 T_P, where T_P=Tr(1_(E>=M_G) P^L)/Z_P(L). With aligned n=alpha L, 0<alpha<1,
    T_P<=exp[-M_G(L-n)a] Z_P(n)/Z_P(L).
This follows termwise, keeping actual multiplicities. At p=La, limsup_period p^-1 limsup_mesh log[Z_P(n)/Z_P(L)]<(1-alpha)M_G suffices, or directly T_P->0. The shorter trace is on the same spatial box and transfer, not an asserted selected shorter-period continuum limit. P.110 then excludes every compact bump in (0,M_G) and P.18/P.3 yield the same selected gap. Allows near-vacuum clusters and high-high small differences. No finite-volume unique-phase assertion. No strict interacting spectral split or count proved here.

## P.112: actual all-group temporal anchor heat trace
At s=0, the normalized one-link density k_beta has sup k_beta<=C beta^(dim G/2) by the same quadratic-action/Haar lower partition bound as §25. Thus Tr C_beta²=||C_beta||_HS²=int k_beta²<=C beta^(dim G/2). With the existing r_*=1-c_G/beta centered edge and positive spectrum including multiplicities,
    Tr C_beta^n-1<=r_*^(n-2) Tr C_beta², n>=2.
The normalized temporal transfer is the product; restriction to the commuting gauge-invariant projection containing the constant cannot increase its trace. Therefore
    0<=log Z_P(n)<=C N_link beta^(dim G/2) exp[-c_G(n-2)/beta].
At fixed physical spatial box N_link=O((p/a)^3), beta=O(log(1/a)), n a>=alpha p>0, the bound tends to zero. This pays actual temporal anchor normalized state count as well as edge. It is not isotropic continuation. Scaling bare energies uniformly down by O(a beta) can retain a positive physical edge while microscopic multiplicity makes the fixed-period trace diverge; physical state count cannot be replaced by bare link count.

## P.113: exact common vacuum-subtracted source on the actual path
At arbitrary spatial coupling s, K_s=exp(s B_sp/2) C exp(s B_sp/2), B_sp the original sum of centered spatial plaquette multiplication operators, P_s=K_s/lambda0(s). K_s'=(B_sp K_s+K_s B_sp)/2. Differentiate the finite-cutoff normalized trace, using cyclicity and Perron eigenvalue response:
    d_s log Z_P(n)=n[Tr(P_s^n B_sp)/Z_P(n)-<psi0,B_sp psi0>].
Every differentiable excited log-ratio branch similarly has derivative <psi_exc,B_sp psi_exc>-<psi0,B_sp psi0>, with full cluster compression at crossings (§24–25). For log[Z_P(n)/Z_P(L)] subtract the corresponding L-weighted response. This is the exact original thermal one-slice vs Perron-state source difference, not the extensive uncentered norm. P.112 pays its initial ratio; sufficient remaining drift budget is integrated upper bound kappa p+o(p) with kappa<(1-alpha)M_G along the entire actual path. §56–57, F19 and P.26 own the actual signed generated score, not a proven uniform drift bound. The stationary route still needs the actual physical split or directly thermally typical relative-band separation. Do not infer either from fixed-order jets.

## Negative control and whole-programme route policy
A finite spectral comparator has eigenvalues 1, 1/2, 3/8 with 2^L copies of each excited value, fixed unit-time gap log 2. Bounded mark swaps paired high levels, A=P^(f/2) B_mark P^(f/2). At fixed f,r the one-copy normalized spectral mass at ratio 3/4 is (3/4)^(f+r)/(2+(3/4)^L), nonvanishing despite the larger absolute gap. Four-mark norm bounded. This is not a Wilson model; it refutes inference of periodic soft-band exclusion solely from an absolute gap and bounded marks without thermal count.
B0: actual selected family/action/clock/dense words; A/C reviewed scope retained; independent native/OPE replay separate. B1/B2: actual strict IR producer on P.24–26 retained generated separator, signed score and full relative gauge cycles, neutral and exceptional sectors; or P.23 low-band visibility/window, or §25/P.28 excitation transport. Do not add compulsory bare perturbative series. B4: direct P.45 remains canonical. P.107–111 supply fixed-reference thermal transport if the split/count route succeeds. Neither short-slab Euclidean norm nor stationary-state order exchange is required on THIS route. P.66 BP route still needs its own norm/mark premise if used. B5: independent continuous proof review and exact-head formal replay. Stop alternative expansion when one actual terminal is proved.
Prior art: standard HS Cauchy-Schwarz, transfer positivity, reflection, Haar/Peter-Weyl and heat traces; original Wilson/Luscher/Balaban, DASHI P.18 signed replica and P.29 fixed-reference source weld; Johl Brown research direction, separate JMD provenance. Bhattacharjee et al., v3 posted 26 Nov 2026, doi:10.20944/preprints202611.1282.v3, release/abstract inspected: uniform fixed physical box thermal pressure remains a hypothesis, fixed-size exact check not uniform theorem. No external conditional theorem imported. Clay official still unsolved.

Local execution of Python exact finite controls: 15306 PASS, local blob b023cc0d32b46730bf2b6fe9d6df5de34e491474. Connector returned different blob identifiers on publication attempts. Script candidate published from UTF-8 submission; exact local/remote byte equivalence not verified, and remote replay remains pending. No continuous Wilson integration, kernel or independent analytical acceptance. No Agda/Lean executable locally, no CI/merge/master mutation. Both Clay flags false.


P.30 receipt repair (7 December): original P.29 local file recovered, replayed with 15306 exact assertions PASS and hash-object b023cc0d32b46730bf2b6fe9d6df5de34e491474. Re-uploaded exact original bytes via base64; connector now reports identical Git blob. This supersedes earlier publication mismatch; no new continuous or formal kernel acceptance.


## 8 December 2026 — full-rank physical slab crossing calculation and its exact thermal bound (sole B)

Entry #1557 73073082, preserving concurrent P.402 shared-character gluing and literal full-slice rank obstruction, and the reverse-solved roadmap 423a5270. Johl Brown / DASHI source-specific synthesis, ChatGPT-assisted; Wilson/Lüscher, positive-kernel Perron theory, Birkhoff–Hopf projective contraction, elementary total variation and trace theory retain prior attribution; separate JMD/meta-introspector, donor/reviewer provenance. Reuse SlabSameHCurvature §§2–4 original K, master BalabanClayUniformPerronContractionExact (finite/uniform diameter distinction) and P.29 same-period thermal/mark transport; not another independent terminal or a replacement for the local physical crossing rows. This is a calculation of the entire compact slab at finite cutoff, not a claim of continuum crossover.

### 1. Full slab before absolute bounds

At finite spatial torus/cutoff use the actual Slab §2 kernel K(x,y)=M(x)M(y) times the original temporal-link Haar integral, with all spatial half-actions, all temporal plaquettes and the full gauge projection. No rank-one character compression, no bare effective coarse action. For b original time cells write K_b=K^b, integrating every interior spatial slice with the actual compact Haar measure and all temporal links. Define the full crossed-partition ratio

    D_b = sup_(x,x',y,y') log[K_b(x,y)K_b(x',y')/(K_b(x,y')K_b(x',y))].

All four terms are COMPLETE slab partition functions. In particular arbitrary one-boundary normalization factors cancel, including the Perron factors and spatial endpoint half-actions. D_b>=0, finite at every fixed cutoff/volume by strict positivity and continuity. This is an exact diagnostic of the full finite-volume slab, not the sum of microscopic signed row absolute values. It concerns full boundary states, not the thin observer. It can be much stronger than needed when spatial volume grows.

For probability rows p,q whose likelihood p/q lies in [l,u] with u/l<=R, l<=1<=u, convexity of the positive part gives TV(p,q)<= (u-1)(1-l)/(u-l). Maximizing at l=1/sqrt(R), u=sqrt(R) gives TV<= (sqrt(R)-1)/(sqrt(R)+1). The degenerate R=1 case has identical rows. Thus every positive terminal weighting H(y) of K_b gives normalized rows with TV diameter <=tanh(D_b/4), uniformly over the terminal weighting. For the exact stationary physical Markov operator P=K h/(lambda0 h) of Slab §2, its b-step rows obey the same bound. Every nonconstant nonzero eigenfunction is continuous by the continuous kernel and the positive continuous h. Oscillation contraction for real eigenfunctions therefore proves

    ||P^b restricted to 1^perp||_2 <= tanh(D_b/4).

Use compact selfadjointness; no finite set of source probes or assumed absence of neutral sectors. This bound applies to the full positive finite-volume physical operator.

### 2. Exact thermal count from the same assembled slab

Let pi=h² dm as in Slab §2 and p_b(x,y)=K_b(x,y)/(lambda0^b h(x)h(y)) be the density of P^b relative to pi. It is symmetric and bistochastic. Fix x,x'. The ratio p_b(x,y)/p_b(x',y) varies by a factor at most exp(D_b) in y and has mean one with respect to the probability p_b(x',y)pi(dy). Hence its entire range lies in [exp(-D_b),exp(D_b)]. Integrating x' with pi gives

    exp(-D_b)<=p_b(x,y)<=exp(D_b).

In particular for b>=2 the exact positive trace satisfies
    1<=Tr P^b=int p_b(x,x) pi(dx)<=exp(D_b).

The diagonal trace formula follows by splitting b into two positive integer powers and using their HS kernels, with the original finite-cutoff positivity and trace-class powers of Slab §2. Thus the fully integrated slab comparison controls BOTH the edge and the actual normalized thermal multiplicity, without a separate number-of-links prefactor. At finite cutoff the original periodic partition ratio after vacuum normalization is exactly this trace. If an actual uniform bound D_b<=D_*<infinity at b a->ell held across the relevant spatial volumes and cutoffs, then q=tanh(D_*/4)<1, the physical finite-volume edge is >=-log(q)/(ba), and for n>=b>=2
    Tr P^n-1 <= q^floor((n-b)/b) (exp(D_*)-1).
The zero q case is rank-one, or use a positive overbound. This would supply P.111's edge/count ingredients on the same operator, with the actual P.107–110 separated mark receiver retained. Do not infer this from the finite-cutoff statement or require a whole-volume D_* as an additional necessary terminal: even spatially independent nontrivial cells can have an extensive global log cross ratio while a local influence margin and physical gap remain uniform. The existing local physical-cell rows of Slab §3 are weaker and remain preferable for growing spatial volumes.

### 3. Actual bare-action bound and why it cannot pay the crossover

For the ORIGINAL one-cell isotropic Wilson kernel, let E_s be the number of positive spatial bonds. Each temporal deficit is in [0,2], so
    exp(-2 beta E_s) <= K(x,y)/(M(x)M(y)) <= 1.
The four-factor cross ratio cancels M exactly; hence D_1<=4 beta E_s, including arbitrary rough boundary and the full Haar integral. For positive f,g, interpolate f_t=g exp(t log(f/g)). The derivative of log Kf_t(x) minus log Kf_t(x') is the difference of the averages of log(f/g) under the two normalized rows with terminal weight f_t. By section 1 it has absolute value at most tanh(D_1/4) osc log(f/g). Integrate t from 0 to 1 and take sup over x,x'. This proves the Birkhoff–Hopf oscillation contraction on this actual compact kernel. Apply to the positive columns of K^{b-1}, with the base case D_1, to obtain

    D_b <= D_1 tanh(D_1/4)^(b-1)
        <= 4 beta E_s tanh(beta E_s)^(b-1).

This is a nonperturbative whole-slab finite-cutoff bound, not a microscopic cluster expansion or a substitute for the collective fixed-physical-scale computation. On a fixed physical spatial torus E_s grows as a^-3, b as a^-1, beta as log(1/a). The explicit upper bound then diverges: tanh(beta E_s)^(b-1) tends to one. In particular this crude estimate cannot certify any common physical q<1; it gives no lower bound on the true D_b and is NOT evidence of masslessness. A common finite-volume contraction without a cutoff-uniform physical margin is insufficient. Even if a volume-uniform local bound is obtained instead, the selected mesh-first/period-next marked receiver and actual F_j signed forcing must remain intact; do not infer the stronger absolute multiscale sum just from an endpoint gap. No reverse propagation claimed before the actual physical-scale estimate.

External source verified in actual November 4 BBLR v7 PDF, title page and Thm161/164, pp.85–86, https://hexagonmath.org/pdf/2610.00341v7: coarsest thin straight-path SU2 estimates on restricted tori, not uniform full-tuning averaged cube estimate. Existing P.96–97 prove why thin reference erasure cannot supply physical marked information. The proposed fixed-scale-first execution still needs the actual nonperturbative coherent compact interaction, not another local extraction or a global diameter hypothesis. Sole P0 unchanged, guarded P.410 full signed initial/forcing cylinder or P.408 direct full fixed-smear decrement. Both Clay flags false.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_full_slab_crossing.py: 15840 exact Fraction assertions PASS, executed blob e34a94a433e2cc733864ce9cfb83c90ee83e2b05. Controls positive PSD finite reversible kernels with nonuniform stationary law, arbitrary terminal weights, sharp odds/TV inequality, composed kernel ratios, normalized density/trace and minorization. They do not test continuous Wilson Haar integration, a physical coupling crossover, uniform analytic rates or formal kernel acceptance. No CI/master mutation/merge.


## 8 December 2026 — v4 finite-volume datum as the actual full-rank signed swap/Gram defect

Entry #1557 504917216a12a8e28d4d82d6f4f00766b03288bb; preserve P.402 overlap gluing and preceding full-slab result. External source: Deep Bhattacharjee, Ushashi Bhattacharya, James Montgomery Lockwood, Tristan Romanov, Ikailo John Sessford, Sanjeevan Singha Roy, *Proof of the Yang–Mills Mass Gap from a Finite-Volume Bound*, Preprints.org v4, posted 8 Dec 2026, DOI 10.20944/preprints202611.1282.v4; actual user-supplied 448-page PDF SHA256 b60c816205aee28bc7467d705bfa51c09f5e10b3024e265d1c151a524c998e97, unrefereed. Read introduction, status table, Lemma 35, Theorems 12, 14, 15, Definition 19, Theorem 52, Definition 24 and Proposition 121; not an independent line-by-line review of all 448 pages. Source claims M°: psi_T <=1/4097 for datum spatial side 2T and time T,2T, then B°: X(T)<=1/8192, physical ascent and common continuum rate log(63/32)/t0 given actual selected smear limit (Theorem 15 / Wlim; Theorem 14 / W). The reported strong-coupling bound through beta_W=0.3626 does NOT cover beta_W(a)->infinity. Theorem 52 pressure ladder is conditional, with X(T;beta)<=X(T/2;R(beta)) and one-loop bound beta_N<=c1 log N+C, c1=11/(3 pi²) in their SU2 convention; a positive log-log correction needs further running control. Proposition 121 disproves the local criterion's hypothesis from beta_W=1.205 (in its stated parameter domain), not the actual finite-volume datum. The passage from zeros to the gap is stated for every compact simple group; the SU2 weak-coupling producer is still open. Do not conflate their beta_W=4 beta (their beta) with the specialist's action coefficient without matching represented trace normalizations. Do not assume exact coarse action is a bare Wilson action. For the same selected physical source, finite-volume purity is one potential way of paying B, NOT a second mandatory terminal and NOT automatically a proof of the stronger absolute sum of P.410's forcing. Johl Brown / DASHI, ChatGPT-assisted; prior BBLRSS finite-volume theorem, Wilson/Lüscher transfer, standard Hilbert–Schmidt/Gram/Cauchy–Binet/exterior powers and Hellinger affinity retain attribution, separate JMD/meta-introspector/donor/reviewer provenance.

### 1. Complete signed gluing on the original datum tori

Take the existing positive symmetric original compact Wilson transfer K on spatial side 2T, with full gauge projection, and its exact boundary measure dm. Let T be even, as on the v4 dyadic ladder, T>=4; use the SAME K on the two tori. The exact two partition functions are Z_1=Tr K^T and Z_2=Tr K^(2T), with Haar normalized as in the original source. Any common per-time-cell scalar factor cancels from the ratio. The nonzero trace of the gauge-projected kernel on full link representatives equals the physical trace; do not count removed gauge directions. Set H=K^(T/2), A=K^T=H H*, so H is the positive-entry real symmetric half-slab kernel from the literal interior integration. At finite cutoff these kernels are continuous on the compact link boundary, strictly positive at the admitted finite real coupling, and the relevant powers trace class (HS composition). No Perron eigenfunction calculation or pointwise supremum over full boundary configurations is required.

For x,y two full boundary configurations, define the exact normalized half-slab Gram overlap
    r(x,y)=A(x,y)/sqrt(A(x,x)A(y,y)),     0<=r<=1.
The actual one-slice thermal marginal of the shorter torus is pi_T(dx)=A(x,x) dm(x)/Z_1. On TWO independent shorter tori, pi_T⊗pi_T is the actual two-boundary marginal. Swap gluing of their full intermediate configurations gives
    e^(-psi_T)=Z_2/Z_1²=E_(pi_T tensor pi_T) r(x,y)².
Hence, with delta_T=1-e^(-psi_T),
    delta_T=E_(pi_T tensor pi_T)[1-r²]
           = [int (H(x,z)H(y,w)-H(x,w)H(y,z))² dm(x)dm(y)dm(z)dm(w)]/(2 Z_1²).   (v4.W1)
The last equality is the exact integrated Gram determinant: integrate z,w and expand the square. The two positive diagonal products give 2 A(x,x)A(y,y), and the two crossed products give -2 A(x,y)². Equivalently the unnormalized defect is 2 Tr of the restriction of A tensor A to the exchange-odd sector of SlabSameH §23. In particular the entire all-channel purity defect is represented by the squared SIGNED difference of the two complete half-slab amplitudes, before taking a norm. This retains neutral modes, windings and high interface rank, rather than summing absolute microscopic path costs. The same full original gauge law and its two-copy normalization are retained. An exact source-preserving 369 reindexing or triangular Haar chart can be applied to the four boundary integrals; retain all residuals and Jacobians. No independent Hyperfabric measure, phase projection or truncated spectrum.

The exact v4 threshold is delta_T<=1-exp(-1/4097); a convenient RATIONAL sufficient budget is delta_T<=1/4098, since -log(1-delta)<=delta/(1-delta)<=1/4097. This is an integrated average on the actual thermal law, weaker than the preceding full-slab uniform cross-ratio bound. The fact that every finite strictly positive kernel has some overlap is not a uniform estimate on this average along the tuning.

### 2. Whole-rank reverse solve into actual residual midpoint affinity

Given the endpoint x of the shorter periodic torus, its exact conditional opposite midpoint law has density
    p_x(z)=H(x,z)²/A(x,x)
relative to dm. This follows from splitting the shorter torus into two half-slabs with the same original boundary convention. Positivity of H gives
    r(x,y)=int sqrt(p_x(z)p_y(z)) dm(z).
Use squared Hellinger distance with convention h²(p,q)=1-int sqrt(pq). Then
    E h²(p_x,p_y) <= delta_T <= 2 E h²(p_x,p_y).
In particular E_(pi_T tensor pi_T) h²(p_x,p_y)<=1/8196 suffices for M°. No assumption about uniformity over rough boundary data, rank-one interface, or conditional independence of physical variables. The averaged conditional midpoint laws are original interacting objects, not Gaussian Schur references. The complete conditional response of the high-rank interface is encoded in this one scalar defect.

Here is the exact multiscale/residual computation for it. Use a finite ordered coordinate block splitting of the actual midpoint chart, including its final residual so that the combined map is bijective on the original source. One can use the exact original link groups and Haar product, or any exact coarse/fine chart with its actual disintegrations and Jacobian. Let p_x^(j),p_y^(j) denote normalized marginal densities of the first j coordinate blocks and p_x(dz_(j+1)|z_<=j) the actual regular conditional kernels. Let A_j be the affinity of the two j-block marginals, A_0=1. With a common dominating reference and its disintegration, exact integration of the next block gives
    A_j-A_(j+1)
      = int sqrt(p_x^(j)(v) p_y^(j)(v))
                   h²(p_x(.|v),p_y(.|v)) dm_j(v) >=0.
This is also valid for general measurable standard Borel coordinates using marginal sum dominating measures and the corresponding conditional common dominating kernel. Zero-affinity prefixes contribute zero. At the final depth M, A_M=r(x,y). Consequently
    E_(pi_T tensor pi_T) h²(p_x,p_y)
      = sum_(j=0)^(M-1) E_(pi_T tensor pi_T) int sqrt(p_x^(j)p_y^(j))
                          h²(p_x(.|v),p_y(.|v)) dm_j(v).          (v4.W2)
No separate covariance estimate on each bare character, no arbitrary choice of midpoint conditional law, and no need to bound the absolute signs of individual crossing rows: H and its marginals are fully resummed by the existing exact overlap/convolution and compact integration machinery before the affinity. The formula is a sum of actual nonnegative losses for an exact coordinate filtration. The size of each term depends on the chosen splitting, the total does not. The geometric mean prefix weight is essential; replacing it by an independent or unweighted marginal changes the quantity. For any coarse projection the omitted residual deficit is precisely the sum of the remaining terms, so observed coarse purity alone cannot certify original purity.

This gives a concrete fixed-physical-scale producer calculation aligned with the reverse-solved plan and v4 Theorem 15. Work at T a<=t0 along the SAME continuum tuning, with all scales/periods and source identifications as v4 requires. To close it one must establish a sufficiently small uniform value of (v4.W1), or (v4.W2) as a sufficient computation, on the actual law. In particular the existing short-relative/fibre Gaussian coercivity, log-beta nonlinear collar, finite positive matrix or pressure-density bound does not prove that the two distant-pinned full midpoint conditionals approach each other. The flat massless reference still has a collective soft sector; retain it as negative control. The two-torus purity datum, if actually paid and welded to the same continuum family, yields direct P.408 common spectral/decrement rate via v4's conditional theorem (after the requisite proof and source verification); it does not alone supply absolute scale-by-scale P.410 forcing. We have not proved either the uniform datum or that stronger budget. No independent new terminal and no flags promoted.

Local execution OPENBLAS_NUM_THREADS=1 timeout 90s python /tmp/ym-v4/check_ym_thermal_swap_purity.py: 1751 exact Fraction assertions PASS, 13600 floating Hellinger-prefix controls PASS (not exact square-root/interval checks). Executed git blob 1c5926dccfbd5c1668d388b26f048ea6bb8a686a matches committed checker 853e62a1482efc5552f5bfd09202495a0e91b4c7. Controls positive finite Gram kernels (not claimed Wilson integrals), determinant identity, average purity, scalar normalization, rational threshold, and numerical prefix telescoping. No actual continuous Wilson integration, no independent analytical review of v4 or this proof, Agda/Lean kernel, CI, master edit or merge. Both Clay flags false.


## 8 December 2026 — v4 actual two-slice information bound and joint refinement

Entry #1557 2f85f6c5. Preserve concurrent v4.W1–W2 and their Hellinger prefix proof, without duplicating the determinant extraction. Same notation: B=H=K^(T/2), C=A=B², Z=Z_1; actual J(dx,dz)=B(x,z)^2 dm(x)dm(z)/Z, with both marginals pi=pi_T. Johl Brown/DASHI, ChatGPT-assisted; v4 authors and prior-art attribution in preceding section retained. Reopened actual v4 Lemma 35, Theorems 11–15, 43, 52–54, Lemma 95; new result below is the distinct actual joint information/conditional refinement bound, not a second mandatory terminal.

### 2. A distinct quantitative bound by the actual normalized joint information

Set nu=pi tensor pi and r=dJ/dnu. Let I=KL(J||nu) be the actual mutual information of the two full separated slices of this SAME finite periodic Wilson torus. All kernels are positive continuous at finite cutoff, so these integrals are finite. The Hilbert–Schmidt operator with kernel L=B/sqrt(Z) has squared HS norm one and positive eigenvalues; its squared eigenvalues p_i are exactly the normalized eigenvalues of C/Z. The nonnegative function f=sqrt(dpi/dm) has norm one, and
    a_joint=Affinity(J,nu)=<f,L f> <= ||L|| = sqrt(p_0).
Since exp(-psi)=sum_i p_i² >= p_0² >= a_joint^4, Jensen for log under J yields
    -2 log a_joint <= I,
    0<=psi<= -4 log a_joint <= 2 I.                         (P.29.IV)
The exponent and direction follow from the same positive kernel, not a mutual information bound on an unrelated coarse observer. A sufficient quantitative inequality is therefore I<=1/8194. Also I<=log(1+chi²(J||nu))<=chi²(J||nu), by Jensen under J with E_J r=E_nu r². Thus chi²<=1/8194 is sufficient as well. These are optional majorants for the existing integrated physical crossing calculation, not separate terminal requirements and not claimed necessary.

### 3. Exact reverse reconstruction on the informative averaged boundary carrier

Use any deterministic SAME boundary readout c (in particular the existing spatial averaged chart of NativeThinHolonomyObstructionAveragedCarrierRepair §11), on each of X,Z_mid. Under nu the reference conditional law given c(X),c(Z_mid) is the product of the two actual thermal marginal fibre laws. Under J it is NOT a product; retain every relative variable and the exact conditional normalizers. For the nested sigma fields H_0 subset ... subset H_m containing successively reopened boundary coordinates on both slices, with H_m full, put r_j=E_nu[r|H_j]. Exact relative-entropy chain rule gives
    I = KL(J|H_0 || nu|H_0)
        + sum_(j<m) E_J KL(J(new coords | H_j)||nu(new coords | H_j)).
Every term nonnegative; no cancellation of missing relative response by a change of observer. Equivalently the square norm has the exact martingale telescope
    chi²(J||nu)=||r_0-1||²_(L²(nu)) + sum_(j<m)||r_(j+1)-r_j||²_(L²(nu)).
The latter is the actual joint density Pythagoras, on nu, not the original one-slice mu variance or the marked P.410 norm. This follows by orthogonal conditional projections, and the former follows by writing the log density as the product of successive conditional likelihood ratios. The reverse step is explicit and does not invert a lossy cochain map. Coarse independence alone gives no upper bound on the omitted sum; the original informative relative histories must pay the weighted conditional response. Thin-Haar erasure is not a proof of this inequality. Use the direct signed determinant if the stronger relative information budgets fail. No claim of uniform continuum two-slice mutual information or chi-square; their thresholds are still unpaid. The exact normalized physical datum is the object to bound, not another generic receiver.

### 4. What changed in v4 and the sole remaining mathematical estimate

Theorem 13 gives a zero-one law for thermal pressure: if the ordered limsup y(t) at one physical scale lies below the positive fixed point of f(x)=(exp(64x)-1)^2 (between 1/4160 and 1/4159), the existing ascent produces the full gap datum at a larger fixed scale. Merely a finite-volume gap closing with cutoff or a finite reference pressure does not establish this. Lemma 95 proves cancellation to order 4T at zero coupling for the full compact-group datum; Theorems 37/39/43 propagate it under quantitative zero-free geometry, which is not supplied along the tuning. v4's pressure ladder Theorem 52 and matched-orbit bounded lag Theorem 54 are conditional, on a bounded one-loop remainder or appropriately strengthened running for the actual two-loop trajectory. The extension to 0.3626 (Proposition 113) is SU2 strong-coupling/orbit scope; above it the inequality remains open, and the local criterion of Proposition 121 fails from beta_W=1.205. No inference that the exact averaged action equals a bare Wilson action with a guessed beta_eff. No extrapolating the fixed graph small-jet or local pressure-density bounds to the required physical-scale purity. No separate neutral/flux proof demanded if the full untwisted datum is bounded; the preprint explicitly retains both and warns against discarding either in its split route.

The revised immediate calculation is therefore the actual complete signed/positive normalized physical crossing on the original law, in particular d<=1/4098 suffices for psi<=1/4097 by -log(1-d)<=d/(1-d). This is an optional less demanding physical-scale route to the existing P.408 decrement; maintain the guarded signed cylinder estimate as the controlling P0 and do not infer scale-wise absolute forcing from the purity alone. The new preprint supplies a conditional downstream proof, not the nonperturbative crossover. No positive common physical exponent established. Both Clay flags false.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_physical_purity_overlap.py: 7255 exact assertions PASS, executed blob ca7e5d2e45db602d4bfb95be8811d3e4ff1200f7. Checks rational normalized pair overlap, purity, rank-one zero loss, actual conditional chi-square split and sufficient threshold on finite positive matrices. No continuous Wilson Haar run, independent complete analytical review, Agda/Lean kernel, CI, master change or merge.


## 8 December 2026 — v4 actual signed purity flow: single-plaquette consumer and available anisotropic loss

Entry #1557 2f85f6c5c1a0fd30254f4e2558bf797336c2fc7d; #1291 e637a9a2, #1567 ab54d65a, #1536 884f78d4, #1444 4091fb4d inspected metadata. Reuse the preceding v4.W1 all-rank swap defect, SlabSameH §§23–25 actual positive Wilson transfer and excitation response, and P.113 original thermal score identity. No duplicate receiver. Johl Brown / DASHI, ChatGPT-assisted; Wilson/Lüscher, trace differentiation, conditional expectation and BBLRSS v4 (doi:10.20944/preprints202611.1282.v4) retain attribution; separate JMD/meta-introspector/donor/reviewer provenance. This is a producer calculation on the original full signed defect, not another terminal. Correction to pasted report: sharp projective coefficient for positive 2x2 K is |sqrt(ad)-sqrt(bc)|/(sqrt(ad)+sqrt(bc)), as already correctly written in P.402. The larger |ad-bc|/(ad+bc) is not the sharp coefficient.

### A. Actual relative evolution of the complete signed swap defect

At fixed temporal normalized-real-trace coefficient b and finite spatial torus, let s be the spatial coefficient in the SAME normalized trace convention, B(x)=sum_(spatial plaquettes p) x_p(x), x_p=Re tr rho(U_p)/dim rho. The original gauge-projected transfer is K_s=exp(s B/2) K_0 exp(s B/2), up to scalar per-time-step conventions which cancel exactly below. B is gauge invariant and commutes with the gauge projector. At fixed T even >=4 use A_s=K_s^T, Z=Tr A_s, Z2=Tr A_s², pi_s(dx)=A_s(x,x)dm(x)/Z, delta_s=1-Z2/Z². Define the actual nonnegative squared signed Gram defect on two independent shorter tori,
    W_s(x,y)=1-A_s(x,y)²/(A_s(x,x)A_s(y,y)),
    0<=W_s<=1, E_(pi_s tensor pi_s) W_s=delta_s.
Let nu_s^- be the probability measure W_s pi_s tensor pi_s /delta_s when delta_s>0. This is exactly the boundary diagonal density of the normalized exchange-odd operator (A_s tensor A_s restricted to antisymmetric states), on the ordered two-boundary reference: the factor 1/2 in its diagonal and the trace normalization cancel. It is not the pathwise original Gibbs distribution with an absolute microscopic swap cost. At finite b>0, if rank K_s>1 then delta_s>0, and multiplication by the bounded invertible exp(sB/2) preserves rank. If rank is one the defect remains zero on the entire finite s path.

The literal trace product rule and cyclicity give
    d_s log Z = T E_pi B,
    d_s log Z2 = 2T E_pi_(2T) B,
where pi_(2T) has density A_s²(x,x)/Z2. The two-copy odd trace numerator is Z² delta_s/2. Since K_s'= (BK_s+K_s B)/2, the doubled transfer derivative is the same anticommutator with Bsum=B(x)+B(y); it commutes with replica swap. Restrict to the odd space and differentiate the trace power exactly, obtaining
    d_s log delta_s = T [ E_(nu_s^-) Bsum - 2 E_pi_s B ].             (v4.W3)
Equivalently, without dividing by delta_s,
    d_s delta_s = 2T (1-delta_s) [ E_pi_s B - E_pi_(2T) B ]
                = T Cov_(pi_s tensor pi_s)(W_s,Bsum).
The covariance identity follows directly by integrating A_s(x,y)² over y, giving (A_s²)(x,x); the subtraction by the actual normalized denominator is essential. No derivative of the Perron eigenvector, no estimates on individual characters or on a worst-case full spatial slice.

Let w_s(x)=E_pi_s[W_s(x,Y)] in [0,1]. Its expectation is delta_s, and the marginal of nu_s^- is w_s(x) pi_s(dx)/delta_s. For any original spatial plaquette p, w_(s,p)(u)=E_pi_s[w_s(X)|x_p(X)=u] is the exact consumer-relative projection to its scalar normalized trace (or condition on the full actual plaquette holonomy in a common gauge-covariant frame; the scalar suffices here). By conditional expectation the contribution of p to the derivative is exactly
    d_s delta_s = 2T sum_p Cov_pi_s(w_(s,p)(x_p),x_p).
All spatial plaquettes in the periodic spatial CUBE are related by translations and spatial lattice rotations, including orientation reversal under real trace. Both pi_s and W_s are invariant under the common transformations, and the marginal w_s inherits this invariance. Thus with N_sp=3V and any one fixed original p,
    d_s log delta_s = 2T N_sp [ E_(nu_s^-) x_p(X) - E_pi_s x_p ]
                    = 2T N_sp Cov_pi_s(w_(s,p)(x_p),x_p)/delta_s.     (v4.W4)
This is an exact SINGLE original plaquette score for the complete higher-rank signed defect. The conditional weight is determined by the full original thermal swap; it is not the unconditional one-plaquette law or independent-factor approximation. In particular any actual exact 369/Haar residual chart may be used to compute the conditional expectation while retaining its spectators. Spatial symmetry reduces the number of different scores, not the dimension of the physical interface or the scale of the extensive factor N_sp. A variance bound follows:
    |d_s delta_s| <=2T N_sp sqrt(Var_pi_s(w_(s,p)) Var_pi_s(x_p)),
    Var_pi_s(w_(s,p)) <= Var_pi_s(w_s) <= delta_s(1-delta_s).
This is an upper budget, not sufficient at the tuned physical scale without an actual signed/relative estimate. The derivative identities hold on all finite s, including isotropic s=b; the strong-electric anchor below is not being extrapolated by an absolute expansion.

### B. Import the actual v4 strong-electric starting interval, not its isotropic extrapolation

Actual uploaded BBLRSS v4 PDF, p.298–300 (PDF pages 298–300), Theorem 70 and Remark 42: temporal coefficient b and spatial coefficient lambda both multiply normalized real trace, V spatial sites, periodic sides >=4. For admissible eta and h such that ||k_b^{*h}-1||_infty<=eta and max{eta,(exp(h lambda)-1)(1+eta)^4}<=a0=1/(2e² 80²), T=mh, m>=8,
    Z(2T)/Z(T)^2 >= exp(-48 V m exp(-m/4)).
SU2 h=ceil(18(1+2b/3)), 0<=h lambda<=10^-6; general compact connected matrix group h=O_G((1+b)^2) with explicit h in their source. Their proof is source-reported, not independently accepted here. Choose lambda_* =10^-6/h in the admitted range and T even multiple of h (round the physical scale with even m). At b=O(log(1/a)), T a->tau>0, m=T/h->infinity, V=(2T)^3 on the actual datum cube, and
    delta_(lambda_*) <= 48 V m exp(-m/4).
This decays superpolynomially in a. It retains the complete spatial action at lambda_*, rather than only the temporal-only product law. At isotropy lambda=b the small-mark criterion fails; Remark 42 explicitly explains that even optimal constant scaling leaves a uniform plaquette mark amplitude tanh(h lambda) for SU2. No inference that the actual isotropic ratio fails.

Integrating the exact relative flow (v4.W4) over s from lambda_* to b gives the FULL normalized defect without estimating any raw character channel:
    delta_b = delta_(lambda_*) exp[2T N_sp int_(lambda_*)^b (E_(nu_s^-) x_p - E_pi_s x_p) ds].
If delta_(lambda_*)=0 the rank-one case above applies. Thus a sufficient signed total loss bound for delta_b<=1/4098 is
    2T N_sp int_(lambda_*)^b [ E_(nu_s^-) x_p - E_pi_s x_p ] ds
       <= m/4 - log(4098 * 48 V m).                                  (v4.W5)
Equivalently the integrated SINGLE PLAQUETTE excess must be at most 1/(8 h N_sp) - log(4098*48Vm)/(2T N_sp). The right-hand side is positive at sufficiently fine mesh on the stated logarithmic calendar. This allows a diverging total logarithmic loss of order T/h, not only an O(1) bound or nonpositive monotonicity at each step. Negative portions of the actual excess pay positive portions; do not insert absolute values inside the signed integral. The preprint's actual continuum tuning and source family must still match. This is a concrete reverse-solved budget to pay the v4.W1 full defect, not a proof of (v4.W5). Current local curvature and signed-jet estimates concern the original law, not the normalized odd-weighted law w_s pi_s/delta_s; division by a possibly exponentially small delta_s can magnify a rare sector. No transfer of those moment estimates without proof. A fixed physical purity datum would give v4's direct same-source P.408 rate under the theorem's hypotheses, not automatically the stronger scale-by-scale P.410 absolute forcing budget. The latter stays the selected sufficient target; no additional mandatory goal.

### C. Exact negative control of unqualified anchor continuation

For integer n>=4, consider the strictly positive PSD finite matrix K0=[[1,n^-4],[n^-4,n^-2]], T=n. The diagonal congruence D K0 D with D=diag(1,n) is K1=[[1,n^-3],[n^-3,1]], a literal one-site positive spatial multiplier comparator, not a Wilson model. At K0 the smaller eigenvalue <=n^-2 and larger >=1, so normalized purity defect <=2 n^(-2n)->0. At K1 the ratio of eigenvalues is (1-n^-3)/(1+n^-3), whose n-th power tends to one; the defect tends to 1/2. Thus strict positivity, complete finite-dimensional signed gluing, and even an extremely small starting defect are not sufficient without a genuine bound on the signed excess along the path. This comparator does not assert failure for Wilson. Local exact Fraction checks verify literal trace derivatives, odd weighting, covariance/variance identities and the finite negative control.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python /tmp/ym-swap-flow/check_ym_signed_purity_flow.py: 1734 exact Fraction assertions PASS; git blob b6ead5ed8e3d49ae49b441264e5ea650237c70b1 matched committed checker a3b055cfb5e20ae4e1f3435830b84614941c6a81. No continuous Wilson integration, actual bound (v4.W5), independent analytical acceptance, Agda/Lean kernel, CI, master mutation or merge. Both Clay flags false. Sole P0 remains complete signed physical decay.


## 8 December 2026 — relax the actual integrated purity payment by fractional physical-volume ascent

Entry #1557 e2a790c8, #1567 ab54d65a, #1536 884f78d4, #1444 4091fb4d, #1291 e637a9a2. Preserve concurrent v4.W3–W5 actual relative signed defect flow, strong-electric anchor and normalized odd-weighted score. No new independent terminal, no replacement for the actual coherent suppression. Johl Brown/DASHI, ChatGPT-assisted. Direct quantitative corollary of Bhattacharjee, Bhattacharya, Lockwood, Romanov, Sessford and Roy, *Proof of the Yang–Mills Mass Gap from a Finite-Volume Bound*, v4, doi:10.20944/preprints202611.1282.v4, uploaded 8 December 2026; actual Lemmas 34–35, Corollary 7 (printed p.81, PDF p.82), Theorems 12–15 and 43. Standard positive trace power inequalities and rational arithmetic retain attribution; Wilson/Lüscher/Bałaban and separate donor/reviewer/JMD/meta-introspector provenance preserved. This is a downstream numerical relaxation of the SAME physical crossing calculation, not a nonperturbative bound on it.

### A. The full signed swap can start sixteen times larger

For the positive symmetric torus system of v4 and our exact original K, let D(T)=Tr[(K/lambda0)^T]-1 on the spatial cube of side 2T, X(T)=log(1+D(T)), and delta(T)=1-exp(-psi_T) the actual integrated swap deficit v4.W1. With normalized eigenvalue weights p_i at the shorter torus, p_0=1/(1+D), and
    1-delta=sum p_i²<=p_0,   delta>=2p_0(1-p_0)=2D/(1+D)².
If delta<=1/256, then p_0>=255/256 and D<=1/255<1. On [0,1] the function 2D/(1+D)² is increasing, and its value at D=1/500 is 1000/251001>1/256. Consequently D<=1/500. No assumed simple vacuum is needed for these finite inequalities; p_0 refers to one largest weight.

Use the actual v4 Corollary 7, valid for integer T' >= T >=3 at the SAME bare coupling, with k=T'/T:
    D(T') <= [(1+D(T))^((2k-1)^3)-1]^k.
This follows by the sharper spatial elongation factor (2k-1)^3 of Lemma 34, then the positive excited trace power inequality. Unlike the dyadic step, the factor tends to one as k tends to one. No RG coupling extrapolation or replacing the averaged action with a Wilson ansatz.

For T>=1000 choose T'=floor(5T/4), so 1249/1000<=k<=5/4. For 0<=D<=d0=1/500 put A=27/8, L=A/(1-A d0)=13500/3973>1. By log(1+D)<=D and exp(u)-1<=u/(1-u) for 0<=u<1,
    (1+D)^((2k-1)^3)-1 <= L D,
    D(T') <= L^(5/4) D(T)^(1249/1000).
The last step uses L>1, D<1 and the two separate bounds on k. For D=0 the inequality holds by continuity. Exact rational comparison L^1250 d0^249 < (99/100)^1000 proves this is strictly contractive on the whole starting interval, keeping D<=d0 at every step. No finite precision exponent test is needed.

### B. Seventeen steps with exact outward arithmetic

Iterate T_(i+1)=floor(5T_i/4), i=0,...,16. The following successive upper bounds on D(T_i), in units of 10^-9, are certified by integer powers:
    2000000, 1963386, 1918595, 1864083, 1798168, 1719104,
    1625218, 1515123, 1388029, 1244156, 1085220, 914915,
    739237, 566409, 406143, 268077, 159557, 83457.
If adjacent integers are x,y and M=10^9, verify
    L_num^1250 x^1249 <= L_den^1250 M^249 y^1000.
This is exactly the required power comparison after clearing denominators. Hence
    X(T_17)<=D(T_17)<=83457/10^9<1/8192,
    T_17<45 T_0.
The v4 Theorem 12 pressure threshold now holds on the enlarged datum, with all channels retained. In particular if the ACTUAL original delta(T_0)<=1/256 on the selected tuning for sufficiently large meshes, T_0>=1000, a T_0<=t0, then the same v4 downstream theorem gives under its source/limit hypotheses a physical gap at least log(63/32)/(45 t0). The fractional ascent operates at fixed cutoff and fixed bare coupling, with the physical volume increased by a uniformly bounded factor; mesh-first, period-next quantifiers are preserved. This is not the strong-coupling pressure ladder (which changes coupling). The finite T>=1000 condition is automatic for a fixed positive initial physical extent as a->0. If the datum occurs at smaller T, retain the earlier criterion or establish an appropriate extension; no assertion for that case here.

Thus the direct v4.W1 sufficient initial integrated signed swap budget improves from 1/4098 to 1/256, a factor 4098/256>16. The earlier Hellinger sufficient budget 1/8196 becomes 1/512 using delta<=2 E h². The earlier KL and chi-square sufficient thresholds 1/8194 can also be replaced by 1/512, since delta<=psi<=2 I<=2 chi². The exact relative signed flow v4.W5 can correspondingly replace the factor 4098 inside the logarithm by 256. None of these majorants is required independently. This trades a larger initial allowed defect for a weaker guaranteed gap lower bound; it does not improve the actual Wilson estimate or prove any of these thresholds along the tuning.

### C. Controlling status

The actual physical-scale integrated swap now only needs the relaxed sufficient bound delta<=1/256 (or any successful direct marked-decay route). Do not return to uniform worst-case full-slice diameter or individual absolute character charges. The normalized odd score from concurrent v4.W3–W5 remains the actual source-facing interaction and the integral is unpaid. In particular relaxing a constant cannot pay a diverging cutoff-dependent score error. The signed P.410 guarded initial/forcing sum remains the user's controlling sufficient target; direct P.408 common gap via v4 does not imply that stronger scale-wise absolute sum. Both Clay flags remain false.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_fractional_purity_ascent.py: 2059 exact assertions PASS, executed git blob 810ae5ec1a07351dfcea3fc8a35ac6ee00d9f886. These check only rational threshold arithmetic, integer rounding examples and outward power enclosures, not continuous Wilson integration, source/limit matching, independent analytic acceptance or Agda/Lean kernel. No CI/master mutation/merge.


## 8 December 2026 — denominator-free actual crossover: remove dense bad-cube contributions from the full signed purity flow

Entry cab1c44fb97c1c36b6862c549a8642119b6e1d96, verified 7ef73a2f information proof is ancestor and signed v4.W3–W5 and fractional physical-volume ascent are preserved. Reuse original SlabSameH P.20.1 (P.46) arbitrary-exterior cube estimate on the WHOLE anisotropic path, not the stationary low-energy version or isotropic-only collar admission. Reuse v4.W1/W3/W4 without relative odd normalization. Johl Brown/DASHI, ChatGPT-assisted; standard conditional probability, covariance, Wilson/Lüscher/Bałaban, BBLRSS v4 and distinct donor/reviewer/JMD provenance retained. This pays an actual part of the physical purity flow, not another purity criterion or terminal.

### A. Full signed integral on ordinary original histories

Fix the actual datum spatial cube (2T)^3 and original period T, T even, with Ta bounded above and below by positive physical constants, temporal coefficient b=O(log(1/a)), spatial coefficient s in [s_*,b]. Let mu_s be the product of TWO independent full original shorter-torus laws, not an independent-coordinate model. Its two time-zero slice marginal is pi_s tensor pi_s. W_s(X,Y)=1-A_s(X,Y)^2/[A_s(X,X)A_s(Y,Y)] is the exact fully integrated signed Gram defect, 0<=W_s<=1, and x_p(X) in [-1,1] is the normalized original real trace of a spatial plaquette at time zero. The actual additive v4.W3–W4 equation is

    delta_s'=2T N_sp Cov_(mu_s)(W_s,x_p(X)),   N_sp=3(2T)^3.

It holds even when delta_s is arbitrarily small. No event probability is divided by delta_s. In particular the entire integrated signed flow between s_* and b may be estimated on ordinary full histories, rather than requiring uniform moment transfer to the normalized odd law along the path.

### B. Apply the existing uniform full anisotropic cube estimate

Choose an odd integer R=2 ceil(b+log T)+1 (enlarge to >=3), with R+2<=T for fine enough mesh. On either original torus at every lifted translated R-cube, freeze the exterior precisely as in P.20.1. The original coupling-normalized internal action W_R^(s) and the exact counts P_R=6(R-1)^2 R², B_R=24(R-1)R² obey P.46:
    E_mu exp(W_R^(s)/2)|ext <= exp(K_R),
with K_R/P_R uniformly bounded for this R, independently of s in [0,b]. This follows from the explicit bound C_G+8 b/(R-1)+C'_G log(b)/(R-1) there (use b>=2 at the weak-coupling end). It is uniform in arbitrary frozen exterior, on the original periodic torus; no Perron transform, spectral state or volume-limit exchange is used. The second copy can also be frozen without changing this conditional law.

Fix v=1 and declare a bad cube if W_R^(s)>=2 K_R+2P_R. The conditional and unconditional probability is <=exp(-P_R). Take G_s to be the event of NO such cube among all original translated R-cubes in BOTH shorter tori, including seam-crossing cubes with nonaliased lifts. There are at most 2T(2T)^3=16 T^4 cubes. Thus, uniformly for the entire interpolation path,
    mu_s(G_s^c)<=epsilon_T=16 T^4 exp(-P_R).
In particular R=O(log T) and R>=2 log T, so epsilon_T tends to zero faster than any T^-k. The event is invariant under common spatial translations and axis rotations (the action and counts are the same); it is not asserted to impose pointwise near-flatness or exclude sparse thin defects. Do not use it to replace the original full normalized slab kernel A_s or recompute W_s on a conditioned law.

For any probability mu, event G of positive mass, epsilon=mu(G^c), U in [0,1], V in [-1,1], conditioning gives
    |E_mu U-E_(mu|G) U|<=epsilon,
    |E_mu V-E_(mu|G) V|<=2epsilon,
    |E_mu UV-E_(mu|G) UV|<=2epsilon.
Subtract the products of means, using their bounds, to obtain
    |Cov_mu(U,V)-Cov_(mu|G)(U,V)|<=5epsilon.
No independence, conditional sign or smallness of individual configurations is needed. Apply to the SAME full W_s and x_p on the actual two-copy history. Integrating the exact signed equation now gives

    |delta_b-delta_(s_*)-
      2T N_sp int_(s_*)^b Cov_(mu_s|G_s)(W_s,x_p(X)) ds|
        <=10 T N_sp b epsilon_T = o(1).                            (v4.W6)

The bound is superpolynomially small, since T N_sp=24 T^4, b=O(log T), P_R grows at least as a positive multiple of log^4 T. This is a uniform quantitative removal of the entire dense-bad-cube contribution to the normalized FULL isotropic purity change, including its covariance normalization, along the actual path. G_s may depend on s; no differentiation of G_s or of a conditioned partition is used. The exact W_s in the covariance is always from the original unconstrained slab. The estimate does not justify replacing the physical source by the regular history restriction for other observables, or a relative error in delta_s when delta_s is exponentially small.

### C. First-contact version at the existing relaxed threshold

Keep the fractional-volume ascent sufficient threshold d=1/256 from the preceding continuation. The existing anisotropic anchor has delta_(s_*)=o(1). If the actual path first reaches d at s_1, let s_0 be its last crossing of d/2 before s_1. Finite-cutoff smoothness and continuity give d/2<=delta_s<=d on [s_0,s_1]. Then (v4.W6) on this subinterval gives
    2T N_sp int_(s_0)^(s_1) Cov_(mu_s|G_s)(W_s,x_p(X)) ds
          = d/2 + o(1).
On this strip the normalized odd history law W_s mu_s/delta_s also has bad-event probability <=2 epsilon_T/d, so neither a vanishing denominator nor dense exceptional cubes can be the obstruction to ruling out a first hit. This is a direct localization of the actual physical loss, not a proof that a hit is impossible. The full regular coherent response (including sparse/neutral contributions) still needs a genuine sign or quantitative bound. In particular a variance inequality with a factor T N_sp, an ordinary local curvature bound, or a finite nonzero projective contraction is not sufficient to show the integrated regular covariance is below d/2. No additional compulsory path, terminal or standalone regularity goal is introduced; if direct signed physical decay is proved, this optional purity producer is unnecessary.

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python scripts/check_ym_additive_purity_regular.py: 3143 exact Fraction assertions PASS, actual executed git blob 8e5961992820906a7f55664598c80dde13f0026f matches committed checker 0042750ec2fe1a4b06ac76ec34b60702ff563fe3. These check arbitrary correlated finite conditional covariance, mixtures, tiny W, site counts and rational polynomial/tail controls; not continuous Wilson integration or acceptance of inherited P.46. No actual regular coherent covariance bound, uniform physical purity, P.410 absolute forcing sum, independent analytical acceptance, Agda/Lean kernel, CI, master mutation or merge. Both Clay flags false; sole P0 remains complete signed physical decay.


## 8 December 2026 — W7: full anisotropic weighted sparse exception-rich animals in the actual additive purity flow

Entry #1557 3ad0b4bc, #1567 9ddfdf1e, #1536 884f78d4, #1444 4091fb4d. Preserve W3–W6, fractional-volume threshold d=1/256 and the physical-scale-first roadmap. Johl Brown/DASHI source-specific weld, ChatGPT-assisted; original Wilson/Lüscher/Bałaban, classical reflection positivity/chessboard (Fröhlich–Israel–Lieb–Simon, Biskup arXiv:math-ph/0610025), actual UV §9 and its all-even supplement, P.16, P.46, P.98, BBLRSS v4 and separate donor/reviewer/JMD/meta-introspector attribution retained. This is a payment of a specified contribution to the actual signed integral, not another purity criterion.

### 1. All-set weighted action bound on the entire actual crossover

Use the same original datum torus with sides (T,2T,2T,2T), T even >=4, V_s=(2T)^3, V_4=T V_s. Let beta_p=b for temporal plaquettes and beta_p=s for spatial plaquettes, 0<=s<=b, b>=2. Put Y_p=beta_p(1-x_p). Reuse actual AllGroupUniformMarkedUV §9 (including the all-even extremal dissemination supplement). The original maximal-tree Haar-ball lower bound Z(b,s)>=exp(-48 V_4)(h_G b^(-dimG/2))^(3V_4+1) holds unchanged since all six action coefficients are <=b. For the half-action upper bound, drop the spatial terms, fix temporal links and peel the spatial slices, omitting the temporal seam exactly as in §9. Hence Z(b/2,s/2)<=(B_G b^(-dimG/2))^[3(T-1)V_s]. The same exponent difference 3V_s+1<=4V_s proves
    log[Z(b/2,s/2)/Z(b,s)] <= V_4 [J_0+2 dimG log(b)/T].
Use h_G<=1, B_G>=1 as in that owner. There is no isotropic pressure substitution. Site-plane reflection in ANY axis preserves temporal/spatial orientation types (it reverses signs of axes but does not permute them); each closed half integrates the same action given shared links. Thus the existing finite reflection-square and all-even chessboard argument apply to this anisotropic action. For one of the 24 face orientation/transverse parity classes, dissemination of exp(t Y_p) makes four copies of each marked plaquette, and for t=1/8 subtracts at most half its own original action, not half of b in spatial directions. The disseminated partition is at most Z(b/2,s/2) because every remaining coefficient is >= its corresponding half coefficient. Its V_4-th root, followed by Hölder with exponent 24 as in §9, gives for arbitrary distinct I
    E_s exp(theta sum_(p in I) Y_p) <= exp(J_* |I|),
    theta=1/192, J_*=(J_0+2 dimG log(b)/T)/24.              (W7a)
This J_* is bounded uniformly in s and T on the selected logarithmic physical calendar. In subsequent inequalities use any one constant upper bound J for it. At small s this controls coupling-weighted spatial deficits only. It does not impose small unweighted spatial holonomies, and does not transfer ordinary moments into exponentially rare normalized odd laws.

### 2. Remove the entire long exception-rich animal event in both original histories

The actual plaquette adjacency (share an original link) has maximum degree Delta=20 on these tori: four edges each in at most five other plaquettes. There are 6V_4=48T^4 possible root plaquettes. Fix a constant fraction gamma in (0,1]. Let a plaquette be bad when Y_p>=u in EITHER of the two independent original replicas. On a specified distinct k-set the probability all are bad is <=(2 exp(J-theta u))^k: sum over the 2^k assignments to one replica witnessing the condition and use (W7a) within each, independence ONLY between original copies. For an arbitrary connected animal of m distinct plaquettes, at least gamma m bad implies some specified ceil(gamma m)-subset is bad; no independence along a path or across adjacent plaquettes. The number of m-animals at a fixed root is at most Delta^(2(m-1)), by choosing a deterministic spanning tree and its full depth-first traversal, whose visited set recovers the animal. Choose u finite, independent of T,s, so
    2 exp(J-theta u) <= (4 Delta²)^(-1/gamma).
The union bound over at most 2^m candidate subsets and the rooted animals is <=2^(-m) for each m. In particular this simultaneously excludes long connected inventories with a positive fraction of exceptional factors, not just a single all-bad path. Let M=ceil((log T)^2), H_s the event of no such connected animal of size m>=M anywhere on the full torus, with bad labels taken from either replica. Summing over roots and lengths gives
    mu_s(H_s^c) <= 96 T^4 2^(-M) =: eta_T.
The count includes seam-crossing connected sets without a chosen origin or thin boundary observer. The good event G_s from W6 excludes dense high weighted action cubes. Define G'_s=G_s intersect H_s. Then mu_s((G'_s)^c)<=epsilon_T+eta_T. Apply W6's bounded covariance conditioning inequality to the SAME original integrated W_s and original x_p. Thus uniformly over any subinterval [c,e] of [s_*,b],
    |delta_e-delta_c-2T N_sp int_c^e Cov_(mu_s|G'_s)(W_s,x_p(X)) ds|
      <=10T N_sp b (epsilon_T+eta_T)=o(T^-k) for every fixed k. (W7b)
This uses one conditioning of the complete history law; no differentiation of a moving event, no recomputation of the slab, and no division by delta_s. In particular it removes the long exception-rich sector from the entire normalized signed crossover with error smaller than the physical-volume scale, rather than just removing it from a formal factor expansion. On a first-contact strip d/2<=delta_s<=d, the odd-weighted probability of the same excluded event is <=2(epsilon_T+eta_T)/d.

### 3. Exact remaining scope

For d=1/256 the first-contact signed integral on G'_s must equal 1/(24576 T^4)+o(T^-4), since N_sp=24T^3. W7 excludes neither isolated rough factors nor short collars, and a long animal of mostly regular or neutral channels may persist. Its normalized coherent signed covariance is NOT bounded by W7a or W7b; ordinary small local action or a low density of bad vertices is not a negative crossing exponent. The good event alone is not a smooth compact chart, especially at low spatial s. No unproved replacement by an independent regular polymer law. The actual regular/sparse coherent signed response at physical-volume scaling, fixed physical-scale interacting purity and stronger guarded P.410 signed initial/forcing sum remain unpaid. Both flags false. No additional mandatory terminal.

Executed locally OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_anisotropic_sparse_purity.py: 26430 exact assertions PASS, executed git blob 301af869101b8a3f2cd800acefa44dd1a7aa58a1. Controls original even rectangular incidence, temporal tree-rank difference, fourfold class dissemination, rational exception-rich animal union arithmetic, arbitrary correlated bounded conditional covariance and superpolynomial tail comparison. These are finite controls, not continuous Haar integration, independent acceptance of inherited reflection/chessboard argument or formal kernel execution. No CI/master change/merge.


## 8 December 2026 — integrated cancellation of the coherent double-excitation sector on the first-contact strip

Entry #1557 3ad0b4bc2f29dcac8dcb03484f452dad67f3201. Reuse v4.W3–W6, fractional ascent and SlabSameH §§24.4,25.2 (actual vacuum-subtracted spectral response). Johl Brown/DASHI, ChatGPT-assisted; positive trace spectral calculus, exterior square and trace differentiation are standard prior art, Wilson/Lüscher/Bałaban and BBLRSS v4 and separate donor/reviewer/JMD provenance retained. This is a quantitative cancellation of part of the complete signed crossover, not a new terminal or independent criterion.

For the original finite spatial torus and fixed T, K_s is the actual compact positive gauge-projected transfer with simple Perron eigenvalue lambda_0 and normalized positive Perron vector psi_0. Use trace-class powers as in the preceding slab calculation; B is bounded at each finite lattice. Let q_i=(lambda_i/lambda_0)^T, i>=1, D=sum_i q_i, D2=sum_i q_i². The normalized actual excited thermal operator is rho_e=(K_s^T/lambda_0^T-|psi_0><psi_0|)/D when D>0. Write b_0=<psi_0,B psi_0>, b_e=Tr rho_e B. For the exchange-odd operator, the vacuum-excitation subspace has normalized trace weight proportional to D, and the excited-excited subspace weight proportional to (D²-D2)/2; use orthogonal exterior powers of the actual full physical transfer, not coordinate parity or a truncation to selected excitations. Put R=(D²-D2)/(2D), 0<=R<=D/2. Then exactly
    delta=2D(1+R)/(1+D)².
Smoothness of the original bounded multiplication perturbation and trace cyclicity (and simplicity of the Perron eigenvalue) give
    (log D)'=T (b_e-b_0).
Indeed D+1=Tr K_s^T/lambda_0^T; derivative of the numerator is T Tr B K_s^T, and lambda_0'/lambda_0=b_0. Degenerate excited eigenvalues need no differentiable individual branches. In any instantaneous orthonormal eigenbasis, the excited-excited pair average b_ee of B(x)+B(y) is the average of b_i+b_j with weights q_i q_j, i<j, i,j>=1. Equivalently it is the trace of the two-copy spatial score in the normalized exterior-square excited thermal operator. The log derivative of the pair trace sum (D²-D2)/2 is T(b_ee-2b_0) whenever that sum is positive, by the trace derivative of D2 as well as D. Thus R'=T R(b_ee-b_0-b_e), with the identically zero double-excitation term interpreted by its zero trace derivative. There is no omitted derivative of a varying spectral projection: the identity follows from differentiating Tr K^T, Tr K^(2T) and the actual Perron eigenvalue, and is valid across excited crossings.

Consequently the full v4.W3 relative flow has the exact separation
    (log delta)' = T (b_e-b_0)
       + T R/(1+R) (b_ee-b_0-b_e) - 2 T D/(1+D) (b_e-b_0).
The second term is the signed double-excitation excess OVER the vacuum-excitation pair score, not the raw double-excitation score. It equals (log(1+R))'. The final term is the complete ordinary thermal normalization correction, -2(log(1+D))'. In particular the two corrections need not be paid by multiplying a probability O(D²) by the extensive score or integrating its absolute derivative.

On any subinterval of the first-contact strip d/2<=delta<=d=1/256, the existing fractional-ascent arithmetic gives D<=1/500 throughout. Hence the absolute value of the SIGNED integral of the second term is at most log(1+1/1000)<=1/1000, independently of the number of physical channels, T, spatial volume and the bare coupling. This is an endpoint bound, not a pointwise or absolute-integrand estimate. Combining both corrections, log(delta/(2D)) is between -2 log(1+D) and zero: the upper bound follows from 1+R<=1+D/2<=(1+D)². Its entire variation BETWEEN ANY TWO ENDPOINTS in the strip is therefore at most 2 log(1+1/500)<=1/250. In particular at the hypothetical last d/2 to first d hit [s0,s1],
    |T int_(s0)^(s1) (b_e-b_0) ds - log 2| <= 1/250.
This is a uniform quantitative payment of the combined double-excitation relative response and thermal normalization in that signed integrated calculation. No smallness of any individual excitation score, no absolute value inside the integral, and no division by an exponentially small odd normalization required. All high-energy and neutral modes are still retained in rho_e. The exact physical vacuum and excited thermal mixture are spatially invariant (spectral functional calculus commutes with the cube symmetry); hence b_e-b_0=N_sp(Tr rho_e x_p-<psi_0,x_p psi_0>) for one actual original plaquette. This welds directly to the existing SlabSameH §24.4/25.2 excitation-minus-vacuum response, but as a full thermal mixture, rather than demanding a bound on every eigenbranch. The preceding W6 dense bad-cube removal remains a separate exact estimate for the original additive flow; no identification of its periodic conditioned law with this stationary Perron law is asserted.

What remains for this approach is a genuine interacting bound on the signed vacuum-to-excitation thermal response on the first-contact strip, e.g. proving that its integrated value cannot reach log 2-1/250. The small total excitation mass D does not itself bound the normalized excited mixture score; many high modes could contribute to it. Existing bridge cube density controls do not prove an extensive-score cancellation or this signed integral. This calculation does not pay the physical weak-coupling purity datum or the selected P.410 guarded initial and forcing budget. No new terminal or assumption that finite positivity creates a physical gap. Both Clay flags false.

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python /tmp/ym-purity-pair/check_ym_purity_pair_sectors.py: 4500 exact Fraction assertions PASS; local git hash-object f1d9bed2508d77139c7c5d70fcf0b855196e1915 matches committed checker f76e962ac94692da0aed5e563db1cb5c2a5b5628. Arbitrary signed finite spectral scores, exact pair response and rational endpoint bounds tested, not continuous Wilson integration, independent analytical acceptance, Agda/Lean kernel, CI/master mutation or merge.


## 8 December 2026 — weld W7 to the full coherent spectral response on the actual periodic half-history

Entry #1557 4f041b0ce2c34905c475318fc84f483cd2c7f0e7, #1567 960cdf765e61baeb13324810df0e78b337928900; actual W7 and spectral-pair continuation both present in entry proof blob 53b64b1d230b347e629dcc941eac85cac56d8d35. Reuse them, SlabSameH §25.2 exact physical bridge, and existing weighted Hyperfabric conditional projections. Johl Brown/DASHI, ChatGPT-assisted; standard spectral projection, kernel trace calculus, conditional expectation and Cauchy-Schwarz retain attribution; original Wilson/Lüscher/Bałaban, BBLRSS v4 and separate donor/reviewer/JMD provenance retained. This calculation removes the previously missing periodic-to-excitation weld for the bounded score and half-history events on the first-contact strip. It is not a stationary/selected continuum order exchange or another terminal.

### 1. The actual thermal half-history supports the complete signed excitation response

At fixed original cutoff and spatial coupling s, take T=2l even, P=K_s/lambda_0 (this symbol is the Haar-symmetric normalized transfer, NOT its stochastic ground-state conjugate), H=P^l, Q0=|psi_0><psi_0|, H_e=H-Q0. Here psi_0=h is Haar-normalized and strictly positive, and Q0 H=H Q0=Q0. All kernels and traces are the same original physical ones used in W1/W3; H is strictly positive as a kernel, whereas H_e can have either pointwise sign. Write D=Tr H_e²=Tr H²-1. The two opposite endpoint marginal on the shorter periodic torus is J(dx,dz)=H(x,z)^2 dm(x)dm(z)/(1+D).

Let mu_half be the marginal of the original periodic law on the entire first half-history, including all intermediate links, with endpoints x,z. Integrating its second half gives the closing factor H(z,x); the conditional first-half bridge given x,z is the original unmodified Wilson bridge. This identity holds with original temporal spectator variables kept or integrated in the admitted transfer representation. Define two endpoint multipliers
    g0=(1+D) Q0(x,z)/H(x,z),
    ge=(1+D) H_e(x,z)/(D H(x,z)).
At finite cutoff with D>0 these are defined almost everywhere on the literal original periodic law. They are not arbitrary replacement sampling weights: multiplying the closing factor H by g0 or ge inserts exactly the vacuum or complete excited half-transfer closure, including its normalization. The first weighted law is the actual stationary Perron half-history law; the second is a signed measure, NOT in general a probability on whole histories. Both have total mass one. For any bounded spatial slice multiplication O and any slice t in the half-history (including endpoints), kernel cyclicity and commutation of Q0,H_e with P show
    E_mu_half[g0 O(X_t)] = <h,O h>,
    E_mu_half[ge O(X_t)] = Tr[(H²-Q0) O]/D.
In particular the second one-slice marginal is the positive excited thermal density rho_e already used in the spectral-pair proof. To see the trace calculation directly, closing with H_e gives Tr[H_e P^t O P^(l-t)]/D = Tr[(H²-Q0) O]/D, since H_e H=H²-Q0; closing with Q0 is identical with Q0 H=Q0. No differentiability of individual excited eigenbranches, cutoff-independent Perron approximation or truncation of neutral states.

There is an exact collective square-norm payment from Hilbert-Schmidt orthogonality:
    E_J g0²=1+D,
    E_J ge²=(1+D)/D,
    E_J g0 ge=0.
Indeed J cancels both kernel denominators, and ||Q0||_HS²=1, ||H_e||_HS²=D, <Q0,H_e>_HS=0. Both means equal one, so E_J (g0-1)²=D. For G=ge-g0=(1+D)(1-g0)/D,
    E_J G=0,      E_J G²=(1+D)²/D.                         (W8a)
These equalities also hold on full original periodic histories or the two-copy law after pullback along the two endpoints of the first replica, since its marginal is exactly J. No assumption of a small full-boundary cross ratio. On the first-contact strip d/2<=delta<=d=1/256, the earlier identities give delta<=2D and D<=1/500, so 1/1024<=D<=1/500. Hence ||G||_2<33 uniformly in cutoff, interface rank and volume. This is a bounded signed likelihood on the strip in L², not a pointwise bound or a norm estimate on every eigenvector.

### 2. Actual coherent score on that half-history; exact removal of private mean-zero parts

Let S=(1/l) sum_(t=0)^(l-1) B(X_t), B the full spatial normalized trace sum, |S|<=N_sp. By the preceding exact slice insertion, b_e-b_0=E_mu_half[G S]. This also holds for the symmetrically half-weighted endpoint average with full total weight l, if using the original half-action bridge convention. Since G is measurable with respect to the COMPLETE two endpoints, Sbar=E_mu_half[S|x,z] gives the exact same signed response:
    b_e-b_0=E_J[G Sbar],     E_mu_half[G(S-Sbar)]=0.        (W8b)
Sbar is the actual conditional half-history spatial score, not an unconditional local mean. Reopen any exact Hyperfabric filtration starting with these endpoints and ending with the original history, retaining all spectators. Each subsequent score martingale difference has conditional mean zero at the endpoints and pairs to zero with G. Thus the private interior score innovations cancel collectively in this signed response, without charging their absolute sum. The endpoint-conditioned mean includes their whole induced coherent response, so this does NOT permit discarding all relative interactions or taking only the bare boundary action. If the endpoint field is itself split into coarse/relative components, their signed pairing still has to be paid.

Pull S and G to the full original two-copy law mu_s used in W7. Its W6/W7 good event G'_s can depend on both replicas and on the second half of the first replica. The pullback identities above are unchanged. For any bounded original half-history score O, Cauchy-Schwarz on the ACTUAL unconditioned law gives
    |E_mu_s[G O 1_((G'_s)^c)]| <= ||G||_2 ||O||_infty sqrt(epsilon_T+eta_T).
For O=S, this is <=33 N_sp sqrt(epsilon_T+eta_T) uniformly on the first-contact strip. Consequently the full spectral-pair first-contact integral obeys
    | T int_(s0)^(s1) (b_e-b_0) ds
         - T int_(s0)^(s1) E_mu_s[G S 1_(G'_s)] ds |
       <=33 T N_sp b sqrt(epsilon_T+eta_T)=o(T^-k) for every fixed k.    (W8c)
This is an UNNORMALIZED good-event expectation, not a recomputed transfer or conditioned vacuum. The square-root cost still vanishes superpolynomially by the actual W6/W7 bounds. The same proof applies to Sbar instead of S since |Sbar|<=N_sp and W8b holds before restriction. Thus W7 pays the dense and long exceptional-rich terms also in the actual normalized excited-minus-vacuum score integral, not just in the additive odd-defect covariance; the periodic-to-stationary/thermal-excitation issue for this particular insertion is resolved by exact closure, not by identifying the two history laws or importing their moments without proof. No extension to a whole infinite stationary history, all-energy normalized eigenstates, or exponentially small D outside the strip.

Combined with the existing spectral-pair endpoint cancellation, the hypothetical first crossing must satisfy
    |T int_(s0)^(s1) E_mu_s[G Sbar 1_(G'_s)] ds - log 2|
        <=1/250+o(1).
The sole unpaid part of this calculation is the signed endpoint-conditioned complete coherent score pairing. Even the exact norm W8a only gives Cauchy-Schwarz against the variance of Sbar, not the needed signed physical-volume scaling; bounded likelihood, cancellation of private conditional innovations and rare-sector removal do NOT prove a strict bound on this pairing. No claim of the uniform isotropic purity datum or P.410 forcing summability. Both Clay flags false, no additional mandatory terminal.

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python check_ym_thermal_signed_bridge.py: 2880 exact rational assertions PASS, executed blob 1af4bbf4b7af722f607db3b75a2c40e46788662a matched committed checker 36110c368f424ada92cb819fd808fa60ebeac339. Positive symmetric finite PSD stochastic comparators, literal half-history enumeration, two signed likelihood norms, insertion at every slice, conditional-score projection and exceptional Cauchy-Schwarz tested. Not continuous Wilson integration, independent analytical acceptance, formal kernel run, CI, master mutation or merge.


### W8 supplement — positive diagonal lift and linear rare-event cost for the actual spatial score

Preserve the stronger W8 signed half-history closure and its conditional interior-innovation cancellation. For the one-slice score only, on d/2<=delta<=d=1/256, the already-established 1/1024<=D<=1/500 gives an additional linear (rather than square-root) rare-event estimate. With v_s the Perron diagonal law and e_s the diagonal of the complete excited thermal mixture, the original periodic marginal is exactly pi_s=(v_s+D e_s)/(1+D). This follows from the positive trace decomposition applied to multiplication indicators, independent of eigenbranch choices. Thus dv_s/dpi_s<=501/500, de_s/dpi_s<=1025. On the SAME original two-copy history law mu_s, tilt only the first time-zero slice by these densities r_v,r_e; the resulting probability lifts V_s,E_s reproduce precisely the two spatial score expectations. These lifts use the original conditional periodic law given the slice; they are NOT the actual stationary or signed excited half-history closures of W8. Every history event and nonnegative inventory observable is dominated with the respective factor incurred once, not per factor. In particular for z_T=epsilon_T+eta_T and the common W6/W7 event G'_s,
    |(E_Es x_p-E_Vs x_p)-E_mu_s[1_G'_s (r_e-r_v)x_p]|<=1027 z_T.
Using separately normalized lifts conditioned on G'_s instead gives error <=2054 z_T (bounded-observable conditioning; for fine mesh both events have positive mass). Consequently the full signed integrated spatial score has exceptional error <=2054 T N_sp b z_T=o(T^-k) for every k. This is only a sharper bound for the spatial insertion; W8's exact signed half-history is the controlling geometry for conditional interior response. Both descriptions retain all high-energy and neutral excited modes. No additional terminal, and no identification of the two history extensions. The regular signed endpoint pairing remains unpaid: bounded relative densities by themselves do not bound its signed integral at physical-volume scaling. Both Clay flags false.

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python scripts/check_ym_spectral_exception_weld.py: 6000 exact Fraction assertions PASS, executed git blob 059e098f031996617c50ac2e7116208be064167d. Finite mixture/conditioning arithmetic, not Wilson integration or independent analytical/kernel acceptance. Attribution as W8, Johl Brown/DASHI source-specific combination, ChatGPT-assisted.


## 8 December 2026 — full thermal anchor curvature: actual Wilson signed loss is not monotone

Entry #1557 e39bfa6db7c892870d00a3af35a7f959d5bfb89e. Actual W7, pair-sector, W8 and its positive-diagonal lift all present, no duplication. Reuse SlabSameH §§24.1–24.3 exact SU2 fundamental plaquette spectral band, §25 temporal anchor and W3 signed purity flow. Johl Brown/DASHI, ChatGPT-assisted; standard trace divided differences / Riesz projection perturbation, Peter-Weyl, Haar character expansion, Bessel asymptotics, Wilson/Lüscher/Bałaban and BBLRSS v4 retain attribution; distinct JMD/meta-introspector/donor/reviewer attribution unchanged. This is a calibration of the ACTUAL complete signed coherent response, not a new receiver, and not an isotropic result.

### 1. Uniform thermal isolation of the complete lowest SU2 excitation band on the datum calendar

For fundamental SU2, temporal b->infinity with b=O(log T), original even cubic spatial side 2T, T even tending to infinity, temporal-only convolution C on the actual gauge-invariant boundary Hilbert space normalized by its trivial coefficient. Write t=I_2(b)/I_1(b), u=I_3(b)/I_1(b), q=t^4, F=3(2T)^3. By SlabSameH §24.1 the q-band consists of the F orthonormal fundamental plaquette characters. All other excited eigenvalues are bounded by r=max(t^6,u^4)<q. Indeed a nontrivial representation subgraph cannot have degree one at a gauge-invariant vertex, is simple and bipartite, and if it has at most five edges its only nonempty possibility with minimum degree two is a four-cycle: with five edges there are at most five vertices, four vertices support at most four bipartite edges, and five vertices would force a five-cycle. On a four-cycle the two-valent invariants force the same irrep throughout; if not fundamental, the eigenvalue is <=u^4. With six or more nontrivial edges each edge eigenvalue is <=t. For large b, q=1-6/b+O(b^-2), r=1-9/b+O(b^-2), so q-r>=c/b and r/q<=exp(-c/b), and r>=exp(-C/b).

Let E=3(2T)^3 be the original link count. The ungauged normalized one-link convolution has trace sum sum_j (2j+1)^2 r_j = k_b(1)<=C b^(3/2), by the Haar ball lower bound on the normalization. For any integer m>=1,
    Tr C^m <= [1+C b^(3/2) t^(m-1)]^E.
This follows by restricting the positive product convolution to its invariant subspace and by the one-link spectral upper bound t for all nontrivial irreps; no independent gauge-invariant excitation approximation. Choose m=ceil(A b log T) with A a sufficiently large fixed constant (use t<=exp(-c/b)). Then m<T for all sufficiently large T and Tr C^m<=2. If L_T denotes the complete higher-band trace at time T, excluding vacuum and the entire q-band, positivity implies
    L_T <= r^(T-m) Tr C^m <= 2 r^(T-m),
    L_T/q^T <= poly(T) exp(-c T/b).
Thus the ratio is o(T^-k) for every k along this actual calendar. Same bound at 2T using the SAME spatial side 2T. No use of the unknown interacting isotropic trace or physical mass.

### 2. The complete thermal second derivative, not just a selected low eigenbranch

Use the isospectral positive transfer A(s)=C^(1/2) exp(s B) C^(1/2), B=sum_p chi_f(U_p)/2, ||B||<=F. All derivatives here are at s=0, at fixed b and lattice; no claimed uniform Taylor radius. The vacuum eigenvalue and the q-band are isolated. Let L_T(s) be the trace of A(s)^T on the continuation of the remaining high spectral subspace. For an eigenbasis of C, with eigenvalues c_i, use the analytic function f(x)=x^T in a neighborhood of [0,r], zero in disjoint neighborhoods of q and 1. Trace perturbation gives
    L_T''(0)=sum_i f'(c_i) c_i (B²)_ii
        +sum_(i,j) f'^[1](c_i,c_j) c_i c_j |B_ij|².
Here f'^[1](x,y)=(f'(x)-f'(y))/(x-y), extended by f''(x) on the diagonal. This follows from the Riesz resolvent trace derivative of the analytic function on the disjoint spectral neighborhoods, or finite rank trace perturbation and trace-norm approximation: C trace class at every fixed cutoff, C^(1/2) Hilbert-Schmidt, A(s) and its bounded-order s derivatives converge in trace norm under finite-rank compression; the isolating contours stay away from the spectrum, and the estimates below make the sums absolutely convergent. The high-high summands are bounded in absolute value by T(T-1) max(c_i,c_j)^T |B_ij|². Sum separately according to which eigenvalue is larger, giving 2 T(T-1) ||B||² L_T. The high-to-vacuum/band terms and their transposes cost at most 2T ||B||² L_T/(q-r). The single sum costs at most T ||B||² L_T. Hence
    |L_T''(0)| <= [T+2T(T-1)+2T/(q-r)] F² L_T.
There is no inverse of a small spacing INSIDE the high spectrum. The vacuum-normalized higher-band trace L_T(s)/lambda_0(s)^T has additional second derivative term -T lambda_0''(0) L_T since lambda_0(0)=1, lambda_0'(0)=0 by the original centre grading. The existing vacuum coefficient lambda_0''(0)=F(1+q)/(4(1-q))=O(F b) is polynomial. Thus all higher-band normalized second derivatives, divided by q^T, are superpolynomially small in T. The exact trace first derivative at zero is zero for both T and 2T: a center flip on any chosen edge of a plaquette negates that insertion while commuting with C and the gauge projection. This proves vanishing termwise in the sum defining B, without needing a global sign flip of all plaquettes.

On the whole q-band the first-order matrix vanishes and the vacuum-subtracted second log-eigenvalue response from SlabSameH §24.2 is
    d_self I + Delta(12 I+A_adj),
where A_adj is the original plaquette adjacency (zero diagonal), Delta=b/84+O(1), d_self=-7b/60+O(1). Its trace is F(d_self+12 Delta)=F(11b/420+O(1)), strictly positive for sufficiently large b. Since first derivatives vanish on the band, its contribution to the second derivative of the actual vacuum-normalized excited trace is precisely T q^T times this trace. Consequently for D_T(s)=Tr[(A(s)/lambda_0(s))^T]-1,
    D_T(0)=F q^T(1+o(T^-k)),
    D_T'(0)=0,
    D_T''(0)=T F q^T(11 b/420+O(1)+o(1)).
The first display holds for every fixed k (constants depend on k); the second derivative error from the higher band has the same superpolynomial suppression after removing q^T. These are actual full thermal trace asymptotics of the temporal anchor, with multiplicities and the growing volume retained.

### 3. Sign of the actual purity response

On this SAME spatial torus delta_s=1-(1+D_(2T)(s))/(1+D_T(s))². The two excited traces have zero first derivative at zero and D_(2T)'' is suppressed by an additional q^T relative to D_T''. In particular D_T(0)=o(T^-k), delta_0=2D_T(0)(1+o(T^-k)). Exact differentiation gives
    delta'_0=0,
    delta''_0=2(1+D_(2T)(0)) D_T''(0)/(1+D_T(0))³
                   - D_(2T)''(0)/(1+D_T(0))².
Combining with the complete trace estimates,
    (d²/ds² log delta_s)|_(s=0) = (11/420) T b + O(T) + o(1).
In particular it is strictly POSITIVE for all sufficiently large T on the stated b->infinity calendar. Since the derivative is zero at s=0, each such finite actual Wilson theory has a sufficiently small positive spatial coupling interval on which the purity defect increases. This is an actual non-Abelian Wilson calibration, not a generic positive-matrix counterexample. No uniform radius of that interval, no estimate on the subsequent first-contact strip, and no failure of the isotropic mass gap is inferred. A proof requiring nonpositive signed loss everywhere from s=0 is incompatible with this calculation. The existing signed integral allowance and W8 regular endpoint pairing remain the appropriate quantities; the positive anchor curvature alone does not pay any upper bound on that integral. It is not another terminal or an assertion that the difficult physical crossover has been solved.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python /tmp/ym-anchor/check_ym_thermal_anchor_curvature.py: 1441 exact Fraction assertions PASS; git blob 04fc25a47e0e4cf7ab1c6e7eb325c09dfb21713f matched committed checker a0c953f021f1b21d06038fbeb3925bb73d8aebe4. Finite symmetric perturbation trace split, high-tail divided-difference bounds, normalization cancellation and rational coefficient arithmetic checked, not continuous interacting Haar integration or independent analytical/kernel acceptance. No CI/master edit/merge. Sole P0 remains complete signed physical decay / guarded P.410 budget with common positive physical exponent. Both flags false.


## 8 December 2026 — P0 proof-scope correction: actual isotropic endpoint, not an additional continuation invariant

Audit entry e946bdffb7fe8be5ef0d9ec746f3e24371021e4f. Preserve every existing W1–W8 identity, the fractional ascent, and the SU2 anchor curvature calibration. No new theorem receiver.

The actual condition for the optional v4 purity proof is the isotropic datum delta_b <= 1/256 (with the previously established fractional-ascent hypotheses and same original continuum source). The first-contact condition is only a sufficient METHOD of proving this: delta_s may rise above that threshold at intermediate s and return below it at b. In particular a first-contact exclusion is not necessary, and a first-contact obstruction would not refute the endpoint criterion. The exact signed integral in W3 must be evaluated over the original path, with all cancellations preserved, if using that route. Do not impose monotonicity, a strict sign at every s, or a separate bound on each of the normalized excited scores. W8's bound on G on the first-contact strip is not a bound outside that strip, and cannot be used there without proof. The denominator-free W6/W7 estimates apply on the full path with the actual W_s. No inference about the sign or magnitude of the surviving coherent term follows from removal of rare events.

The concrete unpaid producer is the full isotropic interacting fixed-physical-scale estimate, not another finite algebra identity. A source proof of the actual datum, or of the already-existing directly sufficient P.408 fixed-smear common-rate estimate on the same actor, is required. P.410's guarded initial and absolute sum of actual signed forcing is a selected sufficient constructive route, not a necessary consequence of a spectral gap; reverse transport of an endpoint estimate through the exact geometry is not automatic. In particular the forward cochain bound cannot be reversed by treating conditioning as an invertible map. Do not turn a successful direct P.408 proof into a failure because the stronger absolute P.410 sum has not also been proved. Conversely do not mark that sum proved merely from a direct gap or an exact telescoping identity. The selected full budget remains open.

Actual source recheck: master 78b77e939ce81ebdc958243e8294ac20bc1670af, #1536 884f78d425222f3f15248d851a1c1639303c7b5b, #1444 4091fb4db513dab8c6bace1f7b4e7fb6301e6884, #1291 e637a9a2725d54ae538f9cc8be342d12a4db8d17, #1567 e3d929edaf522797be542d8427043b53c6dc10fd. Actual master BalabanCutoffUniformPhysicalTransferGapMasterExact and BalabanUniformTerminalMinusLossGapExact still consume a common floor or terminal-minus-loss inequalities. Actual master/#1536/#1444 BalabanLiteralTwoWilsonCMP116ConnectingTailExact still consumes chargeSumBelowPhysicalRootedShell (#1536/#1444 blob 8138d575d42816e5d89e52fa0570cbf644e3a2e1). Older high-beta weak-coupling constructions are present, not missing as a topic; the physical connected tail is not inhabited in the inspected owners. The pinned donor 3456e5e7 EveryPhase Extension/Light/Decay/Vacuum gives reconstruction, low-energy O(u²), inverse-square heat and unique zero-energy vacuum, not exclusion of a positive interval. No new physical upper bound obtained in this audit. Neither Clay completion flag is promoted. No local regression, continuous integration, kernel acceptance, CI, master mutation or merge in this scope correction.


## 8 December 2026 — paired two-torus normalization on the actual averaged relative fibre

Entry #1557 b11f840d73349e569fa789e3347c5a59dd757753; reuse WholeCut §§26–27,42,44 and native compact path-filling/halo owners, not a new RG map. User's paired shorter/doubled torus instruction: cancel matched local normalization and calculate only the period-sensitive relative response, keeping the complete retained interaction. Johl Brown/DASHI, ChatGPT-assisted; standard covering-space cut and join, mixed log partition differentiation, strongly convex covariance localization and Wilson/Bałaban prior art retained, separate JMD/meta-introspector/donor/reviewer attribution. Tomboulis arXiv:hep-lat/0409019 and arXiv:hep-lat/0702015 concern matched/twisted decimations and effective-action correspondence; the sheet exchange here is a permutation of relative integration variables, not a gauge-centre vortex. No external confinement claim imported.

### A. Actual first averaged relative source on two temporal sheets

At the first dyadic averaged step use the actual finite-scope chart action S_ch(Q,V)=beta s(U(Q,V))-log j(Q,V) of WholeCut §§26,27.2,42, including all Haar/pivot factors and original tree normalization. Choose original compatible even side lengths with temporal coarse period L sufficiently large, spatial coarse side 2L. Use a fixed smooth retained Q on the shorter torus and its identical pullback on the double cover. In the regular proof use the small global chart of §44; for compact halo use the globally sufficiently smooth curvature admission of §42. The two sheets are two copies of the actual relative variable inventory, each in its own Haar coordinate; identical retained Q on each sheet is essential. Normalized Haar or its exact fixed-log density is the reference. All retained Q-only factors must also be lifted with multiplicity two.

Select two complete temporal cuts A,B at shortest temporal distance floor(L/2), each aligned with the coarse chart and with disjoint padded stencil collars. The local chart factors are attached by their literal lifted stencil, including the inverse pivot and Jacobian. A switch exchanges the sheet index of all arguments on the opposite side of that cut. For a local stencil meeting a cut, choose its anchor lift and all its other arguments by the same covering lift; the sum over the two anchor sheets makes the choice immaterial. This operation is just the local pullback of the factor to the cover. No factor meets both collars. Thus the four actions on the common two-sheet product domain satisfy exactly S_ab=S_00+a V_A+b V_B for a,b in {0,1}, V_A=S_10-S_00, V_B=S_01-S_00. Each V is a sum of original changed local factors, not a derivative of an effective coupling. The same statement holds for a common product of identical per-relative-block restrictions. The zero-switch graph is two shorter tori; either single switch makes the actual doubled temporal torus; both switches are removed by exchanging the two sheets on the intervening temporal interval. These permutations preserve the original normalized relative Haar and the product fixed-log domain; any independent gauge-tree Haar factors count identically. Therefore f_00=f_11=2 log Z_rel,L(Q), f_10=f_01=log Z_rel,2L(Qtilde). No equation for two arbitrary independent retained configurations is asserted.

For u,v in [0,1] define the literal interpolated conditional action S_uv=S_00+u V_A+v V_B. It is the convex combination of the four exact corner actions, with coefficients (1-u)(1-v),u(1-v),(1-u)v,uv. All factors remain real; no alternate physical source is asserted at intermediate u,v. Bounded finite compact integrals give exact mixed derivative d_u d_v log Z_uv=Cov_uv(V_A,V_B), no direct mixed derivative. Thus

    2 log Z_rel,L(Q)-log Z_rel,2L(Qtilde)
       = (1/2) int_0^1 int_0^1 Cov_uv(V_A,V_B) du dv.      (paired.1)

The same formula holds for the actual fixed identity-log restricted integrals. This is the mixed, signed connected normalization, not the sum of absolute extensive pressure corrections.

### B. Actual regular relative contribution: exponential physical-period suppression

On the original fixed log balls, use normalized coordinates a=V_log/g, g=beta^-1/2, retaining the log Haar density. WholeCut §§27.2,44 give uniform positive lower Hessian and finite-range bounded upper rows on the entire product ball for each of the four corners, because each is an original periodic chart or a sheet permutation of it. The common domain is unchanged; the Hessian of S_uv is their convex combination and therefore has the SAME lower bound m>0. The union stencil graph still has bounded degree and range in the base-torus distance, with at most twice the base number of blocks per ball. Its weighted Hessian rows are uniformly bounded in that distance, independent of u,v. The §44.4 weighted gradient covariance proof thus applies directly on this common product of convex balls. Smooth convex block barriers commute with the scalar site weights and preserve the lower bound and conjugation error, so the hard-ball restriction is legitimate. No probability of simultaneous global goodness is required within the actual restricted integral.

For completeness, for scores F,G supported in separated collars, use diagonal weights exp(mu d(i,supp F)) on the gradient evolution; for mu small the conjugation error of the Hessian is <=m/2 by finite range and uniform row/column bound. The reversible covariance integral and the gradient energy estimate give |Cov_uv(F,G)|<=C exp(-mu dist(supp F,supp G)) ||grad F||_2 ||grad G||_2, with gradients in a coordinates. This is the existing §44.4 argument with the two-sheet base metric; the ball barrier contributes only nonnegative diagonal Hessian. Scores from the local source factors have |D_a factor|<=C sqrt(beta) (the bounded chart and log Haar derivatives before normalization are O(beta)). Each gradient block of V_A or V_B sees O(1) such factors. Each collar has O(L^3) blocks. Therefore ||grad V_A||_2 ||grad V_B||_2<=C beta L^3; their support distance is floor(L/2)-O(1). The actual paired regular winding error is

    |2 log Z_rel,L^reg(Q)-log Z_rel,2L^reg(Qtilde)|
       <= C beta L^3 exp(-c L).                          (paired.2)

This is a bound on the log normalizations themselves, not a jet bound or Gaussian reference. It holds for the admitted first regular fibre and every beta sufficiently large. On the original fixed physical datum L=T/2, beta=O(log T), it vanishes faster than any power T^-1.

### C. Compact restoration on matched smooth backgrounds by the existing halo proof

The same seam interpolation admits the actual fixed-buffer compact estimate of §42 if one uses base balls containing BOTH sheet inventories (the buffer radius is fixed, smaller than a quarter of L). On each corner this ball lifts to two disjoint copies of the same local ball after a sheet permutation, even across a seam. Use the literal affected-factor sum for that corner, including all incident local actions; its lower c1 D_r and upper c2[D_r(V')+T_r+eta |B_(r+c)|] in §42.1 are unchanged except that D_r,T_r now sum over both sheets and the ball size has a factor two. The same candidate replacement V' in the common ball is admissible on all corners: the bound holds for every such product identity-ball value, not a special corner-specific minimizer. The convex combination has the same inequalities, and its bounded log-Jacobian costs are uniform. Choose the smooth curvature threshold eta smaller if necessary for the doubled fixed buffer. The compact conditional tail proof of §42.1 then applies literally: compact polynomial ball size gives a common radius with T_r<=delta D_r; integrate the denominator over the common smaller identity neighbourhood on both sheets. Arbitrary product masks can be retained, though they are not needed here. This proves uniform conditional bad-block probability <=C exp(-c beta) and joint sparse bounds by packing disjoint base buffers. All fixed bounds are independent of u,v and volume.

For the holed-good-box step of §27.2/42.2 freeze the same union bad halo in the base metric on both sheets. Each corner's free domain then has good padded neighbourhoods in its own lifted graph, so the corner Hessians have the inherited arbitrary-holed-box lower bound; convex combination preserves it. Their local ranges, upper rows and derivative bounds remain uniform. The two-copy unordered orientation calculation uses identical product Haar reference and the same real finite-range action S_uv on each sample. Its global exchange symmetry is unchanged, and the fixed-range all-frozen factors and exponential weighted Neumann bounds on good-box boundary responses are precisely the inputs of the existing anchored rectangular-release/halo estimate. The base graph has only a fixed doubling of local block types and polynomial ball counts; the chain entropy constants change by fixed factors, absorbed by increasing the weak-coupling threshold. Thus the proof of §27.2/42.2, with the sparse probability just established, yields |Cov_uv(F_X,G_Y)|<=C M_F M_G exp(-c d_base(X,Y)) for fixed-size bounded local stencils, uniformly over u,v, on this matched smooth Q compact conditional. This extends the inherited halo calculation to this specified seam interpolation; it does not use the original-law annealed estimate for a different measure. As with that inherited analytical proof, independent review of the good-box/halo argument remains required.

Each changed local factor in V_A,V_B is supported on a fixed stencil of the two-sheet union graph and has sup/first derivative caps C beta (including original log j). There are O(L^3) such terms per seam. Apply the preceding bound to every pair of local terms and sum their already connected covariances. Equation (paired.1) now yields

    |2 log Z_rel,L(Q)-log Z_rel,2L(Qtilde)|
       <= C beta² L^6 exp(-c L).                          (paired.3)

This is the full compact first-step conditional normalization on matched sufficiently smooth Q, retaining all relative modes and exceptional configurations; it is not obtained by estimating the two extensive compact-restoration errors separately. On the logarithmic physical datum the right side is superpolynomially small. Constants may depend on G and admitted first chart. The conclusion is conditional on the inherited §27.2/42 analytic estimates, as in their source. No new independent analytical or formal acceptance asserted.

### D. Exact boundary of the whole-interaction payment

This supplies the paired normalization contribution at the first admitted relative integration, not the original purity datum. The actual longer torus integrates over independent retained values on its two sheets. A bound at the diagonal Qtilde does not give a bound on that full retained integral, which can be supported off the diagonal. For arbitrary retained backgrounds the actual smooth-chart condition is not guaranteed. The bound (paired.3) cannot be summed uniformly through a growing number of blocking scales using fixed-depth constants. To implement the user's finite physical interaction plan, retain the complete effective interaction on both tori and establish the same-source common local action approximation on ARBITRARY actual retained backgrounds in an integrated or normalized sense, with uniform generated-shell localization and its explicit cutoff-uniform constants. Then the period-sensitive relative estimate can be used at h_j in the geometric winding sum; its current first-step constants do not prove that premise. The remaining terminal retained integral still needs actual nonperturbative evaluation/upper bound, including neutral and winding channels. A finite number of coarse variables is not a finite known interaction without controlling the eliminated integral.

Do not replace the full partition ratio by (paired.3), impose a matching retained background as a physical constraint, or treat a local pressure-density error as small in the physical volume. Do not demand a stronger whole-path crossover invariant. Original P.408 common physical rate remains the goal and P.410 remains the selected sufficient budget. No new conditional receiver, new finite matrix regression, kernel, CI, master change or merge. Both Clay flags false. No new positive physical exponent.


## 8 December 2026 — all-depth flat winding sum and actual off-diagonal seam interaction

Entry #1557 3f1610eca79cd07b5cd01af0be5a81aa4dfe7d15. Reuse the immediately preceding paired.1–3, WholeCut §§27,42,44,46,48,53,57, [actual all-depth Gaussian Schur §4](YMClayAveragedGaussianAllDepthFederbushQuantumWeld20261203.md), and [actual full weighted locality §2](YMClayAveragedWeightedLocalityOrderedSchwinger20261204.md). Johl Brown/DASHI, ChatGPT-assisted; Wilson/Lüscher/Bałaban original gauge source, standard deck character decomposition, analytic functional calculus and Fourier aliasing (Trefethen–Weideman, The Exponentially Convergent Trapezoidal Rule, SIAM Review 56 (2014), doi:10.1137/130932132), and prior paired seam/conditional covariance arguments retain their attribution; preserve distinct JMD/meta-introspector/donor/reviewer provenance. No claim of priority for the tools or an external confinement theorem. This pays the flat Gaussian part at all depths without assuming an interacting relative gap.

### E. Uniform all-depth flat determinant winding: actual Schur symbol, not a finite stencil assumption

Use the actual successive flat averaged relative Hessian H_j(p) of the above two donors on the fixed next-step relative-coordinate types (including fixed colour multiplicity). At each dyadic depth j the real symbol has common m I <= H_j <= M I with m>0, and a common bounded holomorphic strip by weighted locality §2 and the finite-stencil relative tangent attachment. The symbol on each compatible finite torus is the sampling of this SAME symbol, by the exact periodic alias/Schur construction; spatial sizes 2L and temporal L versus 2L refer to the relative-coordinate cells at this stage. Use the identical flat retained background and the same normalized Gaussian coordinates and determinant multiplicities. Gauge/constant retained modes are not inverted.

By the uniform strip derivative bound, shrink the strip once so that ||H_j(p+iy)-H_j(p)||<=m/2 for all j. Thus the Hermitian part is >=m/2 throughout it, and ||H_j||<=C. The principal matrix logarithm is analytic and uniformly bounded there: the integral log H = int_0^infty [(1+t)^-1 I-(H+tI)^-1] dt is norm convergent, uniformly at both ends by accretivity and the resolvent identity. Hence f_j=tr log H_j is a periodic bounded analytic scalar with common Fourier estimate |fhat_j(n)|<=C exp(-sigma |n|_1), by translating each contour in the sign of n. The fixed number of coordinate types is absorbed in C. This avoids a false assumption that the generated flat Hessian remains finite range after repeated elimination.

Let V_L=(2L)^3 L. Exact summation of the absolutely convergent Fourier series over the momentum grid gives
    Tr log H_(j,L) = V_L sum_(u in Z^3,v in Z) fhat_j(2L u,L v).
On the doubled torus the same formula has prefactor 2 V_L and last argument 2L v. For Gaussian normalization (all field-independent per-coordinate factors, including the common beta factor, cancel),
    psi_j^G(L)=2 log Z_(j,L)^G-log Z_(j,2L)^G
              = -V_L sum_(u in Z^3,v odd) fhat_j(2L u,L v).
This is the exact odd-winding projection for the actual flat relative shell. Equivalently the deck translation J has eigenspaces +/- on the double cover; their Hessians are the periodic and antiperiodic H on the smaller geometry, and psi_j^G=(1/2)(log det H_- - log det H_+). Do not use this two-sector diagonalization for arbitrary independent retained sheet fields.

Geometric summation yields |psi_j^G(L)|<=C_0 L^4 exp(-sigma L) with depth-independent constants for L>=1 (enlarge C_0 using the uniform spatial and odd temporal geometric tails). This pays the entire eliminated flat Gaussian winding sum: if the final eliminated dyadic level has temporal cell count R>=1, all previous counts are 2^k R and
    sum_j |psi_j^G(L_j)| <= C_0 sum_(k>=0) (2^k R)^4 exp(-sigma 2^k R)
                         <= 2 C_0 R^4 exp(-sigma R)
whenever sigma R>=log 32, since the successive-term ratio is <=16 exp(-sigma R)<=1/2. The result is uniform in the number of compatible UV scales, for each fixed G, with constants inherited from the actual flat symbol proof, not numerical constants asserted without evaluation. For any positive allocated pressure error choose R sufficiently large once; physical h=tau/R is then fixed independently of microscopic a. This is the Gaussian REFERENCE part of the generated integration; the determinant on the nonlinear saddle and the full Haar/relative conditional correction are not estimated by replacing them with this reference. Flat field-independent factors cannot determine the retained physical mass.

### F. First-step off-diagonal four-corner conditional seam estimate on jointly admitted backgrounds

In paired A use arbitrary two retained fields Q=(Q_0,Q_1) in the common two-sheet chart, not necessarily equal. Keep Q fixed in the four literal chart actions S_ab(Q,V)=S_00+a V_A+b V_B, including original Jacobians and retained-only factors. Here the chart/inventory is required to be compatible with the seam lift; all factors have the first-step fixed support and disjoint seam collars. The corner actions correspond to two independent retained configurations on the actual short/long graphs, as determined by relabeling. Let f_ab(Q)=log int exp(-S_ab(Q,V)) dV. The conditional mixed difference
    M(Q)=f_00(Q)+f_11(Q)-f_10(Q)-f_01(Q)
        = int_0^1 int_0^1 Cov_(u,v,Q)(V_A,V_B) du dv
is exact wherever that chart is used. There is NO pointwise identity f_00=f_11 or f_10=f_01 for general Q. The sheet permutation also moves retained coordinates. Only their full integrals have the corresponding equality.

Suppose ALL FOUR corner retained configurations meet the original regular chart conditions, not just the two unswitched sheets. They may be distinct. All corner Hessians on the common fixed product log balls obey the inherited lower bound and finite-range row caps, hence so does their convex interpolation. The identical weighted gradient covariance argument of paired B gives
    |M_reg(Q)| <= C beta L^3 exp(-c L).
If all four corner retained configurations meet the inherited compact smooth-curvature admission, the two-sheet union-buffer energy-bracket and good-box proof of paired C apply with the SAME bounds: each corner has its own admitted retained values, but the energy lower and replacement upper bounds in the common relative identity balls are uniform, not dependent on equality of sheet fields. The union-stencil graph and sparse-halo entropy change by only a fixed multiplicity. Thus, subject to the same inherited compact halo proof,
    |M_compact(Q)| <= C beta^2 L^6 exp(-c L)
on this jointly admitted off-diagonal class. This extends the first-step nonlinear mixed-normalization estimate beyond the diagonal. Joint admission across switched seams is essential; smoothness on each unswitched sheet alone does not imply it. No uniform estimate on arbitrary rough fields is claimed.

In particular, the local normalizations from the two short tori cannot simply be doubled pointwise to estimate the long one. Write z_ab=exp f_ab and Z_ab=int z_ab dQ in the common normalized retained reference. For the exact full chart, Z_00=Z_11=Z_short^2 and Z_10=Z_01=Z_long by the simultaneous retained and relative sheet permutation. Put A_i=int sqrt(z_ab z_(1-a,1-b))/Z_ab, where i=0 for 00,11 and i=1 for 10,01. These affinities are <=1. The exact pointwise relation sqrt(z_10 z_01)=sqrt(z_00 z_11) exp(-M/2) gives
    psi = log(A_1/A_0) - log E_(g_0) exp(-M/2),
where g_0 is the probability density sqrt(z_00 z_11)/(Z_00 A_0). This is an accounting check, not another criterion: the retained affinity ratio is the actual coherent seam effect, and the relative error is weighted by the actual overlap. Even M=0 does not bound the ratio A_1/A_0. The affinities can be tiny because of local seam correlations; estimating each separately as near one is not required or justified. Do not use typicality under the original unswitched law to assert typicality under g_0, or bound an extensive global action by the probability of one local bad patch. The exact physical objective is still the original partition ratio.

### G. Full isotropic seam interpolation, with the conditional error and coherent source separated on the same law

On the original product Haar Wilson links (before a relative chart, so there is no smoothness admission), choose two time cuts at separation floor(L/2) with disjoint plaquette stencil collars. Label the two original short copies and switch sheet labels of the crossing arguments of each temporal plaquette at a cut. Temporal crossing links retain the label of their starting slice; the ending spatial link uses the switched label. The opposite seam switch is the inverse of the same permutation. The four corner Wilson graphs are exactly two short copies for 00 and 11 and a doubled torus for 10 and 01. At 11 swap all link variables anchored on the intermediate time interval, including temporal links according to their start; this preserves product Haar. Spatial plaquettes are unchanged. For the two separate seam score sums V_A,V_B the action is S_uv=S_00+u V_A+v V_B; this is a real positive-density interpolation on the original product domain, not a claim of gauge invariance at fractional seam switches. Retain the original isotropic coefficient throughout. Both seams are present in the same law; no coupling-path continuation or W8 strip norm is needed.

Consequently the actual physical pressure is
    psi = (1/2) int_0^1 int_0^1 Cov_(u,v)(V_A,V_B) du dv.
This is a full original Wilson identity, not a relative Gaussian approximation. On ANY common actual retained sigma field C obtained by exact disintegration of that domain, apply total covariance, with both conditional expectations in the same interpolated law:
    2 psi = int int [ E Cov(V_A,V_B | C)
                  + Cov(E[V_A|C],E[V_B|C]) ] du dv.
The first term is the actual conditional connected normalization; the second is the surviving coherent response, including all neutral modes. If using a fixed relative chart with parameter-independent coordinates and Jacobian the conditional term equals the corresponding mixed log normalization differentiated at fixed retained Q. A moving chart requires its Jacobian and coordinate derivatives instead; no fixed-chart assertion through arbitrary seams.

The existing paired E pays the flat Gaussian reference uniformly, and F pays the first nonlinear conditional mixed term on the jointly admitted class. To close the actual endpoint, the sum of the two displayed integrated contributions must be <=2 log(256/255), with the existing fractional-ascent source/limit hypotheses. This is the SAME purity datum, not a requirement for individual signs, absolute character costs or a new proof receiver. In particular a finite physical terminal contraction has to include the original conditional seam scores and the actual coherent covariance under the interpolated retained law, or evaluate the original partition ratio directly. Existing WholeCut §46 local smooth-patch probability is on the original law, at patch radius O(log beta); it cannot be used as a uniform physical-size patch admission or transferred without proof to this seam-interpolated law. The actual missing estimate is the uniform interacting rough/off-diagonal correction and coherent physical seam response, or the existing directly sufficient P.408 same-source marked rate. The optional stronger P.410 forcing sum is not inferred.

No new finite matrix regression or independent analytic/formal acceptance asserted. Flat winding sum is source-derived from the existing analytical bounds; the first-step off-diagonal conditional extension inherits their unreviewed compact halo assumptions. No uniform all-depth nonlinear estimate, actual terminal compact contraction, physical exponent, kernel run, CI, master mutation or merge. Both Clay flags remain false.
