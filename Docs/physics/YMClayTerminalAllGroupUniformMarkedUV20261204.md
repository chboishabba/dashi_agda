# Terminal P0: actual all-group coupling-uniform microscopic marks and exceptional connecting contributions

2026-12-04. Starting #1557 0141bab095037a205ae8b925da1729bf083024d1; checked #1536 de3fefc9, #1444 269a096d, #1551 732ccb66. This is an actual quantitative original-measure estimate, not a new conditional transfer or reconstruction architecture. Both Clay flags false.

## 1. Ownership, published donors and scope

Existing YMClaySU2OriginalWilsonUniformPlaquetteDeficit20261109 and YMClayOriginalWilsonSparseChessboard20261120 give the pressure and reflected 24-class joint deficit estimates with a log beta loss. YMClayNativeGaugeReplicaWeakCouplingCurvature20261202 transports fixed-threshold exceptional contours to actual effective laws. YMClayOriginalWilsonBadSectorTwoMarkW3SourceStability20261122 gives bounded-mark bad-sector comparison. YMClayTerminalMetricSourceHalfCylinder20261204 gives actual ten-component metric marks. The finite polynomial noncollapse lower bound 79836301 is not coupling-normalized uniform. Retain all of those; improve their actual estimates on the original law.

The gauge-fixed partition stability method is prior art: Faria da Veiga and O'Carroll, On Yang-Mills Stability and Plaquette Field Generating Functional, arXiv:2005.00899; On Yang-Mills Stability Bounds and Plaquette Field Generating Function (2025), https://www.sciencedirect.com/science/article/pii/S0034487725000357. The recent public note https://arivero.github.io/navstokgap/notes/dobrushin-uniqueness-wilson.html, section "A matched upper bound for a local plaquette", explicitly gives the same periodic maximal-tree lower/temporal-peeling upper pressure ratio with log(beta)/L bounded and an SU(N) single plaquette moment. We do NOT claim this pressure argument is novel. Here extend the repository's existing joint reflected-source bound and actual metric marks to all fixed compact connected simple groups, give a direct coherent-neighborhood lower variance estimate, and control renormalization-polynomially weighted connecting exceptional events. No reliance on that note's further claimed continuum source estimates; they require their own verification. Standard closed-cube chessboard theorem as in the existing owner (Biskup arXiv:math-ph/0610025, Theorem 5.8); use dyadic tori if restricting the reflection construction to dyadic dissemination.

Let G be a fixed actual compact connected simple group, d=dim G, rho a faithful unitary representation of dimension n, normalized matrix norm ||X||²=Re Tr(X†X)/n. Write s(g)=||rho(g)-I||²/2. Work on original periodic L^4 tori, even L>=4 reflection-compatible (dyadic sufficient), V=L^4, P=6V, beta>=2, and H=sup log(beta)/L<infinity. All constants may depend on G,rho,H, not beta or L. This condition holds, for example, on a physical volume bounded below and beta=O(1+log(1/a)); the actual AF trajectory is NOT proved by imposing it. No claim for fixed L with beta->infinity or for arbitrary fixed boundary data.

## 2. Match the actual pressure exponents before taking the ratio

Faithfulness and compactness imply the unique zero of s is the identity. In a small exponential chart s(exp X)=||d rho(X)||²/2+O(||X||^4) with positive quadratic form; normalized Haar has smooth positive chart density. Hence there are 0<h<=1<=B finite such that for beta>=2,
    H_G{||rho(g)-I||<=beta^-1/2} >= h beta^(-d/2),
    int exp[-(beta/2)s(g)] dH_G(g) <= B beta^(-d/2).
Proof: restrict a fixed-radius scaled exponential ball for the first; bound by a Euclidean Gaussian in the small chart and exponentially suppressed complement for the second, enlarging B over the bounded beta interval if needed. These statements use the actual compact group, not a rational finite subgroup.

Write Z(beta)=int exp[-beta sum_p s(U_p)] product dH. Gauge-fix any maximal tree, rooted at one site. The map from tree links to vertex gauge transformations and remaining transformed links is a bijective triangular product-Haar coordinate change by repeated left/right invariance (the existing gauge/Haar owner). Gauge-invariant weight depends only on remaining 3V+1 independent Haar coordinates. Restrict each of these to the preceding ball; tree edges are identity. Every plaquette has chord norm <=4 beta^-1/2 by telescoping unitary products, so s<=8/beta. Thus
    Z(beta) >= exp(-48 V) (h beta^(-d/2))^(3V+1).
For an upper bound on Z(beta/2), drop all nonnegative plaquette deficits except temporal plaquettes between t and t+1, t=0,...,L-2. Hold temporal links fixed. Integrate spatial links from the last slice backward: each remaining last-slice spatial edge is in exactly one retained temporal plaquette, and its integration is a single Haar integral of exp[-(beta/2)s], by bilateral invariance/inversion. Initial-slice links and temporal links integrate to one after peeling. Therefore
    Z(beta/2) <= (B beta^(-d/2))^[3(L-1)L³].
This is the actual original action; no factorization of the full interacting weight is assumed. The two pressure exponents have mismatch 3L³+1, not O(V).
Consequently
    log[Z(beta/2)/Z(beta)]/V <= J,
    J=48+3 log B-4 log h+2d H.
Indeed (d/2)(3L³+1)/V <=2d/L, and 3V+1<=4V. This pays the missing uniform ratio in the existing joint chessboard estimate, not merely a bound on one free energy.

## 3. Joint exponential moment with NO log beta cost per plaquette

Reuse the actual coordinate site-reflection half-square (all four directions), orientation and two transverse parity classes from YMClayOriginalWilsonSparseChessboard20261120. There are 24 classes; in each class the reflected unit-cube marks disseminate V copies over V/4 distinct plaquettes with multiplicity four. The standard chessboard inequality on closed cubes applies to their shared boundary links under the already-described site-plane conditioning. For distinct marks in one class A_c, with t<=1/8, full dissemination of exp(t beta s) replaces at most half of the original action, so its normalized expectation <= Z(beta/2)/Z(beta). The V-th root chessboard bound gives
    E exp[t beta sum_(p in A_c) s_p] <= exp(J |A_c|).
For any finite set A of distinct plaquettes, Holder over 24 classes with t=24 theta, theta=1/192, yields
    E exp[theta beta sum_(p in A) s_p] <= exp[J |A|/24].
No independence assumption on plaquettes or separate normalization. Empty classes contribute one. The coefficient J/24 is from the Holder root, not J multiplied by volume. Thus for every integer k>=1,
    E (beta s_p)^k <= k! theta^-k exp(J/24).
The old joint moment had O(log beta) in its exponent per mark. This one is genuinely uniform on the stated schedule for every fixed group. All fixed finite mixed absolute moments are bounded by Holder. This does not establish summable correlations or fixed physical-support field distributions.

## 4. Actual ten-component microscopic metric/stress and source-force bounds

Use the previous exact rooted metric Gram Gamma, with diagonals E_I equal to the four-plaquette average. Its PSD gives |Gamma_IJ|<=sqrt(E_I E_J)<=(E_I+E_J)/2. The actual metric mark T_lat_{mu nu}=(Tr Gamma/2) delta_mu nu-sum_alpha Gamma_mu alpha,nu alpha thus obeys, for every one of the ten components,
    |T_lat_{mu nu}(x)| <= (1/2) sum_I E_I(x)
                         = (1/8) sum_(24 rooted plaquettes) s_p.
For diagonal entries this follows by the signed half-energy formula. For off-diagonal entries the two mixed terms use four distinct plane indices, and the displayed PSD bound gives the same result. At L>=4 the 24 plaquettes are distinct. Hence
    E exp[8 theta beta |T_lat_{mu nu}(x)|] <= exp(J).
This directly bounds all fixed-order moments of the metric source insertion beta T_lat on the original Gibbs law, and finite mixed moments with beta s and other such marks. Centering costs only a fixed factor via the triangle inequality. It covers the actual quantum finite generating function derivatives in a nonzero finite-mark complex neighborhood (use Holder or joint support multiplicities; no thermodynamic generating function claim). It does NOT bound the physical field a^-4 beta T_lat, nor remove operator mixing, trace anomaly or contact counterterms. The tensor is still the bare metric-source insertion.

An additional elementary actual conditional estimate, independent of the pressure schedule: let X be a left-invariant unit tangent (matrix norm convention above) on an INTEGRATED link e in the original conditional Wilson law, all other links held fixed or some integrated. Write S=beta sum s, Z_e=X S. The second derivative |X² S|<=6 beta since e belongs to six plaquettes and the normalized trace Cauchy bound on the two-generator insertion is <=1. Compact Haar integration by parts on that link gives
    E[Z_e^(2k)] = (2k-1) E[Z_e^(2k-2) X² S]
    <= (2k-1)!! (6 beta)^k
for all k>=1 by induction. This holds for arbitrary frozen exterior and all integrated links (or fewer incident plaquettes at a boundary), with the original law and no smooth-field condition. Thus the normalized force beta^-1/2 X S has uniform conditional even moments. The identity and method are standard Haar Schwinger-Dyson, also used in the cited recent note. These are not bounds for derivatives with respect to FIXED boundary links in the slab Hessian, and no physical propagator is obtained by this identity.

## 5. Actual two-sided coupling-normalized local variance (all groups)

Choose an original plaquette p and a link e on it. Conditional on the other links, orient the six incident plaquettes as g V_j where g is the variable link (use inversion/cyclic permutation as needed since s is real class/inversion invariant). Set u=g V_1 for the chosen p, and A_j=V_1^-1 V_j (A_1=1). The conditional density is proportional to exp[-beta sum_j s(u A_j)] dH(u).

Fix R large depending only on J and theta so that 6 exp(J/24-theta R)<=1/2. By the actual uniform moment and union bound, with probability at least 1/2 all six incident deficits are <=R/beta. On this event the frozen exterior staples necessarily satisfy
    ||rho(A_j)-I|| <=2 sqrt(2R/beta)
by unitary product triangle. Let C be this exterior-measurable event; its probability is >=1/2. We do not condition on the interior event as if it were exterior-measurable.

For sufficiently large beta use two scaled exponential-chart subsets u=exp(X/sqrt(beta)): a ball ||d rho X||<=1/4 and an annulus 2<=||d rho X||<=3. In these bounded scaled sets, beta s(u) is between ||d rho X||²/4 and ||d rho X||² for all sufficiently large beta, by the uniform quadratic expansion. Thus the first subset has beta s(u)<=1/16 and the second beta s(u)>=1, a fixed separation 15/16. Each subset has Haar mass >=c_i beta^-d/2 with c_i>0. On C and either subset, the six terms beta s(u A_j) are uniformly bounded above by a fixed constant K_R (the chord triangle and bounded scaled X); the normalizing denominator is <=int exp(-beta s(u)) dH<=B beta^-d/2. The actual conditional law therefore gives both subsets probabilities >=p_i>0 independent of beta,L and every exterior in C (e.g. p_i=c_i exp(-K_R)/B, decrease if needed).
Using the independent-copy variance identity for the conditional scalar, 
    Var(beta s_p | exterior)>=p_0 p_1 (15/16)^2  on C.
Total variance gives
    0<c_{G,rho,H} <= Var(beta s_p) <= 2 theta^-2 exp(J/24)
for sufficiently large beta, uniformly over admitted periodic volumes. At bounded beta>=2 the previous fixed-beta conditional positive lower bound, on a compact beta interval, fills in the range if desired. The same finite boundary OS squared norm is this variance when p is spatial on the site-reflection plane. This improves the previously polynomial bare lower bound to the correct beta^-2 scale for the bare variance, but it is NOT the continuum renormalized separated Gram floor. A sharp microscopic boundary test can have its entire normalized weight escape to UV energy. No inference of fixed physical excited spectral weight.

## 6. Actual connecting exceptional terms with polynomially growing marks

Take bad plaquette event s_p>=u/beta with u a fixed large number (not a fixed bare deficit). From section 3, every specified set of m distinct plaquettes all bad has probability <= exp[-m(theta u-J/24)]. For plaquette adjacency by sharing a link, maximum degree <=4*5=20. A path spanning physical separation R requires at least m_R>=max(1,floor(R/(2a))-1) distinct plaquettes with a conservative support-distance convention; choose shortest self-avoiding path in the bad component. For a starting set of N_X plaquettes, union bound over paths gives
    Pr(B_XY) <= min(1, N_X sum_(m>=m_R) 20^(m-1) exp[-m(theta u-J/24)]).
For u chosen so theta u-J/24>=log 40, the bound is <=2 N_X 2^-m_R (a deliberately looser constant). In a fixed physical compact support N_X grows at most polynomially in 1/a. This is an ACTUAL positive connecting exceptional-event estimate at the natural coupling-normalized microscopic threshold, on the fully interacting all-group original law, not an assumed polymer activity.

Let F_1,...,F_k be any fixed finite collection of elementary normalized energy/metric marks from sections 3-4, including their centered versions, or finite sums of them with absolute coefficient sums bounded by a fixed power of 1/a and beta. Their L^(2k) norms are bounded by the same polynomial factors using Minkowski/Holder. For the actual same-law exceptional signed contribution,
    |E[1_B product_i F_i]|
       <= Pr(B)^(1/2) product_i ||F_i||_(2k).
At a fixed positive physical separation this vanishes faster than any power of a, if the coefficient growth is polynomial in 1/a and beta and beta=O(1+log(1/a)) (or other growth absorbed by m_R). This pays connecting exceptional EVENT contributions for these physically rescaled lattice marks, not only unit-bounded Wilson words. The same estimate applies to centered two-copy terms by Holder on the independent product law, with union of bad paths handled by assigning bad plaquettes to copies (cost 2^m, increase u so theta u-J/24>=log 80). For a conditional-on-good comparison on the original law, if p=Pr(B)<=1/2 then for any L² mark W, |E W-E[W|B^c]|<=2||W||_2 sqrt(p) by splitting the event and using Cauchy-Schwarz. Apply this to each product in the finite cumulant polynomial; fixed-order marked differences have the same square-root tail with finite polynomial norm prefactor. No need to assume nonnegative signed cumulants.

This is genuine physical-distance suppression of ONE identified event contribution for the actual original measure. A local bad component can touch a marked support without connecting supports. Nor has the remainder after exclusion of B_XY been identified with the full regular CMP116 marked expansion. The surviving coarse modes, local exceptional contributions, actual all-boundary slab response and renormalized source mixing still require estimates. Uniform microscopic moments alone do not give the Hilbertian distribution modulus for a^-4 fields; a crude triangle bound on smeared marks diverges. No claim that the full Perron coefficients, physical Poincare or OS noncollapse are paid.

## 7. Exact terminal status and execution

c088956a scripts/check_ym_terminal_uv_moments.py local OPENBLAS_NUM_THREADS=1 timeout 90s PASS 50083 exact checks (48537 geometry: actual tree count, temporal plaquette peeling and 24-class reflected multiplicities on sides 4,6,8; 1546 rational constants/variance/event inequalities). Executed local Git blob 5c1822004f4edf22a32e368441358f05be6c4cd0 matches remote readback. Exact finite geometry/algebra only, not continuous Haar integration. The analytic proof is source-written, no new Agda file or kernel acceptance, no CI or new postulates.

Physical gap: actual connecting exceptional-event marked contribution now suppressed; regular and local exceptional/coarse-law correlations or full slab/Poincare estimate still open. Continuum: actual all-group microscopic uniform mixed moments, no renormalized distributional bound/selected convergence/OS. Local fields: actual bare ten metric marks with uniform normalized moments and integrated-link force bounds; AF/OPE/quantum Ward and mixing still open. Noncollapse: actual two-sided normalized microscopic variance; separated physical continuum lower floor still open. Same H: use already-owned selected real Gram and physical transfer; no extra endpoint architecture. All compact simple G: finite estimates above for every fixed actual connected compact simple G with faithful unitary rho; not physical continuum estimates. Next focus: the surviving regular/coarse marked covariance at fixed physical scale and actual renormalized source moments, not more spectral criteria. Both Clay flags false.
