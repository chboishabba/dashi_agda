# TG131 — pay the cut crossover on the periodic Wilson law

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 8bb311664. Use [TG130 CH2–10](YMClayP408CutHeat20261214.md), [the original moment, §§10–11 and even-period supplement](YMClayTerminalAllGroupUniformMarkedUV20261204.md), [TG68 BC5](YMClayP408RetainedBridgeAmplification20261210.md). Wilson DOI 10.1103/PhysRevD.10.2445. Free-energy comparison and axial gauge follow the strategy of Sourav Chatterjee, [DOI 10.1016/j.jfa.2016.04.032](https://doi.org/10.1016/j.jfa.2016.04.032). Here we give a coarse uniform error for arbitrary face weights and use it on one slice. Transfer positivity and gauge projection as in [P.9](YMClayTerminalSlabSameHCurvature20261204.md), Lüscher DOI 10.1007/BF01614090. Preserve JMD and reviewed donor provenance. All calculations concern the original periodic measure. No stationary limit is substituted.

Work with defining SU(2), normalized deficit d=1-Tr/2, X_P=beta d_P, time length T (the entire reflected period), spatial volume v, n=6v cut links on the two slices together. Use the even nonaliased rectangular calendar in the cited supplement, all sides growing as fixed positive physical lengths divided by mesh, beta growing logarithmically with positive slope. In particular log n is comparable to beta. Constants can be fixed before taking the mesh limit. No claim of a general-group reconstruction.

## SP1. First check against the existing local law

Section 11.4's growing window suffices already for CH10 at fixed c. To apply it on the finite periodic law, require ALL sides >400 M^7 with M=floor(beta^(1/76)). The bounds in §§11.1–3 use only the original point moments (available by the even-period supplement), Haar integration by parts, box embeddings and site reflection in an active axis. Each applies before the stationary limit. Infinite-lattice deterministic cochains are truncated before use. Consequently for faces in a common spatial cube of side M/4 at one time the centered X covariance differs entrywise by O(M^-2) from the Gaussian energy covariance. This uses the squared Lie projection approximation of §10.6, the fourth and second moment estimates (11.4), and no growing number of factors in any entry.

The Gaussian covariance has bounded absolute row sum by Wick contraction and the squared row norm of the orthogonal curl projection. Hence a cube of side comparable to M has covariance operator norm O(1+M³ M^-2)=O(M). Partition each slice by base vertices into O(n/M³) such boxes, including the two times separately. For any unit coefficient vector, Cauchy on the sum of block variables gives

    ||Cov(X)||_op <= C n/M².                                    (SP1)

No independence between boxes. Conditioning on the CH10 good set increases this bound by at most the reciprocal probability by testing against the old mean. For q=n exp(-24t)=c beta², Sigma in CH10 thus has operator norm O_c(M^-2), bounded trace and bounded mean vector. This pays CH10 including all spatial momenta. Fixed-c errors there do not justify growing c. We now treat that issue separately.

## SP2. Uniform signed pressure on the actual torus

For arbitrary deterministic |w_P|<=1 on four-dimensional faces set Z(s)=int exp(-sum (1-s w_P) X_P) dHaar, |s|<=1/2. We prove

    |log Z(s)-G(s)| <= C T v epsilon,    |G''(s)|<=C T v,
    L=floor((beta/log(beta))^(1/12)),    epsilon=log(beta)/L.                 (SP2)

Partition each periodic coordinate into intervals of L to 2L vertices. Ignore crossing edges for the moment. In each open box set the coordinate-order spanning tree links to identity using independent vertex frames with root fixed. The remaining chord Haar measures are product by successive tree changes of variables. Keep the SAME frame change on the crossing links, still product Haar conditional on the tree. Write a_e for the quaternion logarithm on each chord, zero on trees, with Euclidean length equal to the angle. Let C denote the linear oriented curl on internal faces and W the diagonal weights 1-s w. Define G as the sum of log integrals on the full chord vector spaces with constant Haar density at the origin and quadratic action beta ||W^(1/2) C a||²/2, counting all three colours.

Every chord in direction i has a tree loop filled by at most 6L DISTINCT squares. Start with the ordered root path to the tail followed by the chord. Commute the final step left through the later coordinate runs, crossing each later step once, until the word is the ordered root path to the head. Each swap stays in the box. Squares for different crossed axes have different orientations and those on one run have different coordinates. Thus for the nonlinear internal unweighted action S=sum X_P, Cauchy gives

    max |a_e| <= C_1 sqrt(L S/beta),
    max |a_e| <= C_1 sqrt(L) ||C a||   in the linear problem.

The first uses geodesic triangle and the deficit-angle comparison, the second oriented Stokes. In particular C has full column rank and C^* C >= c L^(-5) I by counting chords. Its upper norm is bounded by incidence. The log determinant formula for G gives |G''|<=C T v by conjugating the differentiated quadratic matrix by its inverse square root (relative norm <=2).

On S<=D L^4 log beta, or on beta ||Ca||²<=D L^4 log beta in the linear problem, the maximum angle h is O_D(sqrt(L^5 log(beta)/beta)). Compare the Euclidean vectors of chordal plaquette increments U_P-I and linear curls embedded in the Lie algebra, in normalized matrix norm. Their difference per face is O(h²) by Taylor. Hence the difference of the weighted vector norms after multiplication by sqrt(beta) is O_D(sqrt(beta) L² h²). Relative to the common coarse upper scale L² sqrt(log beta) this is O_D(L^5 sqrt(log(beta)/beta))=O_D(1/L). On either set one of the two norms is bounded by that coarse scale times a constant, so squaring and dividing by two gives total action error O_D(L³ log beta). This avoids charging a cubic error separately for every face. The log Haar Jacobian per chord is O(h²) by the sine formula, also within budget. For the upper bound drop all crossing faces. Outside the first set the box integral is <=exp(-D L^4 log(beta)/2), negligible relative to its Gaussian integral >=exp(-C L^4 log beta) by taking D sufficiently large independently of beta. This proves the upper comparison.

For the lower bound restrict crossing links in the transformed frames to angles <=beta^(-1/2). This costs O(T v log(beta)/L) in log measure. The sum of weighted crossing actions is bounded by C times the number of crossing faces plus C beta times the squared norm of the internal boundary chords (those in crossing faces), by the product triangle bound and bounded incidence. Add that latter penalty to the Gaussian action. Its matrix has rank O(L³) per box and relative norm O(L^5), so the log integral cost is O(L³ log beta) per box. Under the penalized Gaussian the expected unpenalized beta ||Ca||² is O(L^4) by quadratic domination. Restricting to the second set retains at least half the integral per box by Markov. All these vectors are in the chart, and the preceding Taylor and Haar bounds now give the lower comparison. This proves SP2 without a pressure derivative assumption or a tilted-law plaquette moment.

## SP3. One spatial slice, arbitrary signs

Take spatial weights repeated identically at all times. By convexity, comparing the secants of log Z at ±sqrt(epsilon) to G bounds the derivative discrepancy at zero by C T v sqrt(epsilon). Thus the centered full log moment is <=C T v (s²+epsilon) for |s|<=1/2. For A=sum_spatial w_P(X_P-E X_P) on one slice and positive physical transfer K, Schatten Hölder gives

    E exp(s A) = Tr(exp(s A) K^T)/Tr(K^T)
      <= [Tr((exp(s A/2) K exp(s A/2))^T)/Tr(K^T)]^(1/T).

Indeed cyclically write the numerator with one K^(1/2) exp(s A) K^(1/2) and T-1 copies of K. The powered trace is the repeated spatial tilt, including centering. The multiplication is gauge invariant. Therefore

    log E exp(s A) <= C v (s²+epsilon).                         (SP3)

For arbitrary weights on both cuts use Cauchy with 2s on each. For beta large this yields, uniformly over all such weights,

    P(|sum w_P(X_P-E X_P)| > n log(beta) beta^(-1/24))
       <= 2 exp(-c n beta^(-1/12)).                             (SP4)

Use a sufficiently small constant times log(beta) beta^(-1/24) for s and epsilon=o(log²(beta) beta^(-1/12)). This is a fixed-weight bound, including sine, cosine and zero modes. No union bound over all directions is asserted. Integrating or using X<=2 beta gives variance O(n² log²(beta) beta^(-1/12)) for these sums. It does not give a summable susceptibility.

## SP4. A growing range of normalized orbit likelihoods

Take q=beta^(2+1/25), z=exp(-3t)=(q/n)^(1/8), and keep the CH7–10 orbit kernels r_x and square vectors a_x=-2z^4 X(x)/beta. Work on good inputs with

    sum X_P² <= C n,   sum_(X_P>K log beta) X_P² <= n beta^(-2).

The first restriction is CH8's layer bound. For the second use X<=2 beta. More than n/(4 beta^4) large coordinates has probability <=exp(-c n log(beta)/beta^4) by the all-set moment and subset counting for large fixed K. Enlarge constants at integer thresholds. Both discarded probabilities are smaller than any mesh power. Let mu be the good conditional input law, m=E_mu a_X, b_x=a_x-m. Then ||a_x||²<=C beta^(1/25) and ||a_x||_infty<=4 z^4. For every fixed good x,

    P_(u drawn from mu)( |b_x dot b_u| > eta )
       <= C exp(-c n beta^(-1/12)),
    eta=C beta^(1/25) [log²(beta) beta^(-1/24)+beta^(-1)] = o(1).  (SP5)

In fact the dot product is 4 beta^(1/25)/n times the dot product of the centered X arrays. Clip the fixed x array at K log beta before centering by the clipped mean. Its discarded part after centering has norm <=2 sqrt(n)/beta. Cauchy pays its dot product against the bounded-norm good array. The remaining deterministic weights divided by 2K log beta satisfy SP4. Conditioning costs at most a factor two, and replacing the original mean by the conditional mean shifts the normalized average by at most 4 beta times the discarded probability. The test direction may depend on x since u is independent.

The critical comparison uses a common reference density r_* proportional to r_1 exp(m dot W), with W the CH10 centered characters. This is only an integration reference. For k=1,2,3 and any good inputs x_i, set l_i=r_(x_i)/r_*. Then uniformly

    E_* product_i l_i = exp(sum_(i<j) b_(x_i) dot b_(x_j) + O(exp(-c beta))).  (SP6)

Here are error details since the fixed-c moment argument in CH10 alone does not suffice. Under r_1, each centered log ratio is a_x dot W plus a centered residual with L² norm O(sqrt(n z^10)) by CH7–10. The exponential moments of any fixed linear combination of these centered variables and m dot W at fixed arguments are <=exp(C beta^(1/25)) by the same edge oscillations. Thus removing the residuals inside an exponential expectation costs O(sqrt(n z^10) exp(C beta^(1/25))) by Cauchy and the exponential difference inequality, exponentially small in beta. Centered exponential means are >=1, so log errors obey this bound too.

For any fixed bounded linear combination b of these a's and m, the log moment of b dot W at argument one is ||b||²/2 + O(exp(-c beta)). To justify the remainder uniformly, under r_1 use independent heat edges as in CH10. For complex argument h, expand product_P [1+(exp(h b_P W_P)-1)]. Face subsets split into connected components in the bounded-degree face dependency graph by independence, with weights bounded by (C |h| z^4)^length for |h| z^4 small. For any subset of faces the ratio of its integral to the integral deleting one face differs from one by <=1/2 for |h|<=c_0/z^4. Indeed repeat the CH7 induction with connected sets containing that face of size l>=1, at most C_1^l by doubled walks. Removing a component and its neighbours requires at most C_2 l single deletions, each inverse ratio bounded by 2. The resulting geometric series is <=1/2 for small c_0. Thus a log analytic at zero exists on this disk, bounded by C n by summing the deletion logs. Cauchy estimates give error O(n z^12) beyond degree two at argument one. The linear coefficient vanishes and the quadratic differs from ||b||²/2 by O(z ||b||²) as in CH10. These errors too are exponentially small. Applying this to sum a_i-(k-1)m, subtracting the individual log normalizers and adding (k-1) times the reference log normalizer proves SP6. No uniform Gaussian approximation of the Wilson input was made.

## SP5. Return to the denominator without exponential losses

Let p=E_mu l_x and H=E_mu f(x) l_x for a re-centered good prediction with N_g=E_mu f². Denote by r the sum of eta and an exponentially small error. For every fixed x the row integral over u of |E_* l_x l_u - 1| is O(r) by SP5–6, since exceptional pairs cost at most exp(C beta^(1/25)) times their probability. Symmetry and 2|f(x) f(u)|<=f(x)²+f(u)² therefore give E_* H²<=C r N_g. Moreover

    sup_x E_* l_x (p-1)² <= C r.

Expand the square. For its triple term integrate over two independent good u,v. All three pair dot products are small except on the union of three SP5 events, uniformly for fixed x. This proves the display by SP6. Hence the contribution to E_* H²/p from p<1/2 is <=4 C r N_g by pointwise conditional Jensen and the display. Elsewhere use twice the unweighted bound. Giving the observation the bad-set bit and the exact input when bad, as in CH9, now proves

    N(t) <= C eta N(0) + superpolynomial absolute error,
    t = [log n - (2+1/25) log beta]/24.                        (SP7)

In particular the CH10 potential coherent mode is paid, even though individual likelihood second moments may grow. For U and V separately this removes the entire more noisy part of CH2 to o(D_j) along the late witnesses under the same ordered limits. No positivity of their signed integrand was used. CH3 still pays the almost noiseless end. The remaining integral is on the original joint law with the same clock.

The next calculation is to bound centered overlap exponential moments without the cutoff loss in SP5. For a given weight use a tilted box comparison retaining the common boundary free energy in both signs of the secant. The SP2 error currently limits the allowed power because epsilon is paid even for an infinitesimal tilt. Deeper in the window the signed transverse CH6 interaction itself remains decisive. This does not establish the BC5 margin or B2/L5. A0.1 applicability, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 remain as recorded. Both Clay flags false.

[Finite controls](../../scripts/check_ym_cut_pressure.py) and [scalar source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean). The bounds above are analytical, without kernel replay or independent acceptance.
