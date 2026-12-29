# TG130 — relative localization of the signed cut response

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 0293f0698. Reuse [TG68 BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG101 EG8–11](YMClayP408EndpointSwapPurity20261213.md), [TG128 CP4](YMClayP408CutPair20261214.md), [TG129 MC8–10](YMClayP408MatchedCut20261214.md). Wilson DOI 10.1103/PhysRevD.10.2445. For the common heat flow of two densities and chi-square contraction compare Klartag and Ordentlich [arXiv:2406.03427](https://arxiv.org/abs/2406.03427) in Euclidean space. We prove the compact calculation below. Use classical Peter–Weyl theory and the bi-invariant Laplacian (compare Hall, DOI 10.1006/jfan.1994.1064). Preserve reviewed donor and JMD attribution. No new source assumption on the gap.

## CH1. What the exterior actually contributes

In MC10 write S=B+s with E[s|z]=0. Then A=B+s(x,y)+s(u,v) and likewise for the crossed term. The B coefficient after averaging the rectangle is exactly Cov_z(F,Theta F) by MC7 with complementary routing. MC9 adds B a² and 2a E[s(F-c)|z]. Thus the common score survives as

    E[B E[(F-c) Theta(F-c)|z]].

There is no universal cancellation. Even two equally probable exterior states with deterministic arm means 0,1 and conditional reflected variances 0,1 respectively give 1/2 for B=-1,1 (take identical fair signs added in both arms in the second state). This is an algebra control. For strictly positive pair laws replace identical signs by correlated signs of correlation 1/2, and put independent fair signs in the first state, giving 1/4. No Wilson realization is presumed.

Bypass intermediate exterior drift by keeping the physical joint probability fixed throughout. We compute the same total signed CP4 sum by a different path, with no claim of termwise equality. This permits relative tail estimates on the actual marked norms, including when the two unconditioned mark variances are much larger.

## CH2. Full cut observation

Let X be the two complete raw spatial cuts on the TG68 period. Write p=L² for their Haar density with L the positive normalized unmarked half amplitude including half the spatial action at each end. Let F be the centered U or V of TG68 with its literal padding, f=E[F|X], H=L f and N=||H||². Thus N_U=E_j, N_V=D_j. Use real coordinates or sum real and imaginary parts with actual reflected conjugation. The arguments use gauge invariance at cut vertices. Keep the original periodic Wilson probability, physical clock and calibration.

On the n raw cut edges use product heat P_t with generator sum Delta_e for a fixed bi-invariant metric. This is independent measurement noise after sampling, never physical time evolution. Define

    p_t=P_t p,    h_t=P_t(L H),    f_t=h_t/p_t,
    N(t)=int p_t |f_t|²,    J(t)=int p_t |grad f_t|².

The quotient is the prediction from the noisy observation. Differentiating under the integral gives int (2 f_t Delta h_t - f_t² Delta p_t) for the real derivative. Integrating by parts cancels the entire common density gradient, so N'(t)=-2J(t). Positivity and smoothness hold at finite cutoff by the blank pads and compactness. Centering gives N(infinity)=0. Thus exactly

    E_j-delta D_j = 2 int_0^infinity (J_U(t)-delta J_V(t)) dt.     (CH2)

In particular the SAME observation law weights both terms. There is no comparison of unnormalized Fourier numerators.

## CH3. Pay the almost noiseless end relative to the padded norm

For a unit left derivative on a single edge, |D log L|<=C_G beta from the incident faces. That bound alone would give a raw-mark cost for D H. Instead condition all other cut coordinates and approximate the incident exponential in the half integral by a polynomial of degree k in its exponent. Shift the exponent by a constant to [0,C_G beta]. For k>=2 e C_G beta the exponential and its derivative in the shifted argument have relative errors <=2^(-k) by the Taylor remainder. The constant shift is undone outside. With |F|<=M the resulting H_k satisfies pointwise

    |H-H_k| <= 2^(-k) M L,   |D(H-H_k)| <= C_G beta 2^(-k) M L.

The half integral includes the original temporal gauge links. No derivative hits the interior mark. In a fixed finite-dimensional unitary Wilson representation each polynomial is a coefficient sum of tensor powers up to k of the representation plus its dual and trivial summand. On these spaces the derivative generator has norm <=C_G k by the tensor product rule. Peter–Weyl orthogonality after collecting equivalent components gives ||D H_k||_2<=C_G k ||H_k||_2. Thus ||D H||_2<=C_G k (sqrt N+2^(-k) M) for k>=1 as above.

Commutation with convolution and Cauchy with weight L² give

    int |D h_t|²/p_t <= int |D H+H D log L|²,
    |D log p_t| <= 2 C_G beta.

Consequently uniformly in t,

    N-N(t) <= C_G t n k² (N+4^(-k) M²).                       (CH3)

This bound charges the actual padded amplitude even when signs nearly cancel. It requires no lower bound on p_t. For mesh a, k=ceil(log²(1/a)) eventually suffices on the inherited logarithmic beta calendar. Take t_min=1/(n k³). The fractional loss is O_G(1/k) with superpolynomial absolute remainder for polynomial M. A bare raw Lipschitz estimate would retain M² in the leading term.

## CH4. Pay the very noisy end by gauge orbits

Write lambda>0 for the first positive one-edge eigenvalue of -Delta, unrelated to the Hamiltonian gap. For fixed X=x average the product observation kernel over independent Haar gauges on all cut vertices to obtain r_x. This leaves both p_t and h_t unchanged after averaging with the invariant p and p f. By the semigroup property and simultaneous gauge invariance,

    ||r_x-1||_2² = int product_e K_(2t)(x_e, (g x)_e) dg - 1.

Expand K_(2t)=1+u. For t>=1, ||u||_infty<=C_G exp(-2 lambda t) by the spectral expansion at time 2 and Cauchy. Every edge subset with a degree-one vertex integrates to zero by leaf Haar integration. Each surviving connected component has at least four edges on the two cubic tori of side >=5. There are at most 2n 6^(2l) connected subsets with l edges by a walk traversing each doubled edge once. Bounding unordered collections by the exponential series gives

    sup_x ||r_x-1||_2² <= exp(2n b^4/(1-b))-1 =: Q,
    b=36 C_G exp(-2 lambda t)<1.                                (CH4)

A small Haar L² error alone does not allow division by p_t. On p_t>=1/2, use ||h_t||²<=N Q by centering and Cauchy. The complement has Haar measure <=4Q by Jensen applied to p_t. Every r_x gives it mass <=4Q+sqrt(Q 4Q)=6Q. Conditional Jensen on that complement therefore costs <=6QN, giving N(t)<=8QN. This step is uniform in the input even for strongly concentrated marked states. Taking t_max=(log n+2 log k)/(8 lambda) for sufficiently large n gives Q=O_G(k^(-2)).

Together CH3–4 leave only [t_min,t_max] in CH2 up to o(E_j+delta D_j) and a superpolynomial absolute error. On late slow witnesses with E_j=O(D_j) and positive inner denominator this is o(D_j) in the stipulated mesh-first order. The graph estimate works for each fixed compact connected group with the stated Wilson representation. It supplies no continuum group-extension theorem.

## CH5. First surviving response with all chords occupied

For defining SU(2) take the unit three-sphere metric, lambda=3. For n growing and q=n exp(-24t) sufficiently small with t sufficiently large, we obtain uniformly

    N(t) = exp(-24t) sum_faces |Cov(F,chi(X_face))|²
           + O(N (q^(3/2)+q exp(-6t))).                        (CH5)

Each elementary unoriented spatial face occurs once on each cut, chi the unnormalized fundamental trace. These covariances are on the full periodic interacting probability, in contrast with the open-tree start of CP7.

Indeed in the orbit expansion for r_x the terms with different nontrivial edge supports or different edge degrees are Haar orthogonal in the observation. The four-edge supports are precisely elementary squares. The all-degree-one gauge-invariant subspace there has dimension one by Schur contraction at each two-valent vertex, spanned by the Haar-unit character of the ordered product. Its heat multiplier is exp(-12t). All other terms in the squared norm cost O(q²+q exp(-6t)) by CH4: at least two components cost O(q²), length >=5 costs O(n exp(-30t)), and on a square any higher degree costs at least 8 instead of 3 in one eigenvalue by the sphere spectrum l(l+2). For the latter estimate expand the time-2t kernel into its degree-one and remaining nonconstant parts before taking suprema. Integrating against p f and using Cauchy gives the asserted leading term and these errors for ||h_t||².

To include the denominator, choose a fixed s so the single-edge heat maps mean-zero L² to L-infinity with norm <=1/4 by the heat kernel bound. It maps all real L² to L⁴ contractively: for constant a plus centered input of norm d the fourth moment after smoothing is at most

    a^4 + 6 a² d²/16 + 4 |a| d³/64 + d^4/256 <= (a²+d²)².

The product contraction follows by applying the single-factor estimates successively and exchanging L⁴ outside L² for L² outside L⁴ by Minkowski. Use CH4 at t-s to obtain ||p_t-1||_4=O(sqrt q) and ||h_t||_4=O(sqrt(N q)). On p_t>=1/2 the denominator correction costs O(N q^(3/2)) by Hölder. The other set has measure O(q²), hence r_x mass O(q²+q^(3/2)) uniformly by CH4. As before use conditional Jensen there and Hölder for the discarded unweighted square. This proves CH5 including the nonlinear normalization. Apply it to the signed combination before estimating the remainder. The leading signed coefficient need not be positive.

## CH6. Local score that remains in the window

Realize Y=X Z with independent central heat increments Z. For a left variation X_e -> exp(sA) X_e the same variation acts on Y_e. Write T_e for the vector derivative of the full Wilson log weight in this frame, the sum over just six incident faces. The mark is interior. Changing variables in the convolution gives

    grad_e f_t(Y) = Cov(F,T_e | Y).                              (CH6)

At zero noise all four spatial face terms are known and the unused half is conditionally independent. At positive noise the exact split by the full cut is

    E[Cov(F,T_e^+|X)|Y] + Cov(f(X),T_e^sp(X)+2 E[T_e^+|X] | Y).

The second temporal copy follows from reflected symmetry. The two terms must be added before squaring. Infinitesimal vertex gauges at Y kill f_t by simultaneous covariance of the channel. Thus at every vertex the sum of outgoing CH6 vectors minus the incoming vectors transported by Ad_(Y_e inverse) is zero, by differentiating the gauge action with the invariant metric. This eliminates the longitudinal component exactly, even at noisy observations.

A limiting check uses a single Haar-uniform square with measurement mark chi of its holonomy. Then p_t=1 and N(t)=exp(-24t) exactly. Taking V that mark and U zero shows why the gauge cancellation and window localization alone give no signed margin. These are channel tests, not BC5 Wilson counterexamples.

Next estimate the joint transverse CH6 covariance on the remaining heat window. In particular test the mixed inner product of the direct temporal and moving-cut terms on the same posterior against the marked U,V difference. The spatial term cannot be removed at positive noise by the zero-noise argument. B2/L5 and BC5 remain open. A0.1, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Checker](../../scripts/check_ym_cut_heat.py) and [scalar Lean source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean). The compact integration and estimates above are analytical. No kernel or independent acceptance claim.

## CH7. Go past Haar comparison by cancelling the common square background

For defining SU(2) one can remove a larger interval, even with q diverging. Compare orbit laws to the orbit at the all-identity input 1. The reference is only for estimating observation probabilities. No flat background is substituted into the Wilson integral. Write z=exp(-3t), and d_P(x)=1-chi(x_P)/2. For all sufficiently small z, uniformly in volume,

    osc_e log(r_x/r_1) <= C [z^4 sum_(P contains e) d_P(x) + z^5],   (CH7)

where oscillation varies one observation edge over the group.

Proof. For any subgraph A let R(A) be its orbit density obtained by keeping only its edges. Expand the heat factors as 1+u with ||u||<=C z. The result is a sum over collections of vertex-disjoint connected edge sets gamma, weighted by the gauge integral w_gamma of the product of their u's. Weights vanish at leaves and satisfy |w_gamma|<=(C z)^|gamma|. For e in A,

    R(A)/R(A-e) = 1 + sum_(gamma contains e)
        w_gamma R(A minus all edges touching gamma)/R(A-e).

Induct on edge count. If the absolute log of each smaller deletion ratio is <=1, the quotient inside the sum is <=exp(12 |gamma|) by successive deletions. The number of connected l-edge sets containing e is <=36^l by the doubled walk starting at its specified endpoint. Summing from l=4 gives a deviation O(z^4) from one, closing the induction for small z with absolute log <=C z^4. For squares the quotient is therefore 1+O(z^4), and lengths >=5 together cost O(z^5). Taking logs, the deletion log equals the sum of square weights through e up to O(z^5). Each such weight is z^4 chi(x_P) chi(y_P)+O(z^(3+8/3)) by the same Schur projection as CH5, now at time t. The deleted graph is independent of y_e. Subtract the two deletion logs and take oscillations to obtain CH7.

The log ratio is gauge invariant in the observation. Under r_1 its law therefore equals that on independent one-edge heat draws, by removing the random identity-input gauge. For Z=log(r_x/r_1), sequentially reveal these independent edges. Each centered martingale increment has conditional range length at most the corresponding oscillation. Its conditional log moment at argument s is <=s² osc_e²/8 by integrating the tilted variance bound twice. Iteration and E Z<=0 give

    int (r_x/r_1-1)² r_1 <= exp(C [z^8 sum_P d_P(x)² + n z^10])-1.   (CH8)

This controls the normalized readout even when neither orbit is close to Haar.

Use the [original joint moment §3](YMClayTerminalAllGroupUniformMarkedUV20261204.md) on its admitted periodic schedule. Outside an event of probability at most C exp(-c n/beta²) one has sum d_P² <= C n/beta². Indeed for integer j from a sufficiently large fixed J to ceil(2 beta), bound the count with beta d_P>=j by ceil(n/j³). A violation has probability <=exp(-c j ceil(n/j³)) by the subset union bound and the joint moment (at most n faces on the two cuts). The binomial cost per selected face is <=1+3 log j and the squared-deficit layer sum uses sum j/j³<infinity. Ceiling contributions cost O(beta²) before dividing by beta² and the polynomial union factor is absorbed on the inherited calendar.

For good inputs CH8 is <=Q'=exp(C q [beta^(-2)+exp(-6t)])-1. Apply the CH4 denominator proof with base r_1 to the good conditional input and its re-centered prediction. To see why conditioning is safe, give the estimator the good/bad bit and the exact input on the bad set. The gain is then bounded above by 8Q' N plus the between-class variance and bad within-class variance, together <=C M² P(bad) for centered |f|<=M and P(good)>=1/2. Thus for beta growing on the admitted schedule it suffices to stop at

    t_* = (log n - log(beta²/log(2+beta)))/24,                   (CH9)

with N(t_*)=o(N)+superpolynomial absolute error. This removes the whole interval from t_* to infinity for both signed slots. At this threshold the naive CH4 bound diverges. For bounded beta retain CH4. The argument controls the square background common to gauge orbits, without presuming independence of neighboring Wilson faces.

The two-square Abelian and binary-arm controls give mixed inner products from -0.02230 to 0.04971 on both grids, so no sign rule for CH6 follows from the observation mechanism. Next compute the centered square contribution to the log orbit ratio at q of order beta², keeping the actual spatial covariance of the deficits against U and V. The preceding estimate used their total second moment and loses that cancellation. No new endpoint claim.

## CH10. Compute the crossover kernel

In fact fix q=c beta² for fixed c>0 and condition on the good set above. Put a_x(P)=-2 z^4 d_P(x). Its Euclidean norm is bounded and its maximum entry is O(z^4). Under the reference r_1 let W_P=chi(Y_P)-E_1 chi(Y_P). The CH7 deletion proof gives

    log(r_x/r_1) - E_1 log(r_x/r_1) = a_x dot W + R_x,
    ||R_x||_p <= C_p sqrt(n z^10) = o(1)

for each fixed finite p, uniformly on good inputs. Indeed after subtracting the explicit square term every edge oscillation is O(z^5). Apply the same martingale bound to the invariant residual. Both centered log terms have bounded exponential moments at each fixed argument by CH7 and the bounded norm of a_x. Hölder and the exponential difference inequality therefore allow replacement of r_x/r_1 by exp(a_x dot W)/E_1 exp(a_x dot W) in every fixed finite L^p with o(1) error.

For b=a_x or a_x+a_u,

    log E_1 exp(b dot W) = ||b||²/2 + o(1).

Here is a uniform proof. The joint character law under r_1 is that of independent heat edges evaluated on the faces. The dependency graph joins faces sharing an edge, of bounded degree. The covariance matrix is I+O(z) in operator norm by the finite support of each adjacent pair, Haar orthogonality at z=0 and the row sum bound. For each fixed order l>=3 expand the cumulant by multilinearity. Only connected ordered tuples survive by independence (include coincidences). There are O_l(n) such tuples, each unweighted cumulant bounded by a constant from the finite moment-partition formula. Thus the cumulant is O_l(n z^(4l))=o(1). Moments agree to o(1) at each fixed order with a Gaussian of the indicated variance. The exponential series tails are uniformly small by bounded exponential moments at arguments ±2, so this proves the claim without summing growing cumulant constants.

In particular the actual observation Gram has the uniform crossover law

    int r_x r_u / r_1 = exp(a_x dot a_u) + o(1).                (CH10)

To return to the actual denominator write m=E_good a_X and Sigma=Cov_good(a_X). For independent good x,u the second moment of a_x dot a_u - ||m||² is tr(Sigma²)+2 m^T Sigma m. The exponential is Lipschitz on this bounded range. With f centered anew on the good set, Cauchy on x,u after subtracting the constant exp(||m||²) gives

    ||E_good[f r_X/r_1]||²_(L²(r_1))
      <= N_good [C_c sqrt(tr(Sigma²)+2 m^T Sigma m)+o(1)].

The mixture density relative to r_1 has bounded inverse second moment by Jensen and the negative exponential moments above (the centering constants are bounded by normalization). The numerator has L^6 norm <=C_c sqrt(N_good) by Cauchy and the uniform sixth moments. Hölder followed by interpolation between 2 and 6 therefore gives the same bound for the normalized prediction with the bracket raised to power 1/4 and a constant. Bad inputs cost as in CH9. This calculation isolates a genuine possible loss: macroscopic fluctuations of the scaled spatial action in a single coherent direction. The moment bound alone does not exclude them. The next test is the zero and nonzero spatial momentum susceptibility of the original one-slice plaquette sum at scale n²/beta², using reflection positivity before taking absolute values. CH9 is unconditional on this test within its stated original-moment scope.
