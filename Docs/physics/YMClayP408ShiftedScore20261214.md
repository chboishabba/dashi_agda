# TG127 — common three-cut score on shifted spacetime grids

14 December 2026. DASHI, ChatGPT-assisted. Entry #1589 ac58afa16. Continue [TG126 SW1–7](YMClayP408StaggeredWall20261214.md), [TG65–68 BC1–5](YMClayP408RetainedBridgeAmplification20261210.md), [P.408 regularized relative restoration and witness-scaled crossing](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [BA91–94](YMClayP408ContinuousBlockWeld20261211.md) and [P.274](YMClayTerminalPhysicalSeparatorResidual20261208.md). Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. Local projections, polynomial suppression and the bounded-conflict argument follow [Gosset–Huang](https://doi.org/10.1103/PhysRevLett.116.097202) and [Anshu–Arad–Vidick](https://arxiv.org/abs/1602.01210). See also the [classical dynamical exponent application](https://doi.org/10.1007/s10955-025-03456-3). No gap or dynamical exponent imported. The signed spatial-restoration application and four-dimensional grid estimates below are repository deductions. Original JMD/donor/reviewer provenance retained.

## SC1. Differentiate the physical allocations before compressing

Work on the actual finite periodic Wilson law at spatial coupling s in [0,beta], temporal coupling fixed at beta. Write A for the full spatial log-weight derivative, the sum of normalized real traces up to an additive constant. Keep the calibrated raw marks fixed in this derivative. Let F be TG65's first difference on its fixed inner interval, and G_−,G_0,G_+ its actual three reflected partners on the SAME ring, for the three cut allocations (0,b), (b/2,b/2), (b,0). Use real inner products with reflected conjugation included exactly once and direct sums for the admitted orientations. Write N_i=E_s[F G_i], D=N_0, E=N_−+N_+−2D, M=D+E/4. These are BC2 and the midpoint Gram in the regularized crossing. F and each G have zero mean by translation.

Fix epsilon>0 during the derivative, R=(E+epsilon)/(M+epsilon), and form the combined partner

    G=(1−R/4)(G_−+G_+−2G_0)−R G_0.
    E_s[F G]=epsilon (R−1).                                    (SC1)

The product is generally NOT centered. Split the spatial score by time into I surrounding the full support of F and J its complement. Require dist(I,supp G_i) and dist(J,supp F) both at least d in cyclic base time, including stencil padding. Bisect both common blank arcs when available. Use A_I^0=A_I−E_s A_I and similarly for J. Then

    (E+epsilon) d_s log R
       = <F A_I^0,G> + <F,G A_J^0>.                            (SC2)

Indeed the numerator is E'−R M'. Form G after differentiating N_i, with no G' term. The two means together subtract epsilon (R−1) E_s A. This keeps the entire moving conditional mark response, even at contact. In particular smoothing F and the score separately at contact is not justified. One may center each product slot as its partner has zero mean. No use of a favorable sign for either slot.

## SC2. Sixteen shifted partitions on the original four-dimensional law

Choose integer ell>=2 with all cyclic side lengths >=6 ell. On a side of length N use seams floor(j N/(2m)), 0<=j<2m, m=floor(N/(2 ell)). Consecutive spacings lie in [ell,2 ell]. In each coordinate select either the even or odd seams. Each of the 16 choices retains all outgoing links at bases on any selected hyperplane. Its open cells are Cartesian products of the remaining intervals. By P.274, no plaquette meets different open cells of one layer. All cell projections P_i, conditioning on the complement of that cell, commute within the layer and their product conditions on its entire retained grid. This includes temporal links in the updates.

Apply the 16 layers in any fixed order to obtain V and put K=V*V in this note only. This is an auxiliary contraction on full-history L², distinct from the physical transfer. A layer expands a temporal interval by at most h=4 ell+2 on either side: unused cells can be left out, and only original incident rows enter each conditional integral. For separated functions X,Y with the SC2 guard,

    <X,K^q Y>=<X,Y> if 32 q h < d.                              (SC3)

At each step all used cells avoid X's support, so their projections fix X in the pairing. No reflection symmetry of the grid is required.

Two cells can conflict only if their base sets intersect or some plaquette meets both, hence their coordinate intervals come within one lattice step in every axis. In each other layer at most six intervals per axis can do so: a candidate starting point lies in a cyclic arc of length at most 8 ell+2 and starts are separated by >=2 ell. Thus g=16·6^4 is a safe conflict bound. Write H=V f. As in SW2, after cell i is updated its residual (1−P_i) vanishes. Later commuting updates contract that residual. Each conflicting update increases its norm by at most its projection increment. Cauchy, bounded forward and backward conflict counts, and the orthogonal loss telescope give

    sum_i ||(1−P_i)H||² <= g² (||f||²−||H||²).                (SC4)

No volume or time-slice count enters this bound.

## SC3. Uniform suppression in the actual signed derivative

Let 0<eta<1, n>=1, 32(2n+1)h<d. Use the SW4 polynomial

    p(x)=T_n(2x/(1−eta)−1)/T_n((1+eta)/(1−eta)),
    W=V p(K),   B=V 1_(1−eta,1](K) p(K).

Then W*W=K p(K)², a polynomial of degree 2n+1 with value one at 1. Thus each separated pairing in SC2 is EXACTLY <WX,WY>. W outputs are functions on the last grid. The two spectral sectors remain orthogonal after V because V*V=K. Consequently the error after restricting both slots to B is quadratic in the discarded amplitude:

    |<X,Y>−<BX,BY>| <= 4 exp(−4n sqrt(eta)) ||X|| ||Y||.       (SC5)

Use |p|<=1 everywhere on [0,1] and <=2 exp(−2n sqrt(eta)) on the discarded interval. No localization of a spectral projection is asserted. The same B works for all four slots. It is applied at each s AFTER differentiation, with no spectral derivative or assumption about eigenvalue crossings. Spectral cutoffs are measurable by bounded functional calculus, for instance after the finite-cutoff density identification of TG91 DR4.

In particular write

    Z_s=<B(F A_I^0),BG> + <BF,B(G A_J^0)>.
    |(E+epsilon) d_s log R − Z_s|
      <=4 exp(−4n sqrt(eta)) (||F A_I^0|| ||G|| + ||F|| ||G A_J^0||).  (SC6)

The entire dependence on outer-pad reassignment stays in the signed G. This bounds the discarded part of the physical derivative without differentiating the smoothed marks or approximating the Wilson score by an independent field.

For a fixed physical period with common positive physical blanks, let L=log(a_ref/a), ell of order 1/(a L³), n of order L³ with sufficiently small prefactor, eta=L^(-2). On the BA94 polynomial mark calendar, spatial score sup norm O_p(a^-4), 0<R<=4, and log-scale beta, the integrated discarded term divided by E+epsilon is superpolynomially small for any polynomially bounded inverse epsilon. In particular use the P.408 hypothetical slow witness and epsilon=D_beta/16, fixed in s. Its inverse is bounded at fixed p after the stated positive inner lower limit. On the last passage from 1/2 to 1/4 the actual surviving response therefore satisfies

    integral_(s0)^(s1) Z_s/(E_s+epsilon) ds = −log 2 + o_mesh(1).     (SC7)

The estimate is uniform over the choice of subinterval at fixed p. It neither exchanges limits nor assumes the intermediate unregularized D_s has a lower bound. The original threshold R_beta>=1/4 would give E_beta/D_beta>=13/60. No such crossing exclusion has yet been obtained.

## SC4. What remains visible on the last grid

For EVERY H in the range of B (including arbitrary linear combinations), the input to V has K spectrum above 1−eta. SC4 implies

    sum_i ||(1−P_i)H||² <= g² eta/(1−eta) ||H||².              (SC8)

This estimate is relative to the output norm itself. The grid contains O(1/ell) of all link bases. A cyclic interval of at most ell consecutive bases misses one seam parity. Hence every box of at most ell bases per side fits in an open cell of one of the 16 grids. More strongly, take any deterministic collection of disjoint link sets of such box extent with no action row meeting two different sets. For their union U,

    ||H−E[H|outside U]||² <= g² eta/(1−eta) ||H||².           (SC9)

Group sets by a chosen containing cell, combine all assigned to one cell before charging, and use monotonicity of conditional variance. The group projections commute by the no-shared-row guard, so the total loss is at most their summed losses. This avoids a factor even for many sets per cell. It gives a supremum of integrated errors, not an expectation of pointwise suprema or a bound for adaptive deletions.

SC6–9 remove the fast sector of the signed restoration response and restrict its surviving test functions simultaneously in space and time. They do not bound Z_s by a small fraction of the marked denominator. Near invariance of both product slots permits a large common response. The two-state slow transfer with lambda=1−1/n² and b=2n still gives E/D=(1−lambda^b)²/lambda^b tending to zero independently of exact local pairing preservation. This is a control on the logic of filtering, not a Wilson counterexample. No auxiliary gap criterion is added.

## SC5. Evaluate the common blank contribution without a moving product slot

Take a deterministic collection U of score supports in the blank arcs at distance >=d from both signed marks, reducing d beforehand if needed. Let Y be ANY bounded real test of those coordinates, including joint tests across both blanks. Then

    E_s[Y F G] = E_s[Y (WF)(WG)].

Indeed expand W in finite layer words, each of length at most 16(2n+1). First move the layers on G off the product of Y with the expanded F, which they cannot touch by the double distance guard in SC3. Then move the layers on F off Y G. Coefficients in each expansion sum to one. This is valid before taking absolute values. With Q_last the conditional projection to the last grid and delta=2 exp(−2n sqrt(eta)), Cauchy and ||W−B||<=delta now give

    |E_s[Y F G] − E_s[(Q_last Y) (BF)(BG)]|
       <= 2 delta ||Y||_infty ||F||_2 ||G||_2.                (SC10)

For complex inputs use the real part of the Hermitian product throughout. Thus the entire signed marginal on U is controlled in the dual of bounded tests, without a conditional sup-norm bound on BF. For Y the centered bulk spatial score the error remains superpolynomial on the SC7 calendar. Its induced score Q_last Y is the sum of retained rows and exact conditional expectations of the cell rows, with the same original centering. No off-grid magnetic interaction is discarded. Near the marks keep SC6's joint slots with the bulk rows removed. This uses the same signed G in every term.

The next calculation is the signed covariance of the induced bulk score with the common grid product (BF)(BG), keeping both near-mark contact terms. SC8 controls fluctuations under cell replacement but gives no automatic bound on this grid covariance. B2/L5 remains open. A0.1, A0.2/C1, B1/B3 same-H adapters, G1 and V1/V2 remain at their recorded scope. Both Clay flags false.

[Local checker](../../scripts/check_ym_shifted_score.py) passed 11,821 exact assertions, including exhaustive finite transfer three-cut score derivatives, cyclic seam coverage, noncommuting Gibbs projections on a linear spin sector and two-site insertions in the blanks. Finite controls only. No continuous Wilson integration, independent acceptance or kernel replay.
