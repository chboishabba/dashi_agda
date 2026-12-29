# TG100 — actual endpoint swap affinity and the retained physical margin

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry PR #1589 head 9209762bcedde1f420bb8b197d6963adbf152f9d. Consume TG68 BC5, TG88 and TG99 OS3/OS8–9, in particular the last endpoint-likelihood guard in TG99 §8. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; original joint plaquette moment and its reviewed donor provenance inherited at their stated scope. The tensor swap trace identity is ordinary reduced-density-matrix algebra; the endpoint application and estimates below are DASHI deductions, not Wilson's theorem. No new compulsory producer.

## EP1 — exact marginal affinity

Use the raw link Haar lift of the gauge-invariant finite-cutoff transfer (gauge projection included in the kernel); the nonnegative symmetric kernel k=K^L is the complete padded bridge, with Z=Tr K^(2L). Let pi(x,y)=k(x,y)^2/Z relative to raw slice Haar, and w=pi(x1,y1)pi(x2,y2). Swap a deterministic subset A of raw links between x1 and x2, at this one endpoint only; call the involution s_A. Leave y1,y2 alone. On the raw tensor product Hilbert space put rho=K^(2L)/Z, extending the physical operator by zero outside its gauge-invariant subspace if necessary. Integration over the two unchanged endpoints, with the full common normalization, gives

    affinity(w,w o s_A)
      = integral k(x1,y1) k(x2,y2) k(x1',y1) k(x2',y2) / Z^2
      = Tr[(rho tensor rho) S_A]
      = Tr[(Tr_(A^c) rho)^2].                           (EP1)

The second equality uses symmetry of the original kernel and the last uses the partial-swap trace identity on the raw link factorization. For the entire endpoint slice this is Z_(4L)/Z_(2L)^2. For a subset it is the purity of the raw reduced state, not the thermal purity of the physical Hamiltonian. No replacement by the full-history swap likelihood, no independence across links, and no derivative of a frozen projection.

## EP2 — direct original endpoint overlap bound

Choose m separated raw endpoint links in A, with disjoint endpoints, and a distinct spatial plaquette for each containing exactly one A-link, the selected link. This is possible for any subset of a deterministic separated inventory, e.g. one central link per spaced microscopic box with an internal face. The two endpoint histories are independent. The selected links in copy two have exactly product Haar marginal: independent gauge transformations at one endpoint of each disjoint selected link rotate them independently; the full original periodic law is invariant, including the temporal seam. This uses the RAW lift and is false for general tree-aligned free links. It need not hold after conditioning on the other links of copy two.

For the faithful normalized trace deficit d=1-Re tr, let p=Haar{d<=d0}. Under the original law, for every fixed distinct set of r chosen faces the probability all are bad (d>d0) is <=q^r, q=min(1,exp(C_G-theta beta d0)), by the admitted original joint moment. Under the pushed-forward law w o s_A, the corresponding first-history face products are formed from unchanged first-history links and one independent Haar second-history link each. Conditional on the first history these products are independent Haar, including reversed orientations and arbitrary surrounding holonomies. The event T that at least ceil(m/2) of the selected first-history faces are good thus obeys

    P_original(T^c) <= 2^m q^(floor(m/2)+1),
    P_swapped(T) <= 2^m p^ceil(m/2).

Splitting the affinity integral on T and applying Cauchy gives

    affinity(w,w o s_A)
      <= min(1,2^(m/2)[q^((floor(m/2)+1)/2)+p^(ceil(m/2)/2)]).   (EP2)

For a fixed compact connected positive-dimensional group and faithful finite-dimensional representation, d has a nondegenerate quadratic minimum at identity (injective Lie-algebra representation), and identity is its only zero. Haar smoothness in normal coordinates gives p<=C_G d0^(dim G/2) for small d0. Set d0=beta^(-1/2); q decays exponentially in sqrt(beta). Consequently for sufficiently large beta the RHS is <=2 exp(-c_G m log beta) with c_G>0. All plaquettes used are original spatial faces of the actual endpoint slice, with no bound on the differentiated bridge kernel. The comparison needs no spatial weak-coupling interval. This is stronger than a constant-rate raw overlap estimate but is partly a gauge-redundancy effect; it does not contradict TG99 §8 in a tree chart.

## EP3 — signed endpoint predictions under the same quotient

For a fixed finite swap group C on the separated endpoint inventory write P for conditional expectation on its invariant sigma field under w and W(x)=sum_(g in C) w(gx). Define R(x)=1-w(x)/W(x), the posterior probability of selecting another orientation given x. For any real F on the paired endpoints, the exact two-draw conditional variance identity and symmetry under (x,g)->(gx,g^-1) give

    ||(I-P)F||²
      = (1/2) integral w(x) sum_g [w(gx)/W(x)] [F(x)-F(gx)]²
      <= 2 E_w[F² R].                                  (EP3)

Also E_w R <= (1/2) sum_(g!=1) affinity(w,w o g) by W>=w+w(gx). For p0>1 and conjugate q0,

    ||(I-P)F||² <= 2 ||F||_(2p0)^2
      [min(1,(1/2)sum_(g!=1) affinity(w,w o g))]^(1/q0).  (EP4)

Thus an actual normalized marked moment can replace a supremum if available; do not assume it uniform in late j. Apply to F=u(x1,y1)-u(x2,y2), H=v(x1,y1)-v(x2,y2) with u,v the TG68 endpoint predictions of the literal U,V. Time translation gives zero means of U,V; hence E_j=||F||²/2 and D_j=||H||²/2. Orthogonality gives exactly

    E_j-delta D_j =
      (||PF||²-delta ||PH||²)/2
      + (||(I-P)F||²-delta ||(I-P)H||²)/2.                (EP5)

With the OS9 deterministic block code of length l>=log²(1/a) and rate R_code, each active block has at least l/4 swapped links and EP2 bounds its overlap by 2 exp(-c_G l log(beta)/4). The same direct-sum sum as OS9 yields <=2[(1+exp(-(c_G log(beta)/4-R_code log 2)l))^B-1] for the sum of nonidentity affinities. At fixed physical geometry with polynomially many blocks and polynomial mark caps, projection errors are superpolynomial along beta->infinity; for fixed j with nonzero inner limiting D_j they are o(D_j) in that ordered inner limit. This pays the removed endpoint orientation component on the ACTUAL padded endpoint law. It leaves the retained signed difference in EP5 untouched. It cannot be iterated by assuming angles of different projections. A physical bound uniform in j on the retained difference is not supplied.

## EP4 — why the purity estimate is not the terminal producer

There is an elementary independent-factor diagnostic. Take a strictly positive finite transfer K_fast on two d-state registers with dominant normalized vector close to d^(-1/2) sum_i |i,i> (add positive off-diagonal amplitudes to the vector and a small positive identity term to its rank-one outer product). The reduced state of the first register has purity arbitrarily close to 1/d for fixed positive bridge length by continuity. Tensor with a two-state positive symmetric transfer K_slow with eigenvalues 1 and lambda in (0,1), and take the diagonal mark h=diag(1,-1) on the slow register. The exact BC5 spectral ratio is (1-lambda^b)^2/lambda^b, independent of K_fast or the outer pads. It tends to zero as lambda->1. The partial endpoint purity on the first fast register can be arbitrarily small simultaneously. This is a finite transfer diagnostic, not a four-dimensional Wilson counterexample. It illustrates that raw endpoint overlap does not control the neutral slow spectral weight.

The next decisive step remains the actual retained signed physical response in EP5, or any existing direct sufficient L5/P.408 producer. Do not add a new mandatory purity or code theorem. Both Clay flags remain false; A/C, source/group correspondence and independent acceptance retain their separate scope.

Validation: scripts/check_ym_endpoint_swap.py ran locally: 28,360 exact assertions PASS (non-Abelian S3 plaquette gauge marginals and single-link replacements, binomial tails, exact posterior variance algebra, finite reduced-purity trace). These are exact controls of the displayed finite identities, not equilibrium Wilson integration, inherited moment verification, continuum proof, Lean/Agda kernel replay or independent acceptance.

## TG101 — the padded one-link Gram and a complete endpoint reveal

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry db4d28a3, master 9f1bbba7. Use EP1–5 above, [BC5 and TG68](YMClayP408RetainedBridgeAmplification20261210.md#tg68--one-complete-five-placement-bridge-and-regular-reflection-cancellation), [original joint moment §§3,9](YMClayTerminalAllGroupUniformMarkedUV20261204.md), [thin paths](YMClayNativeThinHolonomyObstructionAveragedCarrierRepair20261202.md) and [stationary P.13 and §25.1](YMClayTerminalSlabSameHCurvature20261204.md). The stationary charged swap there keeps both neighbouring triples. Here every unobserved variable is integrated with the actual periodic law *before* the posterior odds. Wilson DOI 10.1103/PhysRevD.10.2445. The two-weight conditional resampling probability has the classical Barker form (DOI 10.1071/PH650119). Haar convolution, Cauchy kernels and orthogonal martingale differences are standard. The padded variance calculation and reveal below are repository deductions.

### 1. Single-link residual with the correct sign

Let F denote either literal TG68 raw contrast on one half, M_F its finite cap, k the unmarked bridge and p_F its signed insertion kernel, with all pads and the full common period as above. Write f=E[F|B]=p_F/k on the two endpoints B. Then E f=0 and ||f||² equals E_j or D_j. Use real components or Hermitian polarization, and sum the original orientations. All endpoint integrals use pi=k²/Z. No physical-time evolution of a marginal is introduced.

Choose a raw link t at one end, Haar dt, and let r denote all other endpoint data. More generally take any revealed subset r and leave t unrevealed. Put nu=law(r), q_r(t) dt=law(t|r), f_r(t)=E[F|r,t]. Thus if z denotes the omitted endpoint links,

    q_r(t) = int k² dz / int k² dz dt,
    f_r(t) = int k p_F dz / int k² dz.                      (EG1)

Use the actual order of integrations. The incremental squared norm V_F=E Var(f_r(t)|r) is half the integral of q_r(t)q_r(u)|f_r(t)-f_r(u)|² against dnu(r) dt du. At the final link it is exactly

    V_F = (1/(2Z)) int dr dt du
      |k(r,u)p_F(r,t)-k(r,t)p_F(r,u)|² / int k(r,v)² dv.    (EG2)

Here dr is raw Haar, not nu. This determinant keeps the cross terms between placements. In particular the two translated first differences must be subtracted inside the second-contrast minor. EG2 is the actual loss on hiding a physical endpoint link with its other data retained, distinct from the following two-copy swap loss.

For two independent draws (r,t),(s,u) of this marginal let S_F be the squared residual of f_r(t)-f_s(u) on conditioning on r,s and the unordered pair of links. With d_r=f_r(t)-f_r(u), a_r=q_r(t)/q_r(u), write

    W_rs = q_r(t)q_s(t)/(a_r+a_s),
    A_F = int W_rs |d_r|²,    B_F = Re int W_rs <d_r,d_s>,
    S_F = (1/2) int W_rs |d_r+d_s|² = A_F+B_F.             (EG3)

The reference is dnu(r)dnu(s)dt du. Indeed W is the product of the two ordered densities divided by their sum, as in EP3. The plus sign is essential. For each t,u the cross term is the integral over h>=0 of

    || int q_r(t) exp(-h a_r) d_r dnu(r) ||².

This follows by the Laplace integral for 1/(a_r+a_s). At finite cutoff densities are strictly positive and continuous on compact spaces. Thus A_F<=S_F<=2A_F, without a sign hypothesis on the marks or independence of the surrounding links. For the sum of the two copies the residual would instead be A_F-B_F. These statements concern each literal signed mark. They do not order the difference S_U-delta S_V. In EP5 its contribution is exactly half that difference.

### 2. Removing the Haar scale quantitatively

Assume r contains the other three sides of at least one spatial face through t. Write d=dim G, b=beta>=1, and l=dist(t,u) for a fixed bi-invariant metric. Constants below depend on the fixed group and faithful representation within the original joint moment schedule. The raw marginal of t is Haar by gauge invariance. Put

    A(t,u)=int sqrt(q_r(t) q_r(u)) dnu(r),
    I(t,u)=int min(q_r(t),q_r(u)) dnu(r).

Then for positive constants independent of volume and the rest of the reveal,

    q_r(t)<=M=C b^(d/2),
    exp(-C b l²)<= A(t,u) <= C exp(-c b l²),
    I(t,u)>=A(t,u)²/2.                                    (EG4)

For the cap, condition on all original links but t. The one-link log density has Hessian bounded in norm by C b from six incident faces. Integrating on a ball of radius c/sqrt(b) about a maximum gives the cap. Mix conditional densities to get the same cap for q. For the lower bound on A, fix t and vary it along a constant-speed geodesic to u in the full original joint density. Its integral over all other links is identically one. The expected initial log derivative is therefore zero. Taylor with the same Hessian bound gives KL(other links given t || other links given u)<=C b l². Jensen on the square-root ratio gives the lower bound, and marginalization can only increase affinity. The I inequality follows by Cauchy using min and max. For the upper bound, with the same retained three sides the two face holonomies are distance l apart by bi-invariance. At least one deficit is >=c l² by compactness and faithfulness. The deficit law given the single raw link equals its unconditional law by gauge invariance. Split on the first deficit being large and apply Cauchy on both pieces with the original exponential moment. Continuity extends the integral estimates from Haar-almost all arguments.

Consequently the **single-link** EP1 purity is of exact order b^(-d/2): the affinity is int A(t,u)² dt du by independent r,s, and ball volume gives both bounds. This rate alone measures no physical attenuation.

For the marked version set g_r=f_r-int f_r q_r, T_r(t)=log(M/q_r(t)), and let V_F(R) denote the part of the EG1 variance integral with l<=R/sqrt(b). Then

    c exp(-C R²) V_F(R) <= b^(d/2) S_F
       <= C E[ |g_r(t)|² (1+T_r(t))^(d/2) ].             (EG5)

For the lower bound W_rs is at least half the product of the two minima of q at t,u. Integrate s, then use min(q_r(t),q_r(u))>=q_r(t)q_r(u)/M and EG4 in A_F. For the upper bound center d_r, use |d_r|²<=2(|g_r(t)|²+|g_r(u)|²), and integrate s first. The result for int W_rs dnu(s) is bounded by both q_r(t) and sqrt(q_r(t)q_r(u)) A(t,u). Divide by q_r(t) and integrate min(1,C exp(T_r(t)/2-c b l²)) in u. Inside a ball of squared radius C'(1+T)/b use volume, outside use the Gaussian with half its exponent. This proves EG5, including when the ball covers the group.

The unweighted tail satisfies Pr(T>z)<=C exp(-c z) for z>=0: exclude the face deficit >(1+z)/b by the original moment. At each fixed r the remaining t have Haar volume <=C((1+z)/b)^(d/2), and on the event q<=M exp(-z). Also V_F-V_F(R)<=C M_F² exp(-c R²) by the same two-face argument using the conditional independent pair at fixed r. Hence for V_F>0 the upper side in EG5 is <= C V_F (1+log(4 M_F²/V_F))^(d/2), by integrating the tail under |g|²/V_F<=4 M_F²/V_F. One can always use S_F<=2V_F by projecting the centered replica difference. No uniform control of the logarithm on late witnesses or of T under their tilt follows from the unweighted tail. The explicit centered moment in EG5 avoids using the raw cap when better information is available.

### 3. The six winding links have negligible predictive norm

Use independent rooted spanning trees on the two spatial three-tori. In positive coordinate order 1,2,3 the root path first moves in axis 1, then 2, then 3 with no wrapping. Reveal both trees and the three straight wrap links closing the coordinate axes from the root on each slice. Call the combined data B0. By vertex gauge invariance the trees alone predict only the mean. For B0, transform to the tree frame by the unique vertex gauge equal to identity at the root. The six extra transformed coordinates are exactly the six ordered rooted winding holonomies. Since F is gauge invariant, its prediction on B0 depends only on these holonomies. Explicitly the rooted gauge action is transitive on tree assignments at fixed products, identity at the two roots, and preserves the original law. No gauge independence of chords was assumed.

Let n be the minimum spatial side in lattice units. Each straight winding loop has >=c n internal links available away from the common root. Keep a separated list on each so no face contains two listed links, including links from different loops or slices. The blank pads keep the literal raw F off those links. Conditional on the entire remaining history these selected variables have independent one-link Wilson laws. The following uniform estimate works even when their staples disagree.

For such a Haar density h, the Hessian argument of EG4 gives ||h||_2<=C b^(d/4). Use a lower comparison on translated overlaps, without assuming a pointwise upper bound on a smoothed likelihood ratio. The normalized overlap int sqrt(h(x)h(xg)) dx is >=exp(-C b dist(g,1)²) by the mean-zero log derivative of the translated density and the same Hessian estimate. Thus int min(h(x),h(xg)) dx>=c on that ball.

For any mean-zero Haar L² test f and T_h f(y)=int h(x) f(yx) dx, integrate |f(yx)-f(yxg)|² against min(h(x),h(xg)) dx dy. Changing y gives at least c ||f-f(.g)||². Subtract T_h f(y) inside the difference and use the square inequality and change of variables x->xg to bound it by 4(||f||²-||T_h f||²). Every group element is a product of <=C sqrt(b) such g by compact connectedness. Telescope the unitary translations and integrate the final element against Haar. This gives

    ||T_h||_(mean zero) <= 1-c/b.                          (EG6)

The argument applies to inverses and fixed inserted translations. Conditional on the remaining history each loop product is therefore within C b^(d/4) exp(-c n/b) of Haar in L² density by convolution, using the first selected density and all subsequent contractions. Products on the six loops are conditionally independent, so their joint TV error is at most six times this bound. This extends the thin-path application to these jointly observed seams in the original interacting periodic law, not the temporal-only transfer.

For any unit bounded function of the six products, conditional integration against product Haar now cancels in pairing with F because F is exterior-measurable and centered. Taking the sign of the actual prediction and multiplying its L¹ bound by M_F gives

    ||E[F|B0]||² <= C M_F² b^(d/4) exp(-c n/b).            (EG7)

Use componentwise estimates or the unit dual vector. Fixed physical sides, b=O(log(1/a)) and polynomial caps make this superpolynomially small. This concerns six thin loops only. No deletion of all periodic holonomy or global topology is licensed.

### 4. All remaining steps close actual plaquettes

![One slice of the reveal order](figures/YMEndpointReveal.svg)

Complete the two slices in any fixed interleaving of the following orders. First fill the missing nonwrapping links in decreasing order of axis i=3,2,1 and increasing sum of the start coordinates within each axis. If an i-link is missing, a later coordinate j>i is positive, else it is a tree edge. The i-link one step down in j is already present and so are both joining j-links. Next fill the wraps of each axis i in increasing transverse coordinate sum. The wrap at transverse zero is already known. For any other choose a positive transverse j, using the previous wrap one step down and the two nonwrapping j-links. Thus the hypotheses of EG4 hold at every step. Closing faces are distinct since once completed no edge is missing on that face. The order is deterministic and does not change the measure or cut the boundary.

Let r_i be the prefix immediately before link i, g_Fi its centered prediction increment as in EG5. Conditional expectation and orthogonality, not spatial independence, now give

    E_j-delta D_j = e0-delta d0
      + sum_i E [ ||g_Ui||² - delta ||g_Vi||² ],             (EG8)

where e0,d0 are the B0 prediction squares, paid by EG7. Each difference has both original endpoint weights, by EG1. This also gives the exact individual sums E_j-e0 and D_j-d0. It avoids summing overlapping final-link residuals, which could multiply a single high-order interaction by its number of coordinates. By contrast a direct lower bound on each increment ratio would be too strong: e.g. in a reflection-symmetric half with a self-adjoint mark the first contrast changes sign and the second does not on exchanging the two ends. No pointwise comparison is being inferred.

### 5. Compute the remaining signed source before normalizing

At step i, denote by Y the entire original history except the new link. On its actual law given the prefix, let S be the six oriented staples in the real matrix space, summed so that the t-dependent exponent is b times the normalized real inner product <rho(t),S>. This includes the two temporal faces with the original temporal links. The chosen closing face is already known except for t. Write h_S(t) for the Haar-normalized exponential. F is Y-measurable because of the blank pad. The only hidden variable which enters the likelihood of t is S. In particular, with averages conditional on r_i and an independent conditional copy denoted by primes,

    q(t) = E h_S(t),
    B_F(t) = q(t) g_Fi(t) = E[(F-E F) h_S(t)]
           = E[(F-F')(h_S(t)-h_S'(t))]/2.                  (EG9)

This follows by disintegrating the original law, so the distribution of Y includes the integrated one-link partition. Do not draw Y with the link deleted from the action. The signed summand in EG8 uses (||B_U||²-delta ||B_V||²)/q integrated in t and prefix. A prefix-known staple cannot be discarded from h_S's normalization. The full exterior conditional variance of F at this link is zero, yet EG9 can be nonzero.

There is an absolute tail payment on this *coupled* readout even when q is small. Put x=b(6+<rho(t),S>) in [0,12b]. In the numerator of h_S use sum_(l=0)^N x^l/l! in place of exp(x), keeping its exact shifted partition. With N+1>=24 e b the pointwise relative remainder is <=2^(-N-1) by Taylor and the factorial lower bound. Thus for a single prefix

    ||B_F-B_F,N|| <= 2 M_F q 2^(-N-1),
    int ||B_F-B_F,N||²/q dt <=4 M_F² 4^(-N-1).            (EG10)

One can center the polynomial by subtracting its Haar mean times q if desired, which only reduces the weighted error. This is a cutoff on the *numerator*, not on the reciprocal density or the Gibbs action. In real coordinates of the fixed representation the uncentered polynomial has at most binom(N+D,D) coefficients, D=2(dim rho)². Its coefficients are actual conditional signed moments of the full staple sum with its own inverse partition. Use the same expansion on all five placements before taking either squared norm. For H steps choose N=ceil(24 e b+log²(1/a)) on the fine mesh. Summing the error in the direct sum of the L²(dt dnu/q) spaces costs at most 2 sqrt(H) M_F 2^(-N-1) in norm. The difference of squared norms costs that quantity times twice the original norm plus its square. H is at most twice the number of spatial links, so under the stated polynomial caps and fixed physical geometry the signed error is superpolynomial. This proves a relative o(D_j) only in the fixed-j inner limit with positive limiting D_j. It does not identify any fixed Taylor degree as dominant or give a small number of exterior variables.

The physical obstruction is the coherent conditional correlation in EG9, on the revealed prefixes with the remaining interacting law. Neither EG4 nor EG10 estimates its sign in EG8. Section 6 calculates the contribution of the two temporal staples to EG9 jointly with the still unobserved spatial staples by conditioning on the entire endpoint complement of t. This separates the response due to changing that complement from the normalized one-link curvature and tests whether reflection removes either term. No new necessary condition on a per-link ratio, no interchange of late j with mesh or volume, and no assertion of a uniform physical rate.

[Gram controls](../../scripts/check_ym_endpoint_gram.py), [reveal controls](../../scripts/check_ym_endpoint_reveal.py) and [scalar Lean source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean). The analytical estimates concern the original finite law under the cited hypotheses. Finite checks do not replay the Wilson integrals, the inherited input, the continuum construction or a kernel proof.

### 6. Direct temporal response and the common moving suffix

The next calculation in section 5 can be done without an inverse covariance or an interpolation through rare intermediate link values. Freeze r and denote the remaining endpoint links by z. At fixed z change t to u in the history. Write L_s for the exponential of the change of the four spatial log weights and L_+, L_- for the exponentials of the single temporal face changes on the inserted and returning halves. They are ratios, with the old weight in the denominator. Let E_t^z condition on the full endpoints (r,t,z), E_t condition on (r,t) alone, f_t^z=E_t^z F, and m=E_t^z L_+. Reflection and conditional independence give E_t^z L_-=m and E_t^z(L_+ L_-)=m². Thus

    k_u²/k_t²=L_s m²=:R,   E_t R=q(u)/q(t),
    f_u^z-f_t^z=Cov_t^z(F,L_+)/m,
    f_r(u)-f_r(t) =
      [ E_t (L_s m Cov_t^z(F,L_+)) + Cov_t(f_t^z,R) ] / E_t R.   (EG11)

The last covariance is over z at t. The two terms follow by adding and subtracting the new suffix average of the old prediction. The unused temporal face cancels from the direct response but contributes a **second** copy of m to the suffix likelihood. The spatial staples disappear from the fixed-z prediction difference, not from the suffix. Any already revealed spatial face ratio depending only on r,t,u divides out of both numerator and denominator. This removes the closing staple exactly from the difference calculation, though it remains in the q(t)q(u) weight of EG8. When z is empty only the inserted temporal covariance remains. Equivalently the final determinant in EG2 is, up to order sign, k_t² sqrt(L_s) Cov_t^z(F,L_+). There is no inverse temporal likelihood in this minor.

For a symmetric version put a(z)=k_t/sqrt(int k_t² dz), b'(z)=k_u/sqrt(int k_u² dz). (Here b' is a density amplitude, unrelated to beta.) The very same normalized difference is

    int a b' (f_u^z-f_t^z) dz
       + int (b'-a) [b' f_u^z + a f_t^z] dz.               (EG12)

In the first integral a b'/m = k_t² sqrt(L_s)/sqrt(int k_t² dz int k_u² dz). In the second one may subtract the same constant from both predictions since int (b'²-a²)=0. Reversal of u,t negates both integrals together, so integrating their cross term under the symmetric two-draw law does not remove it. For example take a=(3,4)/5, b'=(4,3)/5, f_t=(1,0), f_u=(2,0). The terms are 12/25 and 11/25. Choosing f_u=(1/2,0) gives -6/25 and 5/25. These are conditional algebra tests, not Wilson samples. Keep the two terms together in EG8. The remaining calculation is to estimate the signed squared sum for the two physical contrasts across the prefixes, including the moving suffix. A bound on the last-link temporal covariance alone misses all preceding changes of the exterior distribution.
