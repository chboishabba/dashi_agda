# TG134 — predictable divergence differences and removal of the common orbit score

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 1cf0b06f18a396f3db114758d70f84057e9d21d5, 722 commits, mergeable at entry. Reuse [TG133 CJ4, CJ8–12](YMClayP408CoherentCutJets20261214.md), [TG132 HJ6–9](YMClayP408CutHeatJets20261214.md), [TG130 CH2, CH6–8](YMClayP408CutHeat20261214.md), [TG131 SP7](YMClayP408CutPressure20261214.md) and TG68 BC5. Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445; compact heat and Peter–Weyl background Hall DOI 10.1006/jfan.1994.1064 as in CH2–10. Classical marginal log-density differentiation, weighted Bochner, conditional expectation martingales, Doob L2 maximal inequality, finite Haar inclusion-exclusion, connected log expansion, and Taylor/Cauchy estimates are prior mathematics. New DASHI deductions: frozen-predictor divergence difference and local common-reference score removal in the signed mixed prefix expenditure, plus a finite-support curvature bound for the remaining orbit score. Preserve JMD, donor, meta-introspector and reviewer provenance. No new mandatory criterion.

## IO1. Exact next-reveal payment, not the whole suffix variance

Use the original CH2 observation law at a fixed t>0, with smooth positive full density p. Reveal single spatial cut links in a fixed deterministic order (bounded-size batches also work with corresponding constants). F is the actual bounded real interior U or V with original mean zero; m_i=E[F|prefix_i], g_i=m_i-m_(i-1), h=m_last, N=E h², J=E|grad h|². All derivative vectors have the fixed raw invariant components; pad missing coordinates by zero. In earlier observed coordinates let v=grad m_(i-1), s_i=grad log p_i-grad log p_(i-1), where p_i are actual prefix marginals, and L_i=Delta+grad log p_i dot grad restricted to earlier directions for this comparison.

    E[(v dot s_i)²] =
      E[(L_i m_(i-1))²]-E[(L_(i-1) m_(i-1))²]
      = E[(Hess log p_(i-1)-Hess log p_i)(v,v)].         (IO1)

Indeed E[s_i|prefix_(i-1)]=0, and differentiation of the marginalized density gives Hess log p_(i-1)=E[Hess log p_i|prefix_(i-1)]+Cov(grad log p_i|prefix_(i-1)) on the earlier directions. Or subtract the two weighted Bochner identities on the SAME previous predictor; its Hessian and Ricci squares cancel. Equivalently subtract the two CJ11 posterior variances of the SAME predictable v, keeping the original extended score (when its frame guards hold). This is exact and nonnegative even though individual Hessian entries need not have signs. It is NOT a telescope over changing predictors. The actual mixed term remains M_F=sum_i E[g_i v_(i-1) dot s_i]. Its signed U,V combination is taken with common prefixes and actual law, not separate noises.

## IO2. Vector martingale on the entire earlier-coordinate inventory

Let S=grad log p(Y) on the full cut. Then S_i=E[S|prefix_i] equals the padded prefix score: differentiate the marginal in observed coordinates and integrate the invariant derivative in missing coordinates. Thus the actual s_i is the earlier-coordinate part of S_i-S_(i-1). No need to use a fresh raw score for each earlier link. For a revealed e,

    D_e m_i=E[D_e h|prefix_i]+E[(h-m_i)S_e|prefix_i].     (IO2)

This follows by differentiating the conditional integral; derivatives on missing coordinates are not asserted. The next sections supply a useful uniform score bound on the upper heat window.

Use defining SU2 on the nonaliased large cubic cuts, n raw links in both slices. Put z=exp(-3t), q=n z^8 (auxiliary noise parameter, NOT the BC5 contrast q_j). Take z sufficiently small, independently of n. The actual conditional orbit law r_x of the noisy cut given raw gauge orbit x is as in CH7. It can be used also conditionally on F because the original joint law of F and raw cuts is gauge invariant and F is invariant. Equivalently randomize cut gauges before adding heat, which leaves the joint law unchanged. By the CH7 deletion ratio induction for EVERY subset of cut edges, conditional density of one missing edge given all other observed edges is 1+O(z^4) relative Haar, uniformly in x. The same is true under the actual mixture p by conditional averaging. In the deletion ratio for a differentiated edge e, the ratios of graphs with e deleted are independent of y_e. Each polymer weight containing e has derivative bounded by (C z)^length (fixed first invariant derivative of the one-edge heat remainder is O(z) by Peter–Weyl at large t). Summing the same convergent geometric series gives

    |D_e log r_x| <= C z^4,   |S_e|<=C z^4.             (IO3)

All constants independent of cut volume. From IO2 and scalar Doob on E[|D_e h||prefix_i] and E[|h||prefix_i], sum over e AFTER taking coordinate maxima to obtain

    sum_e E max_i |v_(i,e)|² <= C (J+q N).              (IO4)

This bounds E max_i ||v_i||² as well. For any vector martingale A_i with terminal norm <=B almost surely, its conditional future squared increment sum is <=B² by orthogonality. Stop at first ||v_i||²>lambda and integrate lambda; this proves

    sum_i E |v_(i-1) dot (A_i-A_(i-1))|²
       <= B² E max_i ||v_i||².                         (IO5)

The proof uses the scalar conditional square budget of the full vector, not a matrix Carleson theorem or a new earlier-link count.

## IO3. Finite local expansion of the COMMON reference score

Write S^0=grad log r_1(Y), S=S^0+E[R_X|Y], R_x=grad log(r_x/r_1)(Y). Keep the ACTUAL law for all prefix expectations. Introduce a complex formal multiplier lambda on every one-edge heat remainder in CH7. For |lambda|<=c/z the same deletion induction proves nonvanishing ratios close to one, uniformly over subgraphs and x,y. The differentiated deletion ratio in the previous section has uniform bound on this disk, and the analytic branch of its logarithm gives, by Cauchy, an O(z^8) per-edge remainder after degree seven at lambda=1. The fixed-degree coefficients of D_e log r_1 are sums of functions supported on connected edge sets of at most seven edges containing e. Indeed introduce individual formal multipliers on the edge remainders; for a disconnected support the restricted orbit polynomial factorizes over vertex-disjoint components, so its log coefficient vanishes. A coefficient of total degree k<=7 is a finite sum of products of the gauge-averaged edge monomials; each fixed mixed derivative costs O_k(z^k), including repeated formal powers. The number of connected supports and multiplicities per edge is bounded independently of n. There are no degrees below four by the leaf cancellation and no short cycles on the admitted cuts.

For each such local vector function perform finite inclusion-exclusion by its product Haar conditional averages, decomposing it into functions with pure supports S: their integral over any single support edge is zero with other edges fixed. The differentiated edge e belongs to every nonzero pure support because its invariant derivative has zero Haar mean in e. Each term phi has sup norm <=C z^4 and bounded support and range. Its completion index c is the deterministic first prefix containing all of S. Before completion,

    ||E[phi|prefix_i]|| <= C z^8,  i<c,                (IO6)

by integrating one missing support edge conditional on all remaining edges using the uniform one-edge density ratio 1+O(z^4) on the actual mixture, then conditioning back. At and after completion the conditional value is exactly phi.

Decompose each conditional-expectation martingale into its process stopped at c-1 and the single completion jump at c. The sum of stopped processes over the local terms, as a vector of derivative coordinates, has terminal norm <=C sqrt(n) z^8, by bounded multiplicity per edge. The degree>=8 remainder martingale has the same terminal cap. Apply IO5 and IO4 to these two. At a single-link reveal, only boundedly many local terms can complete (all lie within bounded graph distance of the new edge). Their aggregate jump is supported on boundedly many derivative edges, with each component <=C z^4. Each derivative edge participates in boundedly many such completion steps. Consequently the sum of squares tested against the predictable gradients is bounded by C z^8 sum_e E max_i |v_(i,e)|². Combining the three parts yields the ACTUAL common score mixed budget

    sum_i E |v_(i-1) dot Delta_i E[S^0|prefix_i]|²
       <= C (n z^16+z^8)(J+q N)
       = C (q²+q)/n (J+q N).                           (IO7)

In particular the common reference score was not frozen at the current prefix, and its nonlocal conditional expectations were not assumed zero. This explicitly pays their precompletion innovations and their actual local completion jumps. The reference law is never substituted for the original Wilson probability.

## IO4. Remove this part over a growing segment of HJ6

For any fixed 0<theta<1/3 put q0=n^theta and t_c=(1-theta) log(n)/24. This lies strictly below SP7's t_high for large n on its logarithmic beta calendar, and above t_low. By Cauchy and martingale orthogonality sum E g_i²=N (or <=N if starting from a nonempty prefix),

    |M_F^0(t)| <= C sqrt(N(t)) sqrt((q(t)²+q(t))/n
                                             * (J(t)+q(t)N(t))).

Integrate over [t_c,t_high], using N(t)<=N(0), int J dt<=N(0)/2 and q(t)=q0 exp(-24(t-t_c)). Integrating the two terms separately by Cauchy for the J factor and the geometric integral for the N factor gives

    int |M_F^0(t)| dt
      <= C N(0) [(q0+sqrt(q0))/sqrt(n)
                          +(q0^(3/2)+q0)/sqrt(n)] = o(N(0)).   (IO8)

Thus on the HJ6 slow-witness calendar E_j=O(D_j), the common-score contribution to the SIGNED U,V mixed innovation sum is o(D_j) on this whole upper segment, including a growing part of the previously active window. No assumption of a positive margin was used. The total HJ6 integrand includes the direct gradient increments and all remaining mixed terms; IO8 does NOT estimate their signed difference, nor remove the entire upper segment from HJ6. The fixed single-link order is a permissible expansion of the full original cut; no order-dependent physical Markov assumption.

## IO5. Weld the surviving score to actual local relative curvature

For each coefficient through degree seven of D_e log r_x, the local connected support dependence on x is independently gauge invariant, as is each gauge-integrated monomial. Gauge-fix a spanning tree of that finite support. On the nonaliased cuts every remaining loop fits in a box of bounded diameter and is contractible there. The chord holonomy distance to identity is bounded by the sum of distances of a bounded inventory of spatial face holonomies in that box (fill the finite tree loop by commuting coordinate steps, retaining conjugations). Hence the sum of squared chord distances is <=C sum of the original face deficits d_P=1-Re tr(U_P)/2 in that box, by quaternion angle/chord comparison. At the identity chart the first derivative of this smooth coefficient in every chord vanishes by common root conjugation: a linear invariant covector on su(2) is zero. Taylor along the chord geodesics, with the uniform fixed-order second x derivatives and one y derivative of the heat remainder O(z) per factor, bounds the difference from the flat input by C z^k sum_near d_P for degree k. This is valid globally by the bounded length of geodesics, not an expansion of the Wilson measure about a Gaussian or a restriction to a near-identity sample. The uniform degree>=8 remainder for BOTH input and reference is O(z^8). Bounded overlap of the fixed boxes gives

    ||R_x||² <= C [z^8 sum_P d_P(x)²+n z^16].           (IO9)

The good-set admission from CH8 has sum d_P²<=C n/beta² and P_bad<=C exp(-c n/beta²). On this actual original law, set A_i^g=E[1_good R_X|prefix_i] and A_i^b=E[1_bad R_X|prefix_i]. The former martingale has terminal norm squared <=C(q/beta²+q²/n), the latter has E||terminal||²<=C q P_bad by IO3. For the bad payment, the original bounded interior mark M and the conditional score formula with r_X give ||v_i||²<=C M² q, so martingale orthogonality pays its entire square expenditure by C M² q² P_bad. Applying IO5 to the good part yields

    sum_i E|v_(i-1) dot Delta_i E[R_X|prefix_i]|²
       <= C (q/beta²+q²/n)(J+q N)+C M² q² P_bad.         (IO10)

No replacement by a tilted Wilson measure and no raw mark cap in the good contribution. This bound does NOT make the surviving relative term small throughout the active upper window; q/beta² grows there. Nor does it supply its needed signed comparison. The remaining mixed calculation on this segment is the one common contraction

    sum_i E[(g_i^U v_(i-1)^U-delta g_i^V v_(i-1)^V)
                       dot Delta_i E[R_X|prefix_i]],

along with the direct derivative increments of CJ4; below t_c keep the original full score. No separate compulsory low-rank, private-variance, or reference-gap criterion. Need actual Wilson control of this diffuse, innovation-weighted signed curvature coupling or another direct physical route. The previous slow control remains adverse. BC5 strict margin and B2/L5 OPEN; source/all-group/same-H/independent acceptance unchanged. Both Clay flags false.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_innovation_orbit_score.py: 5,030 exact rational/symbolic assertions PASS, executed Git blob 980470818c2f46f751353cea2f5bd53543f8e032. Tests marginal Hessian and divergence identities, positive dependent binary finite histories over different orders, pure-support stopped/completion martingale split, predictable square budget, signed Cauchy and innovation telescoping, finite Z2 formal disconnected-support cancellation and heat exponents. These are algebraic controls, not verification of the continuous SU2 cluster/curvature estimates or integration of Wilson equilibrium. Lean/Agda executables unavailable; no kernel replay, manual CI or master mutation.
