# P.25 — gradient-weighted midpoint free energy and actual nested separator geometry

7 December 2026. Johl Brown / DASHI; JMD/meta-introspector provenance separately retained. Entry #1557 a7fca87ac25b01b3eb033288135b6d97c29d0690. Read actual Paper 0 portfolio §10–11 at 936e9be108e3b41bd283e862e51191f11aadd66c (blob 5104657797001df2f0ff987dab553579a06aab47), its proofs/paper0/StrictMarginExact.lean pair_cost_residual (blob 2148a682531324aee9cb4abc0e630f5a08c38f3a), actual P.23–24, #1559 2b0ec94e GovernedIndexedResidualCubeExact (5c811d66aa9a12d8ef4a8f3994349b73e7dc9fda) and IndexedCubeGeometryChartExact (de4c70b41d0ea476999deb66c3f9ce6fe9ceeed4), #1567 c2d3a77a, #1291 e637a9a2, #1536 4a6e4cca metadata. Paper 0 gradient Jensen and contextual enabled diamonds are prior DASHI work, not claimed new here. Classical Bhattacharyya/Hellinger affinity, Jensen log-partition divergence and exponential-family covariance identities: Frank Nielsen, Revisiting Chernoff Information with Likelihood Ratio Exponential Families (2022), https://doi.org/10.3390/e24101400; relative entropy chain rule/data processing: Cover and Thomas, Elements of Information Theory, 2nd ed., §2.5. Orthogonal conditional projection, Fubini and graph separators standard mathematics. Wilson/Lüscher/Bałaban, Liu–Wong–Kong, BBLR v7 and October donor attribution as P.23–24. The following source-specific midpoint, clock and exact nested separator construction is DASHI's extension. No external analytic theorem promoted or donor acceptance widened.

## 1. Paper 0 ingress and exact improvement on the actual conditional history

Use P.23's same-C conditional pair experiment; W=|f(x)-f(y)|²/2, r=E W, V=E Var(f(X)|C,Z). Paper 0 §10 proves V>=r exp[-B_+/(2r)], B_+=E[W Delta_+], or r<=exp(L/2)V+B_+/L. Keep the original source. For r=0 all inequalities below involving its reciprocal are interpreted by the trivial zero residual case. For finite original cutoff and volume the conditional densities are positive; fix x,y in same fibre and use the literal P.23 complete swap with deterministic rooted gauge alignment (or raw identity gauge). In the aligned coordinates the one-copy full histories have unnormalized weights w_x,w_y on the same Haar carrier; their ratio differs only in original middle temporal plaquette rows. The alignment leaves observed endpoint coordinates unchanged. Both conditional normalizers cancel in the full pair swap as in P.23.

Define F(t)=log int w_x^(1-t) w_y^t dH, J=F(0)+F(1)-2F(1/2). For the normalized full history densities, Hellinger affinity squared is exp(-J), exactly the expectation of exp(-Delta/2) under the full aligned pair. The observed endpoint affinity is no smaller by conditional Cauchy–Schwarz. Therefore P.67 yields

    V >= E[W exp(-J)] >= r exp(-mathcal J/r),
    mathcal J=E[W J].                                  (P.86)

This is the original Paper 0 Jensen receiver with an exact midpoint cost. At finite cutoff differentiation under the integral is legitimate since the score s=log(w_y/w_x) is bounded for fixed original source volume (x-only factors may be removed; no uniform bound asserted). On interpolated law L_t, F'(t)=E_t s, F''(t)=Var_t(s). Integration on [0,1/2] and [1/2,1] gives

    J=int_0^1 min(t,1-t) Var_t(s) dt,
    F'(1)-F'(0)=KL(L_x||L_y)+KL(L_y||L_x).               (P.87)

The signed expectation of the full pair action change equals this latter symmetrized entropy exactly, so

    0<=mathcal J<= (1/2) E[W Delta] <= B_+/2.

This is a genuine weakening of the positive action budget, not a different sufficient architecture. The source score is the actual signed sum of changed middle temporal plaquette rows. In its variance, keep all signed connected mixed covariances; do not bound them by absolute row count unless the resulting physical scale is adequate. The actual normalized generated score/total-covariance owners are the natural mathematical producers. The midpoint interpolation is a conditional source family, not an interpolated physical Wilson theory or a new actor. On each time side the full history conditioned on x factors as its first-step law (including actual temporal links) followed by a common conditional kernel given the first raw next slice. That kernel is independent of x; middle gauge alignment affects only first temporal links. Thus the full-history likelihood ratio, affinity and entropy are exactly those of the first-step joint law, regardless of length. The two sides factor given x, so the two-sided midpoint cost is the sum of the side costs, and the mixed past/future covariance is zero at fixed interpolation. Actual reflection gives equal costs when the same gauge alignment and reflection convention are used. Passing to the endpoint marginal only decreases affinity cost and relative entropy. No claim that remaining spatial score covariances are zero.

## 2. Actual local score bound and microscopic observation clock

Let D=sum_e d_e over the aligned changed spatial links on one side, with d_e the normalized faithful representation chord of P.71. The oscillation over first-step history of s is <=2 beta D: each linear trace difference has range length <=2 beta d_e. For any strictly positive ratio sqrt(w_y/w_x)=u in [l,h], the identity u²<=(l+h)u-lh and the exact square ((l+h)E u-2lh)²>=0 give

    (E_x u)²/E_x u² >= 4lh/(l+h)².

With h/l<=exp(beta D) this gives, on one side,

    J <= 2 log cosh(beta D/2)
      <= min(beta D,(beta D)²/4).                        (P.88)

Proof of last two elementary bounds: cosh z<=exp(|z|), log cosh z<=z²/2 from tanh z<=z for z>=0. This holds for every group, arbitrary latent h and frozen exterior at finite cutoff. It is a literal local source estimate, not a bound on all same-C pairs of extensive support. For full complement of a single raw link use the identity gauge, D<=2, and conditional expectation on that raw complement preserves physical gauge-invariant functions by equivariance. Thus the local residual satisfies r<=cosh²(beta) V_1, with V_1 using only X_1 as observed slice. More generally use any actual aligned pair with D uniformly bounded. This recovers the scale of the existing §11 single-link likelihood comparison for conventional SU(2), beta=(11/(3 pi²)+o(1)) log(1/a), not a new all-group collective bound. Do not multiply by the number of links or infer tensorization from it; all-group running constants must be matched to actual representation and clock.

One-ended observation is valid independently of P.68's two-ended improvement: stationarity and reversibility on the actual physical sector give E[f(X0)|X_b]=P^b f(X_b), hence V_b<=1-exp(-2ab m)<=2ab m for a normalized spectral vector with H_a<=m. For b=1, V_1<=2am. Full-history one-sided costs avoid paying both temporal arcs. On any collapsing sequence m_a->0 and r_a>0, (P.86) implies

    mathcal J_a >= r_a log(r_a/V_1).                    (P.89)

If limsup mathcal J_a/log(1/a)<=chi, then limsup r_a<=min(1,chi): on subsequences r_a>=delta>0, log(r_a/V_1)>=log(1/a)+log(delta/(2m_a)); for small a the latter correction is nonnegative. In particular mathcal J_a=o(log(1/a)) suffices for full visibility, not merely O(1). More generally use the actual -log V_b as denominator when observation time grows. If instead mathcal J_a<=lambda r_a log(1/a)+O(r_a), lambda<1, (P.86) directly gives r_a<=const a^(1-lambda) m_a. For the actual same-C retained window P.58, ||E_c f||²<=M/w_a, w_a->N, the sufficient joint contradiction is

    chi + M/N < 1.                                      (P.90)

The two-ended bounded-physical-duration Paper 0 criterion still valid; one-sided microscopic observation is an alternative, not a substitution of clocks in the retained window, which stays at fixed physical duration. This is a source-facing relaxed budget, not a proof that actual extensive thin/mixed costs have the required slope. The global missing estimate is the weighted signed covariance budget (P.87) or a cheaper endpoint marginal, including exact multiplicities and common retained readout, and the strict retained window. P.23 surface both-copy compatibility remains necessary if using those tail estimates.

## 3. Contextual cubes and multiplicities: exact cost rather than endpoint analogy

The Paper 0 typed enabled diamond theorem applies to likelihood marginalization on the same positive finite source: for retained coordinate sets I and I+i, the joint marginal log likelihood ratio ell_I=log(p_I/q_I) has increment ell_(I+i)-ell_I=log(p(i|I)/q(i|I)) on actual admitted values. Both orders on an enabled diamond telescope to the identical joint ratio; costs are signed. Integrating under p gives the KL chain rule and actual nonnegative conditional KL increments, on each correct prefix law. The same holds for q with reversed ratio, hence symmetrized KL; conditional integration/data processing lowers the total. If W depends only on the original fixed pair x,y, multiplying by W and integrating over that pair preserves these identities. Taking positive parts of signed increments before summing does NOT preserve equality. If a chart changes observations, the density Jacobian and actual conditional base law must be included. These are actual finite source maps; no identification of distinct histories by endpoint equality, no arbitrary noncommuting switch reordering. Use original factor labels, counting each occurrence once, as in the pointed finite weighted reindex principle. The prime orbit decomposition is not a Yang–Mills spectral premise. Signed score covariance sums similarly require original row multiplicities, not set deduplication. Exact commutation of independent component integration follows from Fubini, not from asserting all gauge moves commute.

## 4. Pay P.24's nested separator geometry on the actual generated factors

Fix original periodic axes of length L_i>=n_0, choose integer 2<=d<=n_0/12. In each axis place coarse retained planes at 0,d,2d,...<L_i, including the actual final seam gap. Refine by splitting every gap of length >=2 at its integer midpoint until all original bases retained. At depth k every gap length <=ceil(d/2^k); use same refinement depth in all axes (already saturated axes unchanged). The original full set is the union-of-planes readout at the finest stage; eliminate in reverse order. Retain all outgoing link coordinates at any base on a plane.

At each fine readout S_j its actual marginal admits the P.24 original direct factor description: retained-only original rows and one exact integrated weight for each original open fine cell, supported in its closed fine cell. This description is valid irrespective of how the preceding eliminations were performed (positive Fubini). For the next coarser retained set S_(j+1), each fine closed cell is contained in one coarser closed cell, and can meet the interior of at most one coarse cell. Original plaquette base rows also meet at most one coarse open cell because of the retained base layer. Consequently partition the newly eliminated S_j minus S_(j+1) by coarse open cells; no actual factor meets two different eliminated blocks, even on the periodic seam. Every retained neighbour of such a block lies in the same closed coarse cell. Multiple pieces in that cell can be taken as one block; no claim that they are connected. This proves the factor-separator hypothesis for every step, with h_j equal to a bound on coarse gap length in original base units. After elimination regroup the original factors by their original coarse cell to recover the direct marginal description; repeated integration has exact multiplicity, no spurious shared row or unaccounted scalar normalization.

With K=ceil(log2 d), the reversed sequence of h_j is bounded by ceil(d/2^k), k=0,...,K-1, hence sum h_j<=2d+K<=3d. Thus the actual refresh width after all nonempty eliminations satisfies

    n_J=n_0-2 sum h_j >= n_0-6d >= n_0/2.               (P.91)

At every step 2 h_j<n_j (n_j>=n_0/2 and 2d<=n_0/6), so P.81–82 apply. In particular a strict retained BP margin w_* on the final actual separator law implies

    w_fine >= (1/16) min(1,w_*).                       (P.92)

There is no unproved nested geometry premise for this explicit tower. Plane density in each axis is <=1/d+1/L_i, so union density <=4/d+sum_i 1/L_i (<=8/d); at fixed physical n_0 a and d comparable n_0 this removes a fraction tending to one of the original link bases. The final physical separator still has order a^-3 retained coordinates per fixed physical volume, and generated factors may have physical range of order da. This neither proves weak interaction nor a positive w_*; exact marginalization cannot turn a massless theory into a gapped one. P.24 original BP route now has explicit bounded erosion and no auxiliary fibre/geometry hypothesis. Its open source is the induced separator-law IR margin and normalized temporal marks/direct P.84 growing-period estimate. Do not identify auxiliary refresh with P.23 stationary transfer.

## 5. P0 and verification

Use the same reviewed A/C witness, OPE replay and native correspondence separate. B primary periodic P.45 remains available; exact separator ascent P.91–92 is a candidate engine. Stationary alternate B1 now needs actual weighted midpoint covariance cost below logarithmic slope 1-M/N (or bounded budget on physical duration), actual retained window and selected actor correspondence. Neither global cost nor strict margin has been established. No cumulative requirement to finish both. Direct growing-period positive spectral test still needs normalized marks or direct signed decay. Actual source mathematical proofs above are not kernel replay.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_pair_midpoint_separator.py: 212638 exact Fraction and integer geometry assertions PASS, git hash-object 062b88dd46eb05294a7001eae9d43a252a0e8e69. Covers finite square-likelihood partition ratios, exact scalar affinity lower bound, product observations, conditional ratio multiplicity/order, data-processing cell CS, arbitrary periodic gap refinement and actual 4D plaquette/factor closure geometry. No continuous Wilson integration, global covariance budget, physical BP, mark normalization or Agda/Lean kernel acceptance. No CI, merge or master changes; both Clay flags false.
