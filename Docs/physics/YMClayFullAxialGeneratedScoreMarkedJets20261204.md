# P0-A/B — full axial generated action, score projection and marked jets (2026-12-04)

Status: actual finite continuous-source mathematical derivation, exact finite regression executed, Agda differentiation/Haar calculus weld not kernel accepted. Both Clay flags remain false. No new postulate or independent RG/continuum source.

## 1. Reuse and scope

Use YMClayActiveAxialSourceWholeSpine20261203.md §1, YMClaySUNWeightedDisjointPairFibreReparamExact, YMClayW1SuccessiveEffectiveBlockingCoreExact (actual effective trajectory), YMClayNativeEffectiveRefinementCenteredSourceExact (same normalized fine pullback), YMClayTerminalAllGroupUniformMarkedUV20261204.md §4 (integrated-link Haar Schwinger–Dyson), and BalabanFiniteRGTotalCovarianceExact (finite rational algebra; its physical real version must retain actual conditional measures). The current #1557 head 8305ec34 already extends the affine trajectory barrier. #1536 de3fefc9, #1444 269a096d and #1281 b1edbf15 retain the published active-history and CMP source owners. This is a targeted audit, not an exhaustive historical search.

Actual setting: fixed connected compact simple G, faithful unitary rho of dimension d, normalized Haar, Wilson S=beta sum_p (1-Re tr rho(U_p)/d), beta>=1; periodic four-dimensional fine side >=4. Use norm |v|²=tr(d rho(v)* d rho(v))/d on its Lie algebra. Positive axial paths of length B have disjoint original links, including first-link pivots; the existing explicit label decoder and Haar reparameterization give U=R(W,V), where W is the actual path-product coarse field and V contains every tail and spectator. By composition this is the actual repeated axial marginal at any depth (including finite non-dyadic B as a direct path map). No claim that this is printed CMP98 Q or the native 16-path average. Their nonlinear lift, Jacobian and history constraints still need source-specific estimates.

Let p(W)=int exp(-S(R(W,V))) dH(V), p_F the same integral with fine mark F inserted, A=-log p, m_F=p_F/p. Smoothness, positivity, finite compact carrier justify differentiation under the integral at each finite cutoff; no uniform derivative-interchange assertion across cutoff limits. Conditional expectations below refer to this full source. Normalize the joint source by its one original partition function.

## 2. All-depth exact derivative and covariance weld

For a deterministic coarse Lie-algebra direction v=(v_e), let D_v act by left multiplication exp(tv_e) W_e; X_v acts on the first fine link of each path by the same multiplication. The first-link inverse U_0=W P(V)^-1 gives X_v lifting D_v at fixed V exactly, even for noncommuting tails. Product Haar is invariant under this fine flow. There are no duplicated pivot directions, so its fine l² norm equals the coarse l² norm. Put Z_v=X_v S.

Differentiation gives:
    D_v A = E[Z_v|W],
    D_v m_F = E[X_v F|W] - Cov(F,Z_v|W),
    D_v D_w A = E[X_v X_w S|W] - Cov(Z_v,Z_w|W).
All identities retain the original fine mark, no multiplication of separately averaged marks. For ordered noncommuting directions retain the displayed order, no symmetry assertion for the nonsymmetric differential operator. In particular the diagonal second derivative is the conditional Hessian minus the conditional variance, not plus.

On the full fine source Haar IBP gives E Z_v=0 and E[Z_v F]=E[X_v F] for smooth real F (complex by linear extension). With F=Z_w, total covariance from the existing owner gives:
    Cov(D_v A,D_w A)
        = E[X_v X_w S] - E Cov(Z_v,Z_w|W),
    Cov(D_v A,m_F)
        = E[X_v F] - E Cov(Z_v,F|W).
In particular if the fine pivot supports share no plaquette, the direct term for the score pair vanishes EXACTLY; and if F is independent of the pivot links of v, the direct mark term vanishes. The surviving coarse covariance is then the negative averaged conditional covariance, not an uncontrolled extra term for these particular marks. This is a real same-law cancellation and is distinct from a decay estimate. For arbitrary non-score physical curvature marks the direct term is not zero and the coarse law remains independent work. Apply the existing centered and total-covariance receivers to these exact marked identities, not to a substitute coarse bare action.

## 3. Actual volume/depth-uniform score estimates

For each plaquette the normalized trace and Cauchy–Schwarz give
    |X_v² s_p| <= (sum_(fine e in p) |v_e|)^2
                    <=4 sum_(fine e in p)|v_e|².
For a repeated insertion use |tr(A²U)|/d <= |A|² by HS; distinct insertions use the same two-factor HS bound, all other factors unitary. Orientation/inversion only changes signs/order. Each fine link is in six plaquettes. Consequently |X_v² S|<=K_v=24 beta ||v||²_2 on ALL fields, independent of volume and B. In particular D_v² A<=K_v pointwise; no lower bound follows.

Haar IBP with exp(t Z_v) yields
    d/dt log E exp(t Z_v) =
       t E[ (X_v² S) exp(t Z_v)]/E exp(t Z_v).
For t>=0 bound by t K_v; use -v for negative t. Thus log E exp(t Z_v)<=t² K_v/2. Conditional Jensen gives the same bound for D_v A under the actual surviving coarse law. Equivalently, by IBP on powers, E Z_v^(2k) <= (2k-1)!! K_v^k, and the identical bound holds for the projected coarse score. This is stronger than individual one-link moments: for all simultaneous deterministic directions the score field is subgaussian in its l² coefficient norm, with covariance operator <=24 beta I (in the stated metric) on both fine and coarse carriers. Projection is a genuine contraction in L^p and does not accumulate an extra factor per blocking step, because the lifts use disjoint original pivots directly.

For p>=1, conditional Jensen and the second derivative identity also give
    ||D_v² A||_p <= K_v + ||Z_v||_(2p)^2
    <= C_p beta ||v||²_2.
The first inequality uses 0<=Var(Z|W)<=E[Z²|W]. This is an integrated bound under the actual coarse law, not a pointwise lower Hessian estimate or small irrelevant norm.

Example of a genuine distributional smearing bound in four dimensions: with original or fixed-grid coarse scores, define beta^(-1/2) a_grid² sum_e f_e Z_e (coarse score if using coarse grid), for bounded compactly supported deterministic test directions sampled on that grid. Its subgaussian variance proxy is 24 a_grid^4 sum_e |f_e|², uniformly bounded on compact physical supports. This gives all fixed moments and a distributional l²-test modulus for these equation-of-motion score marks. It is NOT the renormalized curvature or stress field, not a gauge-invariant local-field noncollapse proof, and not the same as a physical beta_j running law: beta is original bare beta. No claim about stochastic dynamics.

## 4. All-order actual marked density jets

For ordered deterministic directions v_1,...,v_n, n>=2, differentiating the literal four-link plaquette trace gives
    |X_1 ... X_n S| <= C_(n,d) beta product_i ||v_i||_2.
Indeed expand the ordered insertions over four link slots. For each plaquette the absolute trace is bounded by d^(n/2) times product_i sum_(e in p)|v_i(e)|, by operator norm <=sqrt(d)|v| and unitarity. Sum over p using Hölder with n equal exponents and l^n<=l², then the same incidence bound. For n=2 the sharper 24 bound above applies. These derivatives are on the original fine source, not a hypothetical generated action; compact smooth G is used here.

Write I for an ordered index list and X_J for a subword in its inherited order. The ordered Leibniz expansion of exp(-S) gives the set-partition polynomial:
    B_I = exp(S) X_I exp(-S)
        = sum_(partitions pi of I) product_(J in pi) (-X_J S).
Induction by applying the next derivative proves the formula: derivative hits either a preexisting block or creates a singleton. No permutation of noncommuting X operators within a block. With beta>=1, all singleton factors are bounded in arbitrary finite L^p by C_p sqrt(beta)||v_i||_2, all blocks of size k>=2 by C beta<=C beta^(k/2) times their norms. Holder gives
    ||B_I||_p <= C_(n,p,d) beta^(n/2) product_i ||v_i||_2.
As p^-1 D_I p = E[B_I|W], the same bound holds for normalized raw generated density jets at every depth and volume. Repeated derivatives of A=-log p are universal finite polynomials in those normalized jets (derive by D(p^-1)=-p^-2 Dp, with ordered product rule); Holder gives the identical beta^(n/2) bound, not a global analytic-radius statement.

For an original smooth mark F, no independence assumption:
    (D_I p_F)/p = sum_(J subset I) E[(X_J F) B_(I\J)|W].
Thus, for p>=1,
    ||(D_I p_F)/p||_p <=
      sum_(J subset I) ||X_J F||_(2p) C_(n-|J|,2p,d)
        beta^((n-|J|)/2) product_(i notin J)||v_i||_2.
The empty jet is 1. Quotient differentiation and Holder yield corresponding bounds for D_I m_F using the same finite set of derivative norms of F (increase moment exponents finitely as needed). In particular F independent of all selected pivots has only the empty-J term in its raw jet; its normalized conditional moment still differentiates through the denominator. For products keep the full original F=F1...Fk and use the same formula. This supplies genuine all-order integrated source control for pivot-independent marks with uniform microscopic moments and for smooth original marks with paid derivative norms. It does not pay the requisite common analytic-radius, coincident renormalized operator mixing or spatial connected bounds of full R07. Fixed n constants are not shown factorially controlled uniformly n, and bare beta is not replaced by beta_j.

## 5. Exact obstruction to global Hessian coercivity

Freeze all links except two consecutive collinear positive links U,V on a fine periodic side>=4 to identity. They share no plaquette and each is in six plaquettes. In SU(2) with defining representation the conditional source is proportional to exp[c(Re U+Re V)], c=6 beta. Block W=UV. Under normalized Haar in V its density is, up to constant,
    p(W)=int exp[c ((1+w0)v0+w_vec dot v_vec)] dH(V)
for unit quaternion W=(w0,w_vec). At W=-1 the tail law is Haar. Along W(t)=exp(t i)(-1) the conditional first derivative has mean zero, variance c²/4, and mean original second derivative zero. Hence A''(0)=-c²/4<0 exactly, by the identity of §2. Equivalently p(W) is the radial moment function M(c|1+W|) with M(z)=1+z²/8+..., and |1+W(t)|²=t²+O(t⁴). This is a frozen-complement actual Wilson fibre, not the entire periodic all-spectator marginal. It disproves a uniform positive lower Hessian claim for all frozen exteriors/coarse backgrounds; not a counterexample to good-chart constrained coercivity, to the full marginal necessarily, or to YM.

Accordingly R02 should retain the existing W45 regular-relative Hessian and actual outer sectors. The score variance correction is now a concrete target; one cannot promote the upper semiconcavity estimate, integrated L^p control or the conditional contact cancellation to that lower bound.

## 6. Ledger and reverse cut

S04: actual all-depth axial differential transport on the full path-product carrier; nonlinear published-Q/native-mean and full formal label transport remain. R01: exact generated-action derivatives, no decomposition into controlled marginal/irrelevant sectors yet. R02: actual one-sided upper and L^p Hessian bounds; conditional variance/local regular lower bound remains. R06: estimates integrate all sectors, but no absolute activity contraction. R07: arbitrary-order integrated bare-normalized source jets for the described class; renormalization, common analytic radius and local marked norm remain. R08: projected score control and exact contact cancellation against conditional covariance; arbitrary coarse curvature and physical gap remain. E02/E03/C06: uniform smeared score moments and finite Haar Ward identity only, not physical curvature/stress/continuum axioms. All 60 ledger statuses stay open or partial; no terminal promotion.

Next exact source payment: combine regular conditional connecting bounds with the all-group exceptional-event suppression on the SAME axial law to control the averaged conditional score/mark covariance in §2. Local exceptions attached to a support and rough coarse backgrounds must be treated (not just a connecting bad path). For general curvature/metric marks the surviving coarse-law term still needs an actual physical reference estimate. For the chosen nonlinear RG route, recover the exact averaging derivative and Jacobian, all-history normalizations, then use W45, the existing CMP116/W3 and UV stability consumers. Do not claim these axial identities solve R03/R04/R05 or physical crossover R09.

## 7. Local execution and formal boundary

scripts/check_ym_axial_generated_score.py: local Python Fraction run under timeout 90s, 2386 exact assertions PASS, blob ec61ab6b1ca707dfb09e4e7c24b59ad0bab74a65. Actual positive path incidence (sides 4,6,8, blocks through 8), noncommuting lift through length 13, SU(2) Haar polynomial moments through degree 12 at four frozen-complement backgrounds, independent radial-jet comparison, negative curvature at W=-1. Finite regression, not a proof by numerical sampling. Analytic proof above is source-written; Agda executable absent in this runtime, no kernel or CI acceptance, no new formal calculus authority. Reuse existing total-covariance and full-source owners; formal smooth Haar differentiation and norm estimates on actual real carriers still need source proof terms. Neither Clay flag changes.
