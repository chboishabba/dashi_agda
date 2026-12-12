# Pass 53 — shared-half signed spectral residual and capped binary count hull

12 December 2026. Research direction Johl Brown/DASHI, ChatGPT-assisted. Continue the original specialist owners, not independent terminal criteria. Standard HS trace calculus, Bessel/Jensen, integer interval arithmetic and truncated Minkowski sums retain their classical attribution. See [actual shared-half source](https://github.com/chboishabba/dashi_agda/blob/50eedb3220ca9c7b5625269cfd1e44073461cef3/Docs/physics/YMClayTerminalPeriodicThermalMarkWeld20261207.md), [forward constrained source](https://github.com/chboishabba/dashi_agda/blob/50eedb3220ca9c7b5625269cfd1e44073461cef3/Docs/physics/YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md), [actual binary arithmetic](https://github.com/chboishabba/dashi_agda/blob/b232df8d8b550e5b23d2310c2ebd8174cf8db27f/scripts/pnp_binary_joint_bounds.py), [original receiver](https://github.com/chboishabba/dashi_agda/blob/b232df8d8b550e5b23d2310c2ebd8174cf8db27f/scripts/check_pnp_binary_support_endpoint.py) and [companion Lean source](https://github.com/chboishabba/dashi_lean4/blob/b089ca33d13bdb4fb7b6b4d4bc5d3cd2305a4883/Welds/PNPBinarySupportEndpointExact.lean).

## 1. Same-law residual insertion across two actual return arcs

Fix the same original spatial cube, T=2l, positive Wilson transfer K and its physical spectrum at the admitted fixed cutoff. The two original periods T,2T share the literal first l steps, with identical conditional interior bridge given x,z. Denote short/long history probabilities mu,nu. The original source gives rho=dnu/dmu=(Z_T/Z_2T)K^(3l)(z,x)/K^l(z,x) and chi=E_mu(rho-1)^2=s3/s2²-1, with p_i=lambda_i^T/Z_T, s_k=sum p_i^k, delta=1-s2. Keep the actual Haar/physical transfer carrier of that source.

For real E in L²(mu), define A_E(x,z)=K^l(x,z) E_mu[E|x,z]. The shared conditional law makes it the SAME insertion for both traces. Conditional Jensen gives ||A_E||_HS²<=Z_T E_mu E². Thus A_E is Hilbert–Schmidt; K^l and K^(3l) are HS at admitted finite cutoff, and their products with A_E are trace class. Direct integration:
    
    E_mu E=Tr(A_E K^l)/Z_T,
    E_nu E=Tr(A_E K^(3l))/Z_2T.

Integrability under nu follows also by Cauchy–Schwarz with rho in L²(mu). On positive lambda_i set e_i=Re <i,A_E i>/lambda_i^l. Null eigenvalues have zero trace weight; no division there. Use real diagonal in the real Wilson representation, or real part for a complex carrier. Degenerate block sums are independent of basis. HS Cauchy–Schwarz justifies absolutely convergent trace sums. Hence

    E_mu E=sum_i p_i e_i,
    E_nu E=sum_i p_i² e_i/s2,
    E_nu E-E_mu E=sum_i (p_i²/s2-p_i)e_i.          (53.1)

Let s2>1/2. Since sum p_i²<=max p_i, the unique dominant p0>=s2>1/2, while every other p_i<=1-p0<s2. Put alpha_i=p_i(1-p_i/s2) for i>0. These are nonnegative (strictly positive for nonzero excited populations), and

    alpha=sum_i>0 alpha_i=p0²/s2-p0,
    0<=alpha<=1-sqrt(s2),                           (53.2)
    E_nu E-E_mu E=sum_i>0 alpha_i(e0-e_i).           (53.3)

Indeed p0²<=s2; x²/s2-x is increasing for x>=s2, so its value at p0 is no greater than its value at sqrt(s2). At rank one alpha=0; no normalized contrast is taken. Otherwise alpha>0, and the sign in (53.3) is exactly that of the alpha-weighted dominant-minus-excited residual contrast. The e_i need not be positive even if some E is positive pointwise: they are spectral insertion diagonals, not positive conditional probabilities.

Center E by its short mean c. The same construction gives A_(E-c)=A_E-cK^l. Diagonal Bessel and conditional Jensen give

    sum_i p_i(e_i-c)^2 <= ||A_E-cK^l||_HS²/Z_T <= Var_mu E.        (53.4)

Indeed each diagonal square weighted by p_i cancels the denominator lambda_i^(2l); the null spectrum only decreases the diagonal sum. Thus by Cauchy–Schwarz on p,

    |E_nu E-E_mu E| <= sqrt(chi) sqrt(sum_i p_i(e_i-c)^2).

The signed factor alpha in (53.3) is O(delta) on the high-purity strip, but one cannot replace the existing O(sqrt(delta)) bound by O(delta) without paying the actual normalized contrast. The source residual may have only the above L² bound; division by a small transfer eigenvalue prevents a uniform e_i bound from being inferred.

Apply (53.3) on the actual six orientation residuals E_p after the original local interior divergence cancellation. Then beta partial_beta psi_T=2VT sum_(orientation) sum_i>0 alpha_i(e_(0,orientation)-e_(i,orientation)). This is an exact sign reduction on the original two-period law, not a stationary eigenfunction calculation. It keeps the physical volume and all nonlinear residuals. Neither (53.2) nor (53.4) supplies a favourable sign, mesh-uniform relative contrast or full P.408 attenuation. The optional winding receiver remains optional.

## 2. Exact capped child-count extrema of the original disjoint binary cell relaxation

The original binary contrast is (2a-b,2b-a,-a-b). For a nonnegative unit-weight cell fix designated child count j>=0 and m=a+b. Then the designated and other contrasts are 3j-m,2m-3j, with third -m. With inward integer bounds (or rational endpoints rounded as below), the exact leaf mass interval is

    L_j=max(j,ceil(3j-hi_d),ceil((lo_other+3j)/2),ceil(-hi_2)),
    U_j=min(floor(3j-lo_d),floor((hi_other+3j)/2),floor(-lo_2)).

This follows by rearranging the original three inequalities, together with m>=j; every integer m in [L_j,U_j] yields the nonnegative integer pair (j,m-j) satisfying the relaxed cell box. If L_j>U_j, the slice is empty. j=0 recovers the existing axis interval. No negative or fractional weight is admitted.

For a finite disjoint cell family, define S_j as the set of attainable integer total masses in the product of RELAXED cell boxes at total designated child count j. Define H_j as empty when S_j empty, otherwise [min S_j,max S_j]. Nonnegativity gives the exact set recursion for two groups:

    S_j=union_(i=0..j) (S_i^L + S_(j-i)^R).

Every term uses only counts <=j. Extrema of each nonempty Minkowski sum add, and extrema of a union are the min/max of its nonempty summands. Consequently for j<=K the recursion

    H_j=hull union_(i=0..j) (H_i^L + H_(j-i)^R)

is exact for the extrema and emptiness of S_j, associative and safely truncatable. It is NOT exact membership inside a nonempty hull. Actual source solutions induce counts in the relaxed box product; the reverse implication is not claimed.

For an actual inherited positive parent mass strip [ml,mu], exclude j if H_j empty or disjoint from the strip. Any admissible true positive mass has child count at least the smallest nonexcluded j<=K, or at least K+1 if none. Zero possible is still tracked separately, as in the original receiver. A positive lower bound certifies a productive direction conditional on parent inhabitation, not parent inhabitation itself.

Concrete holes: for designated child 1 and j=2, take two contrast boxes with lo=(1,-2,-9),hi=(16/3,1,-4) and lo=(-5/3,0,-6),hi=(6,0,3). The exact relaxed mass slice is {5,7}; the hull is [5,7] and must not declare mass 6 feasible. Thus the hull is a safe exclusion filter, not a full conditional count oracle. For K=0 the original zero-axis interval product is filled, as proved in the companion owner.

Build per-cell tables in O(K+1) fixed-size integer arithmetic operations; two-group merge in O((K+1)^2). A balanced binary tree over c cells supports replacement in O((K+1)^2 log(2c)) record arithmetic, O(c(K+1)) storage, with structural insertion/deletion costs paid separately. This is an algorithmic bound conditional on actual acquired cells, not an implemented tree, a bit complexity clock or universal successful acquisition; charge all actual refinement/discovery and rollback. It may improve lower bounds beyond zero axes but may fail to resolve the chosen direction. Do not increase K as a new compulsory generic optimization programme.

## 3. Independent tests, formal source and acceptance

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python [checker](../../scripts/check_portfolio53_joint_residual.py), executed blob 8c2863e56724caa2fd7f7b56f1c5adee6e9c65a9: PASS 1280 exact rational shared-half spectral assertions over 128 positive reversible finite transfers with signed endpoint insertion, and22928 exact capped-hull assertions over384 random relaxed box products in both directions,3 noninterval slice diagnostics,226 lower>=2 controls (not comparative savings). These are finite comparators and exact relaxed-box enumerations, not continuous Wilson integration or original receiver runtime. The [visual explanation](../physics/figures/SharedHalfCountHull20261212.svg) was rendered and inspected, label overlap corrected and rerendered; intended inspected blob af0f608b5a0ae423cfabf93abc43b0f2d43fa0ba. [Lean scalar candidate](../../Artifacts/portfolio/Portfolio53SharedHalfCountHull.lean) source-written without placeholders; no Lean/Agda executable, no kernel. Original specialist owners unchanged. No CI, native execution, master mutation, default promotion or Clay endpoint. B2/L5 and C1 remain open; C2 retains its earlier partial payment.
