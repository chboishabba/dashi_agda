# TG122 — exact collective relative-loop contact and signed periodic time window

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 bcb6caa8642a2f8d5ac45b9dbb2ba97e140f7a4c, 710 commits, mergeable at entry. Reuse [TG121 GS1–6](YMClayP408GeneratedSlabNearBand20261214.md), [P.58](YMClayTerminalSU2CoherentStapleANOVA20261208.md), [TG71/TG85/BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG113](YMClayP408GeneratedColumnHessian20261214.md), [TG110](YMClayP408MatchedCurvature20261213.md) and [UV §3](YMClayTerminalAllGroupUniformMarkedUV20261204.md). Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090; Creutz, Phys. Rev. D 21 (1980) 2308; Parisi–Petronzio–Rapuano, Phys. Lett. B 128 (1983) 418–420. Conditional expectation, finite geometric sums, spectral calculus, and compact-link multihit are classical. Preserve donor/JMD/meta-introspector/reviewer attribution. New weld is the exact local contact matrix for arbitrary chosen singleton probes (including overlapping stencils), and a same-period signed time-window majorant for the near-static band with exact cancellation of zero energy differences. Not a new required gate or a common mass gap.

## CTW1. Exact curvature and locality of the generated mark

On original nonaliased periodic SU2 lattice use GS3's w_i, k, u_i and c. Put wbar=S/6. Then G_i=(beta/2)|w_i-wbar|², sum_i G_i=k. The polynomial J_i=(k/6-1/4)G_i+k/24-k²/72. Exact bar h_i=beta(1-c)+c u_i/6 is used below instead of the truncated G2. No approximation remainder, no separate late normalization of its error. Both approaches remain available.

For every original spatial face p choose one incident spatial link e_p deterministically, repeating the same choice under temporal translation. Let h_p=beta s_p, W_p the complete history complement of e_p, g_p=E[h_p|W_p]. GS1 identifies this with the exact singleton Bessel-weighted relative-loop mark, using the six actual staples. The complete original period is used throughout; no stationary Perron conditional identification. The support of g_p is in the fixed six-staple exterior, at time offsets at most one from the center. Thus it is a local function even if the marginal law is not local. Means E g_p=E h_p.

## CTW2. Connected transport including every overlapping support

For any two marks p,q, if e_p does not occur in the support of g_q and e_q does not occur in the support of h_p, then

    E[g_p conjugate(g_q)] = E[h_p conjugate(g_q)]
                           = E[h_p conjugate(h_q)].

This is two applications of the literal conditional expectation tower, not independence of the surrounding links; sharing retained variables is allowed. In particular the identity holds at cyclic center time separation at least two, including touching width-2 endpoint slices. It also holds beyond a fixed spatial stencil radius. Define the full Hermitian connected contact matrix

    Delta_pq=Cov(h_p,h_q)-Cov(g_p,g_q).

All nonzero entries lie in a fixed bounded-degree overlap stencil, even with arbitrary deterministic per-face choices and overlapping selected links. Uniform original second moments (§3) and conditional contraction bound each entry by 2 C_G. Therefore the actual complete signed synthesis satisfies ||Delta||_op <= C'_G, by the row/column sum bound, independently of spatial volume, temporal period and beta on the stated calendar. This is a contact difference, NOT a uniform bound on either full covariance matrix. No assumed signs on off-diagonals or on the full Delta for arbitrary selection.

If the set of distinct chosen links is independent in the original face incidence (no plaquette touches two chosen links), each assigned h_p contains at most one such link. The conditional product law on the complement W of the union implies g_p=E[h_p|W] simultaneously. Then Delta is PSD, exactly E Cov(h_p,h_q|W). Entries vanish unless the assigned link is the SAME. On a shared SU2 link use the TG71 radial and transverse formula beta²[m'(t) alpha_p alpha_q + (m(t)/t)b_p dot b_q], with the continuous t=0 convention; rank <=4 before exterior averaging, not necessarily after. Group all signed marks at that link before evaluating this Gram. This pays cross-orientation contacts without pretending overlapping marks or their conditional means are independent. Arbitrary choices can use the signed local Delta above, or a color-resolved implementation with all cross-color covariance retained. No positive subtraction for cross-color choices without proof.

For a deterministic complete spatial coefficient vector alpha at each translated center t, put h_alpha(t),g_alpha(t) for the sums, Delta_alpha=Var(h_alpha)-Var(g_alpha). Time translations keep the same choice of link for each face. For a finite signed temporal coefficient vector w with distinct centers separated by >=2 cyclically, merge repeated placements first. Then exactly

    Var(sum_t w_t g_alpha(t))
      = Var(sum_t w_t h_alpha(t)) - Delta_alpha sum_t |w_t|²,  (CTW1)
    |Delta_alpha| <= C'_G ||alpha||²_2.

All covariance and variances here are on the same full original period. If the full chosen set is independent Delta_alpha>=0; otherwise use the exact signed term or its absolute bound. This uses surviving relative-loop connected correlations, not merely conditional residual variance. It also shows why the exact generated means do not make long-range correlations disappear: those correlations are unchanged. TG110's stationary bounds cannot automatically be inserted for the selected moving periodic covariance.

## CTW3. Positive average of the actual generated insertion

Let h=h_alpha, B=B_g=K H K by GS1, b even, i=l+b/2,j=r+b/2, T=i+j+b, Z=Tr K^(2T). X(h) is GS2, D=||X(h)||². Let m>=1 and integer stride s>=2; choose w0=2+(m-1)s<=T. For the averaged actual generated path mark A_m over these m center placements,

    B_A = (1/m) sum_(l=0)^(m-1) K^(ls) B K^((m-1-l)s).

This is the exact original width-w0 insertion, not a product of separately averaged laws. In the joint transfer eigenbasis set r0=min(lambda_p,lambda_q)/max(lambda_p,lambda_q), v=exp(-a nu), g_m(v^s)=m^-1 sum_(l=0)^(m-1)v^(ls). On near-static pairs r0>=v. For the orientation lambda_p>=lambda_q the entries of K^(T-w0) B_A have absolute value lambda_p^(T-2) |B_pq| g_m(r0^s); the other orientation uses B_A K^(T-w0). Combining with GS4 weight gives

    D_nu(h) <= (1-v^b)^2/g_m(v^s)^2
               [||K^(T-w0)B_A||²+||B_A K^(T-w0)||²]/Z.

Subtract the full original mean in the mark; its constant insertion commutes. Jensen on the original full endpoint law yields the upper bound 2(1-v^b)^2 Var(A_m)/g_m(v^s)^2. For h translated over time, Var(A_m) equals the original centered bare time-average variance minus Delta_alpha/m, by CTW1. It pays the complete generated mean but includes actual retained slow and static covariance.

## CTW4. Signed displaced average removes static covariance exactly

Choose d=k0*b with integer k0>=1 and w=w0+d<=T. Take s=2 (or more generally choose s,d so the distinct combined centers have cyclic gaps >=2). Set F=A_m - translate_d A_m and use the same width-w insertion

    B_F=B_A K^d - K^d B_A.

All original placements fit in the length-T bridge. For lambda_p>=lambda_q the absolute entry of K^(T-w) B_F is

    lambda_p^(T-2)|B_pq| g_m(r0^s)(1-r0^d).

For the other orientation use B_F K^(T-w). Equal energies vanish in both the original X and the signed test. On the near band r0>=v, 1-r0^d=(1-r0^b) sum_(t=0)^(k0-1) r0^(tb). Set S_k0(v^b)=sum_(t=0)^(k0-1) v^(tb). It follows, including zero near-band entries, that

    D_nu(h) <= [||K^(T-w)B_F||²+||B_F K^(T-w)||²]
                  /(Z g_m(v^s)^2 S_k0(v^b)^2)
             <= 2 Var_period(F)/(g_m(v^s)^2 S_k0(v^b)^2).     (CTW2)

This is the same original full-period law as GS4, with the signed difference integrated BEFORE taking the square. It does not assume the inserted kernel is symmetric. For real h_alpha define C_alpha(u)=Cov_period(h_alpha(0),h_alpha(u)) and A_h its corresponding original time average. The temporal coefficient vector w_t of F sums to zero; merge overlaps. CTW1 evaluates the actual variance

    Var_period(F)= 2[Var(A_h)-Cov(A_h,translate_d A_h)]
                    - Delta_alpha sum_t |w_t|²,
    sum_t |w_t|² <= 2/m.

The constant-in-time part (in particular the equal-energy thermal part of C_alpha) cancels identically. The full signed original covariance is used; no spectral-density count, no triangle estimate of separately translated absolute means. For the independent link inventory subtract the positive contact exactly. For general choices retain the signed contact or upper bound by 2 C'_G||alpha||²/m. The exact transported norms in CTW2 are sometimes much smaller than the variance; they remain available. Finite window length restricts k0 and m; cannot take them arbitrarily large on a fixed physical clock.

## CTW5. Direct relative receiver, scope and unresolved physical estimate

Let R_win denote the right side of CTW2 (either actual transported norm version or variance version), divided by D>0. Then

    q >= tanh²(ba nu/2) (1-R_win)_+.

At fixed a,b,nu every admitted longer displacement improves the explicit geometric factor S_k0, but the actual signed window variance may grow, and w<=T constrains available displacement. Thus no monotonicity of the complete receiver is asserted. On the near-static regime ba nu small, S_k0 approaches k0 for fixed k0; this is a signed contrast gain, not a gap by itself. To pay physical B2/L5, need a uniform relative signed window bound R_win<=1-epsilon on an admitted physical calendar, or another original sufficient route. The exact local generation bypasses GS6's separate relative polynomial error and separate stationary posterior, and no independent thermal occupation payment is required for CTW2. It does NOT establish the complete long-range covariance, or relate it uniformly to the late D. The same two-state slow control lambda_n=1-1/n², b=2n has collapsing q even with perfect local contact control. No claim of uniform physical decay, full fixed-smear word/compact-group coverage, selected source or independent acceptance. Both Clay flags remain false.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_generated_collective_transport.py: 1,192 exact rational assertions PASS; executed blob 48f497dd48fe5a3879982a0df321fcf637d0db61. Four coupled periodic two-bit history laws with overlapping assigned marks and exact contact orthogonality; eight finite positive four-state spectral fixtures with nonsymmetric path insertions, unequal pads and geometric averaging; six signed-window spectral fixture families, exact trace moments and Jensen, and six slow controls. Tests do not integrate continuous Wilson equilibrium or establish the uniform physical estimate. Scalar Lean source only; no Agda/Lean executable available. No manual CI, master mutation or promotion.
