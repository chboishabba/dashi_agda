# TG149 — mark-relative swap quotient and exact spectator cancellation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 c4ba5059a41d2744e5201c45fb7d789e75b77c3f, 757 commits, mergeable at inspection. Reuse [TG148 MP3–5](YMClayP408MarkedPairBudget20261214.md), [TG146 EO1–3](YMClayP408TemporalEndpointOrbit20261214.md), [TG147 GP1–4](YMClayP408GELUProductParity20261214.md), [TG145 LA1](YMClayP408LocalAcceleration20261214.md), [TG101 EG8–12](YMClayP408EndpointSwapPurity20261213.md), and Paper3's prior P.408 disconnected-spectator/two-arc cancellation and consumer-relative retained/detail owners. Classical conditional expectation, triangular discrimination, conditional variance, Hellinger data processing and tensor-product factorization are prior mathematics. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. New DASHI specialization is the weighted quotient of the actual MP3 swap experiment by the original mark consumer, its two exact projection losses, and tensor spectator cancellation at that quotient. Preserve JMD, donor, meta-introspector and reviewer attribution.

## MQ1. Forward: acquire the mark pair, not the full central boundary

Use the original three-slice placement with outer pads l,r>=1, L=l+r+2 and Z=Tr K^(2L). On the literal four observed slices x,y,p,q after integrating the middle and closing arc, define the probability P with density

    P(x,y,p,q)=K^l(p,x) K²(x,y) K^r(y,q) K^L(q,p)/Z.

Let P^s be its pushforward under exchange x<->y, holding the outer pins R=(p,q) fixed. Both have the SAME central-pair marginal pi_2 and the SAME outer-pin marginal pi=K^L(p,q)^2 dm²/Z, even with unequal pads. The first assertion is MP3 by composition and symmetry; the second follows by a change of dummy variables before integrating. Put M=(P+P^s)/2 and tau=(dP-dP^s)/(dP+dP^s). Use zero on a null denominator. This is MP3's actual outer orientation score, not an independent redraw.

For a bounded real slice mark h, v=(h(x)-h(y))/2, the original padded velocity is

    V(R)=E_P[v|R]=E_M[v tau|R],

since M is exchange invariant and v is odd. The original physical squared norm is ||V||²_pi. This remains true for a vector of original marks by linearity.

Let phi be ANY measurable slice feature which determines the chosen original mark(s). In particular phi=h suffices for one scalar, or use the actual four/six-loop invariant inventory if several original marks are required. Define the ordered feature pair S=(phi(x),phi(y)), and sigma field F= sigma(S,R). Marginalize ALL remaining central endpoint coordinates in both original laws BEFORE forming their ratio. For their pushforwards P_F,P_F^s, the actual quotient score is

    tau_F=(dP_F-dP_F^s)/(dP_F+dP_F^s)=E_M[tau|F].

This identity follows by the Radon–Nikodym characterization of conditional expectation, no product/factorized Wilson assumption. The orientation reversal is induced on S, so tau_F is odd under it. Since v is F-measurable,

    V(R)=E_M[v tau_F|R].                                  (MQ1)

It is essential that the original mark be reconstructible from phi; arbitrary compression of a signed mark needs its actual residual. In the special scalar case phi=h there is no hidden mark-reconstruction cost and no requirement to invert the original fine link geometry. The underlying conditional integration can still be expensive. All original interacting weights and the closing arc survive inside the pushforward.

## MQ2. Exact two losses, no unmarked affinity requirement

Define the scalar budgets B_full=E_M[v² tau²], B_F=E_M[v² tau_F²]. For a finite real mark family replace v² by vv^T and ||V||² by G_V=int VV^T d pi. With the same M throughout, orthogonality of conditional expectation gives

    B_full - B_F = E_M[v² (tau-tau_F)²] >= 0,
    B_F - ||V||² = E_M[(v tau_F-V(R))²] >= 0.             (MQ2)

For a family both differences are PSD with the corresponding outer products. The first loss is hidden central orientation information which cannot improve the selected signed receiver; the second is the actual unresolved variation of the remaining marked score over S at fixed R. The two losses add exactly; the first conditional residual is orthogonal to the second in the weighted scalar norm (or coordinatewise in the vector case). Consequently the sharpened necessary backward budget on the TG145 slow witness is

    b² B_F >= b² ||V||² >= (1-epsilon/12) D,
    b² [B_full - E_M(v²(tau-tau_F)²)] >= (1-epsilon/12)D.

No lower bound for any other mark or for the hidden spectator response is necessary. A strict upper estimate b² B_F <= (1-c_G)D on sufficiently soft admitted witnesses would suffice. Alternatively pay the second loss jointly and use the original signed physical criterion. These are sufficient design options only.

For each ordered S, P and P^s have the same feature-pair marginal. Let P_R|S and P^s_R|S be their respective conditional outer-pin laws, using disintegration (or finite sums). Let H_F(S) be their Hellinger affinity and T_F(S)=E_M[tau_F²|S]. The same elementary MP1 identity gives

    1-H_F <= T_F <= 1-H_F²,
    B_F=int v(S)² T_F(S) d law(S)
       <= int v(S)²(1-H_F(S)²) d law(S).                  (MQ3)

This new affinity is an actual mark-relative pin overlap: hidden links are integrated with K² and the original closing arc, not simply deleted. For general coarsenings the exact triangular-discrimination budget B_F is monotone by MQ2; do not infer monotonicity of every squared-affinity surrogate merely from ordinary Hellinger data processing. In the full Wilson law, induced dependence between retained features and hidden geometry still affects P_R|S. MQ3 does not assert a local independent-pin law.

## MQ3. Exact spectator check, resolving an obstruction to the full-boundary receiver

Consider a product transfer K=K_active tensor K_spec on the same clock and product reference, and a mark h on active slices only. This is a diagnostic consistent with the prior Paper3 factorized-spectator obstruction, not a claim of Wilson spatial factorization. The full P, P^s and trace normalization factorize across active and spectator systems. Conditional on the active mark pair S alone, the spectator outer-pin law in P_F and P_F^s is IDENTICAL, because the spectator central pair has been integrated completely and swap just renames its dummy variables. Hence it cancels from the quotient score even while its pins are retained in R. This gives

    B_F(product) = B_F(active),    ||V||²_product=||V||²_active,

and H_F(product,S)=H_F(active,S). The same holds for the physical acceleration and original BC5 squared norms by product normalization and the active-mark insertion. The product claim is not a generic independence property of Wilson fields.

In contrast full central-pair conditional pin affinities multiply:
    H_out(full central pair)=H_active(x_A,y_A) prod_j H_spec(x_j,y_j).
For N independent identical spectators with eta=E_pi2,spec H_spec²<1,

    int v²(1-H_out²) d pi_2
       = E_active v² - eta^N E_active[v² H_active²].

Thus the full-boundary MP4 affinity upper budget approaches the raw central-pair velocity square as N increases, regardless of the fixed active marked physical response. This is a precise adverse control for the usefulness of the full-boundary estimate, not a disproof of MP4 or a Wilson counterexample. In the quotient the unrelated factor cancels exactly for every N. When factors interact, the loss in MQ2 is still exact, but no spectator cancellation beyond that identity is assumed.

## MQ4. Bidi frontier and next calculation

Backward: the actual ordered slow witness requires the mark-relative weighted pin budget in MQ2–3 to retain physical velocity of order D/b². Forward: compute the original marked pair conditional laws using TG101 EG9–12 moving-suffix integration and the shared four/six-loop geometry on the retained feature. Do not estimate the full unweighted boundary affinity first. The hidden coordinates enter through the original conditional likelihood; exact factor cancellation only applies when genuinely factorized. Neither parity, a local Hessian bound nor the quotient identity proves the required uniform strict upper bound. The physical acceleration floor or direct original P.408 remains open; the old TG148 full-affinity estimate is valid but optional. No new compulsory quotient, mixing or inverse problem is introduced. General path-mark and continuum calibration guards unchanged. TG141's 60-row whole-proof crosswalk including A0.1, A0.2/C1, conditional B1/B3, G1, H04–06, V01–04 unchanged. Both Clay flags false.

Verification: locally executed OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python /mnt/data/check_ym_marked_swap_quotient.py: 1,215 exact rational assertions PASS, Git blob 73547b2ef04595458cf3ea429d397450c0598bd5 verified by hash-object and remote readback. Tests use two positive symmetric three-state matrices, all pads 1–3, four feature coarsenings, two mark selections, literal common closing arc, exact quotient and both squared losses; nine tensor spectator fixtures and six symmetric binary exact affinity-product sequences with up to twelve spectators. Finite transfer algebra only, not original continuous four-dimensional Wilson integration, proof of the physical estimate or Agda/Lean acceptance. No Lean/Agda executable on local PATH; no manual CI, subagents or master mutation.
