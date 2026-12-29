# TG117 — relative two-wall bounds from one original row

14 December 2026. DASHI, ChatGPT-assisted, #1589 entry 4ae0fb646. Integrated with [TG116 WT1–6](YMClayP408WeightedBC5Transport20261214.md) at 6b233de13. Continue [TG115 BW1–4](YMClayP408BidirectionalSignedCut20261214.md), [TG114](YMClayP408SeparatorMarkHessian20261214.md), [TG67–68 BC5 and TB4](YMClayP408RetainedBridgeAmplification20261210.md) and [PF1–2](YMClayP408PerronFlux20261213.md). Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. Classical Haar integration by parts, kernel Cauchy and spectral log-convexity. The signed row estimate and its application to both marked conditional terms are DASHI deductions. Prior donor/JMD/reviewer attribution retained.

## MR1. A dimension-free derivative on signed inputs

Use the original finite nonaliased periodic Wilson system, compact group with fixed unitary trace representation, beta positive. Lift to raw spatial Haar. Normalize the symmetric positive gauge-integrated transfer K to operator norm one, rescaling ALL powers including Z=Tr K^(2L) consistently. The raw lift annihilates the gauge complement. Write k(x,z,g) for its positive one-step integrand including both magnetic half factors and temporal gauges g. On the left slice use X=beta^(-1/2) times a sum of left translation generators on a fixed subset of links, with smooth Lie coefficients depending only on the OTHER links of that slice and pointwise sum of squared lengths at most one. Similarly Y on the right slice. These are divergence free, commute across slices and never differentiate their own coefficients. This permits coherent gauge-covariant probes, e.g. traceless anti-Hermitian parts of spectator loops based at the link tails projected into the Lie algebra, combined with deterministic square-summable weights and a fixed normalization. Fixed Lie probes alone have zero signed cross average for invariant marks on simple groups by independent vertex gauges and absence of invariant adjoint vectors.

Pointwise |X² log k| <= c for c depending only on representation, metric and incidence. Indeed each differentiated normalized real trace has second derivative at most C_rep times the square of the sum of incident speeds before beta scaling, by differentiating the unitary factors including inverses. Cauchy costs at most four and each link occurs in boundedly many rows. Take c large enough also for the full periodic endpoint action in either direction. No first derivative supremum is needed.

For real or complex Hilbert–Schmidt B(z,y), set P=K|B| (pointwise modulus inside the integral), t=X log k. Pointwise Cauchy followed by raw Haar integration gives

    |X(KB)|² <= P integral k t² |B| <= P (X²P+cP),
    ||X(KB)||² + ||XP||² <= c ||P||² <= c ||B||².          (MR1)

All unlabelled kernel norms are Hilbert–Schmidt. Compact smooth rows justify differentiation, or approximate B in L². In particular no Perron row approximation and no spatial volume factor. By symmetry and composition ||XY(K B K)|| <= c ||B||. The modulus is taken on the complete signed input after its internal cancellations. Applying the estimate to the five separate positive placements would lose the contrast scale.

## MR2. The endpoint likelihood pays its own score

Let W=K^L(x,y), l=log W. For either TG68 mark m=u,v put A=W m, N=||A||²=Z E_pi m². Define a=Xl, b=Yl. Use the full original two-arc score in direction X and its conditional variance Cxx given the endpoints. Differentiation of W² as in BW1 gives

    2 X²l = Cxx - E[H^0_xx | S],     2 XYl = Cxy.

Here H^0_xx is the directional second derivative of the original negative log density, bounded above by c. For real A, integrating X once gives

    integral A² Cxx = integral A² E[H^0_xx|S] − 4 integral A a XA.   (MR2)

A lower bound on X²l alone cannot absorb ||Aa||² here. Instead use the original full periodic probability, with raw score s in direction X. The global flow is Haar preserving. Taylor's upper bound on the action along the flow and change of variables imply E exp(t s) <= exp(c t²/2) for every real t. Conditional Jensen gives the same for −2a. Mixing t with a centered Gaussian of variance 1/(2c) gives E_pi exp(a²/c) <= sqrt(2). Hence with q=A²/N relative to product Haar, for N positive,

    ||Aa||²/N <= c h,   h=KL(q || pi)+log(2)/2
                          <= log(Z ||m||_infinity²/N)+log(2)/2.     (MR3)

This follows by Jensen under q applied to the exponential divided by dq/dpi. The exact entropy can be much smaller than the cap. Equally, raw bounded face slopes give a second cap a² <= C beta times the number of active links. No entropy smallness is assumed.

## MR3. Separate bounds on both BW consumers

Suppose A=K^r B K^s with r,s >=1 blank steps as in BC5 (for v include the two extra half-cell pads). For either endpoint let d be the larger of the two ratios of the norm after deleting ONE corresponding outer K to sqrt(N). Put j=||K^(r−1) B K^(s−1)||/sqrt(N). Then d<=j and

    j <= (||B||/sqrt(N))^(1/min(r,s))                         (MR4)

for Hilbert–Schmidt B by Hölder on the squared spectral entries, deleting a fraction 1/min(r,s) of both powers and using contraction. One can keep any fixed inner smoothing in B. These are norm comparisons only, with the original Z unchanged. MR1 gives ||XA||,||YA|| <= sqrt(c N) d and ||XYA|| <= c sqrt(N) j.

Write g=d+sqrt(h). With E_pi m²=N/Z, MR2–3, conditional covariance positivity and Cauchy now give

    E_pi[m² |Cxy|] / E_pi m² <= c (1+4 d sqrt(h)) =: P,
    ||W Xm||, ||W Ym|| <= sqrt(c N) g.                          (MR5)

For the literal marks with BW3 contact guards, cum(F,s_x,s_y|S)=XYm. Crucially the conditional cubic can be controlled separately even at zeros of m. Expand

    W XYm = XYA − b XA − a YA + (ab − Cxy/2) A.

Thus

    E_pi |m cum(F,s_x,s_y|S)| / E_pi m²
       <= c (j+2 d sqrt(h)+h) + P/2.                            (MR6)

No selected two-wall kernel needs a contraction hypothesis. Use these bounds on the actual recombined signed quantities: for J_cov the bound is R(P_u+P_v), for J_cub it is R times the sum of the MR6 right sides. A zero numerator mark contributes zero directly. Keep BW4 for signs. The inequalities hold before any limits. With positive physical pads, log(||B||/sqrt(N))=o(1/a_lattice) suffices for j=1+o(1); polynomial mark-to-RMS ratios then cost at most a square root logarithm for covariance and a logarithm for cubic response. Neither cap is asserted for arbitrary late witnesses. A zero outer pad for u requires actual derivative control there; v still has the half-cell pads.

## MR4. Remove the entropy cost for a matched mixed test

There is a sharper cancellation for a particular signed combination. Multiply the mixed expansion by A and integrate. Since XYl=Cxy/2, integration by parts gives integral (b A XA + a A YA)=−integral A² Cxy/2. Consequently

    E_pi[m XYm − m² ab] = − integral XA YA / Z.               (MR7)

The signed cubic minus one quarter of the marked endpoint score product costs at most c d² times the actual mark norm squared, with no entropy or pointwise mark cap. In particular |J_cub − J_score/4| <= c R (d_u²+d_v²). This is the derivative Gram of the signed padded transfer itself. The subtracted score product can be large: a deep minimum of a positive density can have positive log curvature and a large neighboring log slope. Dropping it on grounds of semiconvexity reverses the needed inequality.

## MR5. Coupling insertion and the TG116 error

For a smooth endpoint weight T, the exact weighted MR7 reads

    integral T [W²(m XYm − m² ab) + XA YA]
        = (1/2) integral A² [XYT + b XT + a YT].             (MR8)

The bracket on the left is half the sum X(W²m Ym)+Y(W²m Xm). Integrate once, substitute W²m Ym=A YA−b A² and its partner, then integrate the A YA and A XA terms again. The symmetric divergence matters; one orientation alone leaves an antisymmetric current. For the actual coupling tangent take T=dot log W at fixed raw coordinates (hold X,Y frozen at the evaluation coupling). This includes the conditional mean of the complete half-action derivative with negative sign and any normalization constant. Then XT=dot a, YT=dot b and XYT=dot Cxy/2. Thus the residual is exactly half the A² pairing with the derivative of Cxy/2+ab. The score coefficient survives but a variable coupling insertion leaves a genuine contact term. For the ratio itself

    D dot R = 2 E_pi[u dot u − R v dot v + Phi T].

This follows directly by differentiating both squares, with dot Z canceling. MR8 alone does not evaluate Phi T or the moving marks; in particular there is no basis for replacing T by the mixed Ward observable.

In [WT6](YMClayP408WeightedBC5Transport20261214.md), put epsilon_x,epsilon_y equal to the L² norms of the respective discarded delta components. MR5 and the triangle inequality now give

    |W_m − W_m^c| <= 2 sqrt(c) g (epsilon_x+epsilon_y) + 2 epsilon_x epsilon_y.

The actual normalized gradient factor is paid on the stated calendar. No bound on the discarded deltas follows from gradient control alone. Next estimate WT5 on wall subpackets by transporting the signed mark through the two private intervals before squaring. Test the resulting loss against the WT11 commutator on the v-weighted carrier. TG115's slow two-state test still has vanishing ratio with equal positive added pads (both norms acquire the same factor). Thus upper response estimates do not give a positive BC5 margin. B2/L5 remains open, A0.1, A0.2/C1, B1/B3 same-H adapters, G1 and V1/V2 unchanged. Both Clay flags false.

[Checker](../../scripts/check_ym_marked_row_budget.py) tests symbolic derivatives, exact circle Fourier controls and positive-pad slow transfers. These are algebraic controls, not continuous Wilson integration, a kernel replay or independent acceptance.
