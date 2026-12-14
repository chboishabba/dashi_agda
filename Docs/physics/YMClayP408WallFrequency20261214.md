# TG164 — Relative control of the coupled wall cubic

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Developed from [#1589 at TG162](https://github.com/chboishabba/dashi_agda/commit/98993f275b2074b40054d7b66748afbfc0cb07c8). Preserve concurrent [TG163](YMClayP408ExcursionJumpBudget20261214.md) at 8faefe46e. Continue [TG162 §5](YMClayP408BridgeFilter20261214.md#5-absorb-both-bw3-corrections-by-bracketing-the-marks), [TG115 BW3](YMClayP408BidirectionalSignedCut20261214.md), [TG116 WT1](YMClayP408WeightedBC5Transport20261214.md) and [TG133 CJ1–3](YMClayP408CoherentCutJets20261214.md). [Roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg164--coupled-wall-cubic).

## 1. Result and original normalization

Take the finite nonaliased periodic Wilson law and actual common reflected bridge of TG162. Keep both pads, unequal if required, with room for both bracketing walls. For the real signed mark F=U or V keep all placements inside the walls. Include the actual paths for extended marks, with no dependence on the endpoints being differentiated. Write S=(x,y), k=K^T(x,y)/√Z for the unmarked half of length T, Z=Tr K^(2T), π=k² dx dy with product Haar, m=E[F|S], g=km, N=||g||², M≥||F||₄ under the original double history. Choose the same M>0 for both marks. N is E for U and D for V. The L² estimate below also works on their real linear combinations using their corresponding raw caps.

Use commuting left multiplication flows X,Y on disjoint endpoint slices. Each velocity has total squared Lie norm ≤1. Both may depend measurably on the untouched endpoint links but must be fixed along both flows. Work fibrewise in these links. Define C_F as the full centered cubic of TG162 (4), with endpoint action derivatives in X,Y. Thus C_F=XYm by differentiation of the normalized bridge. For B=1+β, L_N=1+log(M²/N), put

    W(L) = B L + [L/log(2+L/B)]².

For N>0, uniformly in the number of links, the placement and the pads subject to clearance,

    ||C_F||_L²(π) ≤ C √N W(L_N).                                  (1)

At N=0 the smooth endpoint prediction and its derivatives vanish. The constant uses the fixed group, metric, representation and face incidence. This gives the following signed control for 0<R=E/D≤1, D>0,

    ∫ |u C_U − R v C_V| dπ / D
        ≤ C R [W(L_E)+W(L_D)]
        ≤ C' W(L_D) R (1+log(1/R))²,                             (2)

where u,v are the original endpoint predictions. Indeed use Cauchy and L_E=L_D+log(1/R), with log(2+L/B) increasing. This also bounds any multiplier of magnitude ≤1 after contraction. The estimate is for each chosen direction pair, not a bound on the sum over a basis. It controls the cubic separately from the TG115 Ward combination. On a slow sequence the right side divided by W(L_D) vanishes. **The unscaled estimate is not uniform** as mesh, volume or late calendar changes. No exchange of limits or lower bound on D is used.

![Two frequency packets and the small-ratio upper envelope](figures/YMWallFrequency.svg)

## 2. Cancel the normalizer before estimating

Put a=X log k, b=Y log k. Product differentiation gives

    k g XYm = g XYg + ab g² − [X(bg²)+Y(ag²)]/2.
    ∫ m C_F dπ = ∫ [ab g² − (Xg)(Yg)] dx dy.                       (3)

Here Xb=Ya. Both divergence terms integrate to zero by fibrewise Haar invariance. In the signed integral the common potential pairs with g_U²−R g_V², of integral zero, so every constant component cancels. The mixed log Hessian drops out exactly. Equation (1) below also covers bounded tests where integrating the divergence away would be wrong.

For **fixed** raw colour components on distinct slices and a gauge-invariant mark, the unweighted integrated tensor in (3) actually vanishes. Rotate the source vertex of one differentiated link. Its left derivative transforms by Ad while the other endpoint is fixed. Ad averaging projects to the invariant Lie algebra, zero for compact connected simple G. Expand deterministic linear combinations by linearity. This does not apply to the absolute value, to tests carrying the missing colour, or to equivariant directions. For example the anti-Hermitian part of a rooted loop in the faithful unitary representation, orthogonally projected to the Lie algebra and boundedly normalized, supplies an equivariant direction when the loop avoids all differentiated links. Use one such loop at each source. This explains why an unframed signed scalar alone cannot settle BC5.

## 3. Frequency budget without dividing by the bridge

For a unit velocity X let g_t denote g along the flow at complex time it. The endpoint-dependent part of the raw half-density has an entire continuation. Continue each real trace by the half-sum of trace and inverse trace before complex displacement. Along a real flow the second derivative of a face trace is bounded by C times the sum of the squared incident velocities. Along imaginary displacement s its modulus has the additional factor exp(C|s|) by finite-dimensional matrix norms. The linear imaginary term has zero real part. Taylor integration and bounded incidence therefore give

    |g_t| ≤ exp(C B t² exp(C|t|)) k E[|F| | S].

The same bound holds for the opposite shift. Cauchy gives squared Haar norm at most M² exp(C B t² exp(C|t|)) after changing C. Compactness at fixed cutoff justifies continuation under the integral. The bound uses only the unaltered real path law and the spatial half-weights. Neither complexifying the quotient nor a zero-free strip for k is required.

On each untouched fibre expand in matrix coefficients of the active compact product group. The skew generator has eigenvalues iω on these finite blocks. A real shift multiplies each coefficient by exp(iωs), hence an imaginary shift by exp(−ωt) by analytic continuation of the coefficient integrals. Parseval on both shifts gives for the spectral mass ν of g, of total mass N,

    ∫ exp(2t|ω|) dν ≤ 2 M² exp(C B t² exp(Ct)),  t>0.             (4)

For L=L_N≤B take t=c√(L/B). Otherwise take t=c log(2+L/B) with Cc≤1/2. In either case B t² exp(Ct) ≤ C' L since log²(2+r)√(2+r)/r is bounded for r≥1. Consequently ν(|ω|>s)/N ≤ min(1,exp(C''L−2ts)). Splitting the second and fourth tail integrals at C''L/t gives

    ||Xg||² ≤ C N W(L),    ||X²g||² ≤ C N W(L)².

Use the unit directions (X±Y)/2 and commutation to get ||XYg|| ≤ C √N W(L). These are directional estimates on the coherent marked kernel. A termwise estimate of the five placements need not have this N.

## 4. Pay the score products with the same N

Let P,Q be X,Y log derivatives of the raw first-half density, including the magnetic halves. Conditional on S the reversed other half supplies independent identical copies P',Q'. For the complete density w, X log w=P+P' and |X² log w|≤CB. Real translation of all histories preserves product Haar and the endpoint directions are fixed on their fibres. Integrating w after translation gives

    E exp(t(P+P')) ≤ exp(C B t²),     E exp(tP) ≤ exp(C B t²/2).

The second inequality is conditional independence followed by Cauchy. It would be unsafe to infer an individual half-score bound from a small sum without the conditional copy. Apply the same argument to Q. Put H=(E[P⁴+Q⁴|S])^(1/4), z=(E[F²|S])^(1/2). Conditional Jensen gives ||H||_p≤C√(Bp) for p≥4, and ||z||₄≤M.

Since no face meets both endpoints, XY log of the raw density is zero. Thus a,b are conditional score means, XYk/k=E[PQ|S] and

    k C_F = XYg − b Xg − a Yg + (2ab−XYk/k)g.                    (5)

On H≤A√(BL) use |a|,|b|≤H, |XYk/k|≤H² and §3. This part costs at most C_A √N W(L) in Haar L². On the complement the conditional formula directly gives |C_F|≤6zH² by Cauchy, including the XYg/k term. Choose a fixed large A. Markov at p=8L and the moment bound give π(H>A√(BL))≤exp(−8L). Hence

    ∫_bad C_F² dπ ≤ 36 M² ||H||_16^4 π(bad)^(1/4) ≤ C N B².

This proves (1). The calculation never treats l,r as independent given S and includes the additive one-wall contributions of TG162. The unmarked covariance in BW1 still needs both arcs.

## 5. A physical endpoint consequence and its scale

There is also a finite displacement conclusion on the actual normalized V kernel. Average real X translations with any symmetric probability law of second moment τ², calling the resulting Haar contraction P. Section 3 and the fundamental theorem of calculus give

    0 ≤ D−〈g_V,P g_V〉 = ½ E_t ||g_V(· shifted by t)−g_V||²
       ≤ C τ² W(L_D) D.

For the U kernel the same formula costs C τ² W(L_E) E. At τ²=ε/W(L_D) the D loss is O(ε) relatively and the U loss divided by D is O(ε R(1+log(1/R))²). These are tests on the kernel including k. A translated g need not be a physical gauge-invariant mark unless the flow is equivariant. No period or transfer normalization was changed. This small displacement does not buy the original physical-time attenuation. In particular [TG163 EJ4](YMClayP408ExcursionJumpBudget20261214.md) uses a different jump law and two full-arc predictors. This endpoint estimate cannot simply replace its integrated current or potential.

## 6. A signed obstruction to dropping the frequency cost

Use a circle rotor with normalized Haar and positive transfer K(x,y)=exp(cos(x−y)−1). Its Fourier eigenvalues λ_j=exp(−1) I_|j|(1) are positive. Use width-one symmetric insertion kernels

    H_j(x,y)=cos(nx+s_j(n+j)y)+cos((n+j)x+s_j n y),   j=1,2,
    s_1=1, s_2=−1.

Each raw insertion is H_j/K, uniformly bounded. Use u=v=b=2, hence T=7. In the marked kernel the BC5 second stencil multiplies each packet by

    A_j=λ_n² λ_(n+j)² (λ_n²−λ_(n+j)²)².

The first stencil has opposite signs on the two exchanged modes and magnitude A_j/√r_j with r_j=(λ_n²−λ_(n+j)²)²/(λ_n² λ_(n+j)²). This follows by multiplying the five powers on the two sides of H_j. The factor 1/√Z is common. Take H=(A₂/A₁)H₁+H₂ for large n. Orthogonality makes the two E contributions equal, with D contributions proportional to 1/r_j. On either stencil the derivative pairing ∫(Xg)(Yg) divided by its squared norm on packet j is h_j=s_j n(n+j). Thus the U and V derivative pairings per unit mass are

    (h₁+h₂)/2,      (h₁ r₂+h₂ r₁)/(r₁+r₂).

By the positive Bessel series λ_n=exp(−1) 2^(−n)/n! (1+O(1/n)). Hence r₂/r₁ grows as order n², A₂/A₁ tends to zero and the two displayed quantities differ by order n². The ab contribution in (3) is bounded independently of n because the unmarked period is fixed. Consequently the signed integrated cubic divided by D has magnitude of order R n². For a fixed uniform cap both L_E,L_D have order n log n. This realizes the large-L cost W up to constants for the general kernel estimate and signed difference. The example has **large** R and varying marks. It gives no obstruction to better estimates on a calibrated slow family, nor is U(1) compact simple.

## 7. Remove the raw cap from the derivative pairing on any energy band

Now require the X velocity to depend only on untouched links of x, and similarly for Y at y. Restrict to the physical transfer subspace and let T₀ be one step divided by its Perron eigenvalue, extended by zero off the gauge-invariant subspace. This is the raw gauge-integrated kernel scaled by the same number. It is pointwise positive with operator norm one. Write H₀=−log T₀ on positive modes, so the dimensionless energy is a_mesh times physical energy. No change is made to the normalized marked kernel.

Let P_s denote the absolute X-frequency projection above s. Apply §3 to T₀ acting on any vector. At imaginary displacement t the pointwise domination by exp(C B t² exp(Ct)) T₀ applied to the absolute input bounds the shifted operator norm by that factor. This uses positivity on raw coordinates, not entrywise absolute values in the energy basis. Optimizing the tail of (4) gives

    ||P_s T₀|| ≤ C exp(−c ψ(s)),    ψ(s)=s log(1+s/B).

Indeed take t=δ log(1+s/B). The ratio of C B t² exp(Ct) to st is bounded by Cδ log(1+r)(1+r)^(Cδ)/r for r=s/B, uniformly small for sufficiently small δ. For any physical vector v split at H₀=c ψ(s)/2. The lower part factors through T₀ with inverse cost at most exp(c ψ(s)/2), the upper part costs its actual norm. Therefore

    ||P_s v||² ≤ C exp(−c ψ(s)) ||v||² + 2 ||1_{H₀>c ψ(s)/2} v||².

Integrate against 2s ds. The first integral costs O(B), using ψ(s)≥s²/(2B) below B and ψ(s)≥s log 2 above. The second costs the spectral average of C W(1+H₀), since ψ⁻¹(r)² ≤ C W(1+r). For s≥B use log(2+ψ(s)/B)≤C log(1+s/B); below B use the quadratic bound. This proves a quadratic form inequality without an exponential moment or a dimension factor.

In particular for **any** subset J of joint energy pairs let G be g with just those entries retained in the physical eigenbasis. Sum the vector bound by columns and rows. With h_i=−log λ_i for Perron-normalized eigenvalues,

    |∫ (XG)(YG)| ≤ ½(||XG||²+||YG||²)
        ≤ C Σ_(i,j in J) |g_ij|² [W(1+h_i)+W(1+h_j)].           (6)

Use conjugation for a complex pairing. For disjoint bands, bound each crossed derivative by the geometric mean of the two budgets, not by assuming derivative orthogonality. For U,V the entry weights obey |g_U,ij|²=4 sinh²(b(h_i−h_j)/2)|g_V,ij|² from the same five placements. Thus on any common low-absolute band h_i,h_j≤1 the two diagonal derivative pairings in (3), combined with coefficients 1 and −R and divided by D, cost at most C B R, even for tiny D. All remaining derivative terms cost at most

    C R [T_U + T_V + √(B T_U) + √(B T_V)],

where T_F is the sum on the right of (6) over max(h_i,h_j)>1 divided by the corresponding full N, for E,D positive. These are explicit weighted **absolute** tails on the original witnesses. Small difference alone does not bound them. For a bounded number of active links the common ab potential in (3) costs at most C β² R after division by D, by the raw derivative supremum. That estimate does not improve (1) in every regime. The spectral projection calculation only estimates derivative pairings, never substitutes a projected mark into the original wall law.

## 8. Disposition and verification

The next unresolved calculation is to estimate the two weighted absolute tails in (6) on the actual low-difference band of [TG143 TB2](YMClayP408TerminalBandCut20261214.md), including high absolute energies. A small ratio alone does not make the raw cap comparable to D. The finite displacement result cannot be iterated without paying for growing support or derivatives. B2/L5 is open.

[Checker and plot](../../scripts/check_ym_wall_frequency.py) verifies the flux symbolically, tests 18 actual rotor bridge stencils by 64-node quadrature including unequal pads, and checks 119 signed packet examples in log arithmetic, 605 scalar tail scales and 135 noncommuting spectral splits. These are controls, not continuum Wilson integration. [Lean](../../Artifacts/ym-terminal-frontier/YMCollectiveColumnWeld.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) contain scalar identities only, kernel unchecked. No independent acceptance.

Attribution follows the [source policy](../SourceAttributionPolicy.md). Original action [Wilson](https://doi.org/10.1103/PhysRevD.10.2445), transfer [Lüscher](https://doi.org/10.1007/BF01614090), compact-group harmonic analysis [Peter and Weyl](https://doi.org/10.1007/BF01475409), rotor expansion [NIST DLMF §10.35](https://dlmf.nist.gov/10.35) and [series §10.25](https://dlmf.nist.gov/10.25). The directional continuation, conditional-copy estimate, BC5 application and packet control are DASHI deductions.
