# TG186/OS5 — conditional winding innovation Gram

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 at 697cee414acc037fe92a53938f202c874a01a8da.
Reuse TG186 WS1–4 (YMClayP408BareWindingScreen20261214.md) and TG177
OS1–5 (YMClayP408OuterShellResummation20261214.md), BA91–94, TG143,
P.408. Wilson DOI 10.1103/PhysRevD.10.2445. Standard Bayes rule,
conditional Cauchy–Schwarz, tower property and Gibbs differentiation.
Retain TG186's perimeter/convolution attribution and all donor/reviewer/JMD
scopes under Docs/SourceAttributionPolicy.md. New DASHI synthesis:
relative conditional winding Gram on an eligible retained field.

## CW1. Exact relative acquisition

Use TG186's original SU2 law and admitted independent-link inventory H.
Let Q be a fixed sigma field contained in sigma(H), g the raw winding
history, and W a fixed real vector of square-integrable H-measurable marks.
The conditional density p_s(g|H)=1+e satisfies |e|<=d<1 uniformly.
For a scalar linear combination F of W let m=E[F|Q], z=F-m,
P=1+E[e|Q], N=E[z e|Q]. At each g, Bayes gives
u=E[F|Q,g]-m=N/P. No factorization of H is used.
Hence |u|^2 <= (d/(1-d))^2 Var(F|Q). Applying this for every linear
combination and integrating the actual (Q,g) marginal yields

    0 <= Gamma_g = E[u_W u_W^T] <= k^2 Sigma_Q,
    k=d/(1-d), Sigma_Q=E[Cov(W|Q)].

Here inequalities are Loewner order. For fixed symmetric signed filter T,
|Tr(T Gamma_g)| <= Tr(|T| Gamma_g) <= k^2 Tr(|T| Sigma_Q).
For the filtration Q subset Q join g, this is the literal OS5 innovation;
the integrated signed derivative equals its endpoint difference. Both
endpoints must be retained. If subsequent retained coordinates are
revealed, their increments are not bounded by CW1. For a fixed common
inventory the Gram statement holds jointly; otherwise apply only the
individual eligible scalar placements. No common joint law is invented.

## CW2. Matched restoration derivative

At fixed Q,g let h be the centered conditional H score under the original
restoration parameter s (h=E[A|H]-E[A|Q]); assume |h|<=M, |dot e|<=b.
M can be bounded by twice the full bounded score norm at fixed cutoff.
For fixed F, sigma=sqrt(Var(F|Q)), exact differentiation gives

    dot m=E[z h|Q],
    dot N=E[z e h+z dot e|Q]-dot m E[e|Q],
    dot P=E[e h+dot e|Q],
    dot u=(dot N P-N dot P)/P^2.

Thus |dot u|<=K sigma, where
K=(2 M d+b)/(1-d)+d(M d+b)/(1-d)^2.
For a moving input mark add k sqrt(Var(dot F|Q)). The original centered
mean derivative is subtracted, not suppressed. If L is the actual
centered score of the joint (Q,g) marginal and |L|<=J, then for fixed
marks and T the full differentiated signed Gram is
E[L u^T T u + dot u^T T u + u^T T dot u].
Its absolute value is bounded by
||T||op (J k^2+2 k K) Tr(Sigma_Q). Both moving-mark terms are mandatory.
The original full score bounds J by twice its supremum. This is a
matched response of the winding innovation, NOT a bound on all
conditional torque curvatures or the remaining smooth modes.

## CW3. Ordered physical boundary

TG186's d,b are superpolynomial in a at fixed physical period for its
admitted inventory, beta=O(log(1/a)), L~a^-1 and polynomial geometry.
The new estimate is therefore o(D_j) on an ordered slow witness only
when the corresponding mark variance/filter normalization is polynomially
bounded and D_j has a positive inner-limit lower bound (fixed j).
The subsequent j limit is unchanged. It removes an eligible winding
innovation, not the rest of the conditional covariance:
E Cov(W|Q) = E Cov(W|Q,g) + Gamma_g. The latter term is small, not the
former. Smooth averaged coordinates using selected links are not
H-measurable and cannot be inserted under this hypothesis.

For a flat independent g, Gamma_g=0 for any exterior dynamics. In
particular the TG177 positive two-state slow transfer with eigenvalue
1-a^2 and physical cell length 1/a still has E/D->0, even if an
independent Haar g is appended. Screening alone proves no strict
physical margin. Uniform renormalized radial and collective nonconstant
mode control, and B2/L5, remain OPEN. Both Clay flags false.

## CW4. Validation

Exact finite reference checker check_ym_conditional_winding_gram.py
covers likelihood quotient, posterior score derivative, scalar
projections, moving-mark algebra and slow transfer. Local reference run:
6007 exact rational assertions. Finite controls are not continuous
Wilson integration. Lean arithmetic receiver source-written only; no
Lean/Agda kernel available, no CI or independent acceptance. No master
mutation. This is a supplement to TG186 and TG177, not a new TG185
number or a replacement terminal criterion.
