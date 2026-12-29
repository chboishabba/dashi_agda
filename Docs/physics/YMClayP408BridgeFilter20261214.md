# TG162 — Exact interior lifts of the two signed bridge means

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/commit/e489b4a7c7ae3f1ea2076fed56bdd9e7369e753e). Continue [TG161 OS1–5](YMClayP408OriginalColumnSweep20261214.md) and [TG68, common full bridge](YMClayP408RetainedBridgeAmplification20261210.md#one-common-full-bridge-including-both-outer-pads). [Roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg162--exact-interior-lifts).

**Result.** On the original periodic Wilson history, the entire two-by-two signed endpoint Gram has representatives with total single-link conditional variance at most 324/(2m+1)² times the original raw second moment, for every linear combination. A collar of 19(2m+1) lattice layers suffices. The endpoint identity is exact at finite mesh. No switch moments, polynomial mark caps or approximation relative to a small denominator are required. The single-link and all-time column forms differ. This does not strengthen OS4 for whole columns.

![Loss envelope and failure of uniform cost comparison](figures/YMBridgeFilter.svg)

## 1. Keep the actual bridge

Use the nonaliased four-dimensional Wilson calendar, gauge-integrated endpoints and both complete pads of TG68. On the original double history with half length L=u+2b+v (add the literal mark width where required), let B denote conditional expectation given both slice endpoints, with law K^L(x,y)^2 dm(x)dm(y)/Tr K^(2L) in the real symmetric convention. Take F=αU+γV, U=h₀−2h₂+h₄, V=h₁−h₃ at the original half-step spacing. Keep actual reflected marks and adjoints in the second half. The diagonal entries of the Gram of BU,BV are E,D. Work in history L² throughout. Full dependencies include paths and frames.

For each interior link i of the first half let P_i integrate that one link given every other raw link. Leave endpoint spatial links and the other half alone. Thus BP_i=B by the tower law. Conditional integration preserves gauge invariance by equivariance of the original law. Nonincident P_i commute because the two conditional densities factor given the rest. A link meets six plaquettes and has at most g=18 distinct neighbours sharing one. Greedy colour with at most 19 colours. Let R apply each P_i once in colour order, A=R*R. A is a positive contraction. Each colour grows the support by at most one time layer because its links are mutually nonincident. We count endpoint times of temporal links in the support.

Write H(f)=Σ_i ||(I−P_i)f||² over interior links. For any f,

    H(Rf) ≤ g² (||f||²−||Rf||²).                                  (1)

Indeed let δ_j be the norm lost in the sense ||f_before−f_after|| at step j. After i its residual is zero. Later commuting steps contract this residual and each later neighbour can increase it by at most δ_j. Square the sum over at most g neighbours and count each j at most g times. Orthogonality gives Σ δ_j²=||f||²−||Rf||². This is the detectability lemma argument of [Anshu, Arad and Vidick](https://arxiv.org/abs/1602.01210) applied directly to the interacting L² projections.

## 2. A sharp polynomial with unit endpoint

For x=cos²θ in [0,1], n=2m+1, set q_m(x)=sin(nθ)/(n sin θ), continuously at zero angle. This is a polynomial of degree m by the odd multiple-angle formula. Its absolute value is at most one by summing n unit phases, q_m(1)=1, and

    (1−x) q_m(x)² ≤ 1/n².                                        (2)

This envelope is optimal for degree ≤m and value one at 1. For any strictly better real p, the odd polynomial t[p(1−t²)−q_m(1−t²)] of degree ≤n changes sign between the n+1 successive extrema of sin(n arcsin t) on [−1,1]. Its central zero has multiplicity at least three since both values at 1 agree. This requires at least n+2 roots counting multiplicity. Real parts suffice for complex competitors. The extremality concerns (2) alone.

Set T=R q_m(A). Every monomial preserves the conditional mean, so BT=B. By (1), spectral calculus and (2),

    ||TF|| ≤ ||F||,     H(TF) ≤ 324 ||F||²/n².                     (3)

If the full raw support is more than 19n layers from both ends, TF is still strictly interior. All other link residuals then vanish, so (3) bounds the sum over the whole periodic history. With smaller pads the interior version still holds, even when the output touches the endpoints. Conditional means remain exact. One can also use the same colouring on all links when the collar fits. Reflect the whole operation for the opposite half. No symmetry of an arbitrary colour order is required. Averaging conjugates under spatial symmetries preserves the bounds by convexity and the tower law, so a spatial C3 charge can be retained.

Applying (3) simultaneously to every α,γ gives a matrix inequality against the original raw Gram. The endpoint Gram itself is unchanged, including the signed mixed entry, before any limit. At fixed positive physical pads choose n of order 1/a inside the collar. This buys a² in the **raw** norm. Raw norm growth, degeneration relative to D, and subsequent late limits are not controlled. No L∞ contraction of the polynomial is used. The exact mark is still h in the original physical pairing. TF is an interior representative only.

## 3. Solve the nonlinear minimization in a control

How informative is the least possible cost, even if one improves on (3)? Use periodic spins ±1 with K(s,t)=(1+ρst)/2, ρ=exp(−aμ), μ>0, period 2L. For this calculation take L=6k, u=v=k, b=2k, ak=1. Index first-half interior sites by −3k<i<3k. Minimize the full single-site H over functions of these interior spins alone with the prescribed bridge mean. This restriction matters since endpoint functions alone have zero interior cost.

The orthogonal projection onto the span of all individual spins commutes with each P_i. Indeed the conditional spin mean is ρ(σ_left+σ_right)/(1+ρ²), and each P_i is self-adjoint. Projection of an interior function remains interior. To see this, project first onto the interior spin span. The residual is orthogonal also to every exterior spin because conditional expectation of that spin given the interior is linear in the two extreme interior spins, by the Markov property and global sign symmetry. The projected bridge mean is unchanged for our targets since an odd endpoint function is linear in the two endpoints, and both endpoint inner products are preserved. Thus nonlinear competitors cannot improve the linear minimum.

For Σ w_i σ_i, the cost is c Σ w_i², where

    c = (1−ρ²)/(1+ρ²) · (1−ρ^(2L))/(1+ρ^(2L)) = tanh(aμ) tanh(6μ).

This follows by subtracting the conditional prediction in the spin covariance (ρ^d+ρ^(2L−d))/(1+ρ^(2L)). Matching the two endpoint inner products is exactly matching the two moments against C_i=cosh(aμi), S_i=sinh(aμi), by that same covariance. These vectors are orthogonal. The target moments for U and V are respectively (4 sinh² μ,0) and (0,−2 sinh μ). Hence the minimizing weights are the corresponding multiples of C/||C||² and S/||S||². Denoting minima by J,

    J(V) = 4 c sinh² μ / ||S||²,
    J(U)/J(V) = 4 sinh² μ · ||S||²/||C||²,     E/D = 4 sinh² μ.

The last equality follows directly from K^r(s,t)=(1+ρ^r st)/2 in each marked bridge numerator. At fixed μ, J(V)/a² tends to 4μ tanh(6μ) sinh² μ / [sinh(6μ)/(2μ)−3], finite and strictly positive. Thus even nonlinear lifts cannot improve the power a² uniformly in this class. Taking the mesh limit first, the ratio of costs divided by E/D tends to

    [sinh(6μ)/(2μ)−3] / [sinh(6μ)/(2μ)+3] ∼ 3μ² as μ ↓ 0.

In particular a uniform lower comparison J(U)/J(V) ≥ c₀ E/D fails in this family. The reverse inequality holds here. This is a varying-mass control, not a Wilson counterexample or a late sequence in one fixed theory. At μ=0 the odd moment constraint degenerates and division is invalid.

## 4. What survives on Wilson histories

There is a stronger exact conclusion for the [TG115 BW1–3](YMClayP408BidirectionalSignedCut20261214.md) score tests. Freeze an exterior field Q containing both endpoint stencils A,B' (raw action derivatives), both endpoint slices S and the opposite arc. Delete from R all links in Q. The proof of (1) is unchanged. If the support collar also avoids Q, (3) still bounds the complete sum. For every bounded Q-measurable Z,

    E[(TF−F)Z | S] = 0.

Indeed the tower argument now holds given Q. Taking Z=1,A,B',AB' at fixed cutoff preserves both first conditional covariances and the mixed conditional cumulant exactly, including normalization subtractions. Thus for marks with blank collars the TG115 signed mixed derivative is carried by the same small-innovation representative. It is unnecessary to differentiate the polynomial or move an absolute bound through the coherent sum. Reflection exchanges the two endpoint responses for U and negates the exchanged response for V at equal pads and symmetric real insertions; at unequal pads it also swaps u,v. This conclusion concerns linear mark insertions. Replacing a raw square by the square of a lift is unjustified.

One further refinement retains TG115's two walls in Q. Choose them away from every mark with the same collar clearance. Each individual mark then stays on its original side. Conditioning first on Q and then on W=(S,walls) gives the same identities given W, so even the two conditional covariance corrections in BW3 survive separately. If a wall coincides with a mark this complete small-innovation conclusion need not hold. No lower estimate on the actual Wilson ratio, common κ_G or B2/L5 closure follows.

## 5. Absorb both BW3 corrections by bracketing the marks

For this mixed cumulant only, one can do better than freezing the old walls. Given S, decompose each endpoint action score as a sum of the endpoint-only term, the marked-arc temporal contribution and the return-arc temporal contribution. Write A₊,B₊ for the marked-arc parts. Conditional independence of the two arcs kills every mixed cumulant containing a return score, even when both scores are on the return arc, since F is on the marked arc. This argument does **not** discard the return-arc contribution to BW1's unmarked covariance or to the endpoint law.

Place two complete spatial walls l,r in the marked arc alone, one strictly between A₊ and all placements and the other strictly between all placements and B₊. Require stencil clearance and keep the original common S. Given S,l,r, the three open pieces are independent by the raw Wilson factorization. Write a(l)=E[A₊|S,l], b(r)=E[B₊|S,r], f(l,r)=E[F|l,r] on the middle bridge. For Y in this paragraph put Y°=Y−E[Y|S]. Direct conditional multiplication gives

    cum(F,A,B'|S) = E[f°(l,r) a°(l) b°(r) | S].                   (4)

Indeed the product of the three centered variables factors given the walls. All three means still use the original conditional law. The wall density given endpoints x,y is proportional to K^p(x,l) K^q(l,r) K^s(r,y) with p,q,s the actual three lengths and normalization K^(p+q+s)(x,y). No independent-wall approximation is made. With the clearance of §4, f is unchanged by the lift restricted to the middle segment. In contrast, cutting the marked arc only at l leaves the exact correction Cov(a(l),Cov(F,B₊|S,l)|S) beyond the cubic in the three one-wall predictions. This is the difference between (4) and that cubic, not a small remainder. The mechanism is specific to marks that fit between the two walls. At zero pads or for crossing insertions keep BW3 and its contact guards.

The next calculation is the signed interaction of f° with the product of the two centered single-wall scores under this coupled wall density, for the even and odd contrasts together. In particular the conditional mean of b° given l generally survives, so subtracting additive one-wall components of f without payment is invalid. Neither (3) nor (4) controls that contribution relative to D.

**Sources and checks.** Wilson [original action](https://doi.org/10.1103/PhysRevD.10.2445), Lüscher [transfer](https://doi.org/10.1007/BF01614090), [Gosset and Huang](https://arxiv.org/abs/1509.06360) for polynomial filtering and correlation length, and the detectability argument cited above. The constrained bridge application and control calculation are DASHI extensions. [Python](../../scripts/check_ym_bridge_filter.py) checks the polynomial, inhomogeneous finite conditional laws, bridge enumeration, spin covariance, mesh scaling and the nonzero one-cut correction versus (4) (577 checks including 16 floating controls). [Lean](../../Artifacts/ym-terminal-frontier/YMCollectiveColumnWeld.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) address scalar polynomial algebra only, kernel unchecked. No continuous Wilson quadrature or independent acceptance.
