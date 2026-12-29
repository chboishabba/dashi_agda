# TG142 — What the opposite arc sees

14 December 2026 · Johl Brown / DASHI, ChatGPT-assisted. Extends [TG141 OG1–5](YMClayP408OverlapLoopGram20261214.md) at 5a58e8d0, [TG140 OD1–4](YMClayP408OverlapPhysicalDual20261214.md), [TG118 SD1–4](YMClayP408ShortBridgeDual20261214.md) and [TG116 WT7–9](YMClayP408WeightedBC5Transport20261214.md). Retain the original JMD geometry and donor attributions. Wilson, *Confinement of quarks*, [DOI](https://doi.org/10.1103/PhysRevD.10.2445). Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories*, [DOI](https://doi.org/10.1007/BF01614090). The deductions below use ordinary reflection, spectral calculus and the identity theorem for entire functions.

[Interactive walkthrough](YMReflectedResponse.html) · [Renderer](../../scripts/render_ym_cross_transport.py) · [Roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md)

**Result.** Two measurements on the same periodic history can recover the entire midpoint energy. A continuous Wilson slice mark must connect some widely separated transfer energies at each finite cutoff. The amount of signal on those connections can still shrink. The four-dimensional physical lower bound remains open.

## 1. A cost that measures exactly the visible energy

Take TG141's real slice mark, symmetric positive transfer with strictly positive kernel on the admitted endpoint space, even b, L=u+2b+v and Z=Tr K^(2L). Use the original X,Y,D,E and response m. For a short-arc test φ put

    zφ = (K^(L-b) pointwise times φ)/√Z
    Tz = K^(b/2) z K^(b/2)
    Wz = √Z z / K^L                 (pointwise division).

The two ordered pairs are (X_b,X_L) and (X_0,X_{L+b}). Read the second arc backwards. Cut the two gaps at b/2 and L+b/2. Given the cut frames, the two half paths are independent with the same reflected law. The conditional average of either reading is WTzφ. This conditioning differs from fixing TG140's overlap endpoints. In particular, no conditional independence of the two outer pins given the overlap is used.

    B_ij = E[φ_i(X_b,X_L) φ_j(X_0,X_{L+b})]
         = ⟨Tz_i,Tz_j⟩ = ⟨Aφ_i,B_ext φ_j⟩
    C = 4B + N,    N = Gram((A−B_ext)φ_i)
    m_i = −⟨Y,Tz_i⟩.

Here B_ext denotes TG140's right extension. The second equality follows by cutting, the third by moving each half power across the Hilbert–Schmidt pairing. The last line follows from OG1. Thus B is positive semidefinite even for asymmetric tests. Reversing just one pair again would give a negative quadratic form on a nonzero skew test. Constants can be removed since Y is orthogonal to K^L by cyclicity. For every coefficient vector c,

    E − (2 cᵀm − cᵀB c) = ‖Y + Σ c_i Tz_i‖².
    E − mᵀB†m = squared distance from −Y to span{Tz_i}.

A null combination has zero response. With a=mᵀC†m and D>0, Cauchy gives N ≥ mmᵀ/D. Test B on C†m to get

    E ≥ mᵀB†m ≥ 4a/(1−a/D) ≥ 4a.

For a=0 the comparison is immediate. Otherwise a<D by WT7–9. The middle bound includes the previous nonlinear Jensen improvement. In the [rational controls](../../scripts/check_ym_cross_transport.py) the first comparison with Jensen is strict in six of ten three-state fixtures.

### Exact attainment with a short bridge

When u,v≥b/2 choose

    z = −K^(u−b/2) R_b K^(v−b/2) / √Z.

The numerator spans L−b steps. Divide by K^(L−b)/√Z to get the negative conditional average of the three-readout midpoint difference on the short bridge. It is bounded by four times the mark bound. Then Tz=−Y and both response and cost equal E. This uses no inverse transfer and works for unequal pads. Below this pad threshold the projection bound survives. No negative powers are prescribed. Exact recovery alone simply measures E, so using its size as an independent premise would be circular.

[Lean](../../Artifacts/ym-terminal-frontier/P408CrossTransport.lean) gives the finite real square completion, determinant slack, optimizers and scalar growth argument. [Agda](../../DASHI/Physics/YangMills/YMOverlapCrossTransport.agda) gives rational mode algebra and finite sums. Both are source-written, pending kernel checks.

## 2. Continuous Wilson transfer has arbitrarily large visible energy differences

Here the lattice has finitely many links, each valued in a connected compact Lie group. There is no representation truncation. Use [the original magnetic and electric factors](YMClayP408RetainedBridgeAmplification20261210.md) K=M C M on gauge-invariant Haar space. Assume the usual finite positive Wilson couplings, finite-dimensional unitary plaquette representation and injectivity on this space. In particular the fundamental SU(2) electric coefficients are positive by [E1](YMClayTerminalPeriodicThermalMarkWeld20261207.md). Keep the complete spatial multiplier. Normalize ‖K‖=1. Let H multiply by a nonconstant continuous real gauge-invariant function h, scaled to ‖H‖≤1.

**Claim.** From any normalized eigenvector ψ of eigenvalue λ₀>0 and for every R>1, some power Hⁿψ has a nonzero component below λ₀/Rⁿ. Consequently a chain of at most n nonzero matrix entries of H starting at ψ contains a downward step with eigenvalue ratio greater than R.

**Proof.** Suppose all powers stayed above their thresholds. Each lies in a finite spectral subspace by compactness. Write Hⁿψ=K v_n with ‖v_n‖≤Rⁿ/λ₀ by inversion on just that subspace. All such outputs have continuous representatives. Along any one-link curve U→U exp(tX) their values extend to entire functions of complex t. Indeed every Wilson trace and its real conjugate on the real axis continue using the representation and its inverse. Exponentiation, multiplication and integration over the remaining compact real variables preserve holomorphy by local uniform bounds. The same holds for the gauge average. At any fixed complex t the output is bounded by C_t ‖v_n‖ with C_t the L² norm of the continued kernel row. No uniformity in t is required.

Write F_n(t) for these outputs. On a curve with F₀(0)≠0, the identities F_n F₀^(n−1)=F₁^n hold on the real axis for n≥1 by full support and continuity, hence throughout the plane. Wherever F₀≠0,

    |F₁/F₀|ⁿ |F₀| ≤ C_t Rⁿ / λ₀.

Taking roots bounds the quotient by R. Its isolated singularities are removable. Liouville makes it constant. This argument does not assume h analytic. At every real configuration where ψ is nonzero, h is constant locally along each link direction. To see global constancy, start at one such configuration. On each complete one-link line h is constant even at isolated zeros by continuity. After each move, the endpoint can be approximated by nonzero points with the starting value of h. The closure of these points is invariant under every one-link move by continuity of the move. Connectedness gives the whole product, contradicting the choice of h. Finally insert spectral projections between successive H factors. If every reachable step lost at most a factor R, induction would keep all powers above the thresholds. This proves the claim.

For finite pads the weights |X_ik|² are positive on every unequal-eigenvalue edge with H_ik≠0. Thus D>0 and the support of t=((λ_i^b−λ_k^b)/(λ_i^b+λ_k^b))² reaches arbitrarily close to 1. With probability weights |X_ik|²/D and q the mean of t, the exact WT8 remainder is

    E/D − 4q/(1−q) = 4 Eρ[(t−q)²/(1−t)] / (1−q)² > 0.

Strictness follows since t<1 everywhere and cannot be constant. Finite E justifies the integral. This proves strict improvement over even the unrestricted sum estimate after Jensen when the reflected test attains E. It gives no uniform size for the improvement. The claim concerns continuous slice multiplication. A temporally smeared path insertion needs its own argument.

## 3. Quantifying the crossing without counting paths

Let P_j project onto λ≥λ₀/Rʲ. Choose n from the claim and U projecting onto λ≥ε with 0<ε<λ₀/Rⁿ. Define δ=‖(U−P_n)(UHU)ⁿψ‖. It is positive for sufficiently small ε since U tends strongly to identity at fixed n. Compress at every step. D_far denotes D restricted to ordered pairs λ_k>R λ_i.

By splitting the previous state at P_(j−1), contractivity gives δ≤Σ_j ‖(U−P_j)H P_(j−1)‖_HS. Every entry of this block has TG141 unnormalized D weight, excluding |H_ik|², at least

    w_j = ε^(2u+b) (λ₀/R^(j−1))^(2v+3b) (1−R^(−b))².

This follows from λ_i≥ε and λ_i<λ_k/R. Each squared block norm is at most Z D_far/w_j, even when the same entry occurs in many blocks. Consequently

    Z D_far ≥ w_n δ² / (Σ_{k=0}^{n−1} R^(−k(v+3b/2)))²
    E/D ≥ (R^b + R^(−b) − 2) D_far/D.

The denominator stays bounded even for R=exp(η/b) with fixed η>0. The remaining weight can vanish rapidly with padding or small ε. [Exact crossing controls](../../scripts/check_ym_wilson_band.py) include repeated entries, discarded states and unequal pads. Its separate factorial matrices are finite analogues only.

**Backward check.** A slow witness forces D_far/D to vanish at every fixed η. Section 2 rules out zero support at a finite cutoff. It does not rule out loss of normalized weight. A uniform positive share would suffice. This is the point at which the forward argument stops.

## 4. A joint measurement that fixes an actual cancellation

The [two-square Wilson strip](../../scripts/check_ym_joint_wilson.py) has seven links and gauge-invariant signs P,Q. Their product is the enclosing six-edge loop. All 128 temporal sign assignments are included. The electric eigenvalues relative to the vacuum are powers 4,4,6 of tanh β_time. Replacing the shared link by independent copies would change 6 to 8.

Take b=2, fixed equal pads, t=exp(−β_time) and exp(β_space)=1+t/2. Up to a scalar, K=I+tS+t²(F+diagonal)+O(t³), where S counts positive squares and off-diagonal F counts single-edge flips (3,3,1 for P alone, Q alone, both). Suppress the common 1/√Z. Then X/t² tends to 2[H,F] and Y/t³ tends to 4[[H,F],S]. In pair coordinates the latter equals

    2 F(x,y) g_h(x,y),    g_h = −Δ(P+Q) Δh.

Here Δ means the value at y minus that at x. For h=PQ the changes (++ to −+) and (+− to −−) have identical three same-loop products. Yet g_h is −4 and +4. Separate additive tests have diagonal leading columns. After subtracting the constant and dividing by t², same-loop products have independent off-diagonal columns constant on flip classes. The leading PQ response is orthogonal to all six. Independence matters because it excludes hidden gains from diverging coefficients. The mixed test vanishes on the diagonal and after rescaling aligns with the entire leading Y for every h in the three-dimensional centered space. Reverse its sign for positive m.

The generalized eigenvalues of E against D divided by t² tend to 18/5, 26/5 and 4 on P−Q, P+Q and PQ. Even exact recovery leaves a collapsing margin. As a separate finite check at exp(β_time)=10, exp(β_space)=21/20 and pads 1, the lower endpoints of rigorous brackets of width 0.000001 are

| Tests | Minimum reflected estimate / D | Minimum fraction of E recovered |
|---|---:|---:|
| Additive | 0.022286 | 0.292814 |
| Add same-loop products | 0.043571 | 0.360278 |
| Add mixed products | 0.051621 | 1 exactly |

Each minimum ranges over all nonconstant real slice marks and is computed separately. This anisotropic finite group with fixed step count tests the measurement, without providing a four-dimensional physical counterexample.

## 5. A compact simple group where the clock can be solved

On the 1+1 SU(2) Wilson circle of N spatial links the character eigenvalues are λ_j=(I_(j+1)(β)/I_1(β))^N. There is no spatial magnetic term. Set x=Nb/β, q_j=(λ_(j+1)/λ_j)^b and f(q)=(1−q)²/q. By [E1–2](YMClayTerminalPeriodicThermalMarkWeld20261207.md) the adjacent ratios decrease. Every distinct pair therefore has ordered ratio at most q₀. For any finite contrasts with D>0,

    E/D ≥ f(q₀) ≥ (3x/2)².

For the fundamental winding trace, character multiplication couples exactly adjacent sectors. The [sector proof and outward-rounded checker](../../scripts/check_ym_wilson_slow.py) give, uniformly in both pads,

    E/D ≤ f(q₀) + (80/3)x ≤ 4 sinh²(x) + (80/3)x.

In brief, pair numerator sectors 2i and 2i+1 with denominator sector i. For i≥1 each ratio is at most 4x²(2i+3)² q_i^(4i−1) ≤ (40/3)x. Sector 1 costs at most 8x against sector 0. All tails are positive and summable. Thus the winding ratio goes to zero exactly when x does. For fixed N,b,β the lower endpoint f(q₀) is approached at long pads. Keeping N and b proportional to inverse spacing and β proportional to inverse spacing squared retains a positive lower bound. The 4D transfer mixes characters through M, so this ordering argument stops here.

## 6. A donor inference that cannot supply the missing weight

Source inspected directly in the supplied [Faizal and Shabir preprint, arXiv:2606.19362v1](https://arxiv.org/abs/2606.19362v1), *Reflection-Positive Construction of a Four-Dimensional SU(N) Yang-Mills Theory with Mass Gap and Confinement*, printed pp. 52–55. Retain the [existing source scope audit](../../DASHI/Physics/YangMills/BalabanClayMirShabirScopeAuditExact.agda). These findings concern the displayed implications in v1, without extrapolation to other versions or the selected continuum donor.

1. Equation (5.32) drops a positive operator inside a vector norm. This fails without further structure. The [four-state exact example](../../scripts/check_ym_gap_defect.py) has positive stochastic T and T²−D with D positive semidefinite, yet ‖(T²−D)f‖>‖T²f‖. Equation (5.33) is recoverable by taking Rayleigh quotients on the invariant vacuum complement for positive transfers.
2. After (5.36), Δ_k≥0 does not imply Δ_k≤1 and a growing geometric clock does not bound exp(a_{k+1}) uniformly. Take a_k=2^k, T_k=Π+λ_k Q for uniform two-state vacuum Π and Q=I−Π. Square except at k=n! for n≥3, where λ_(k+1)=2^(−k−2), starting at λ₀=1/2. The norm error from squaring is at most 2^(−k−2). At consecutive resets p=(n−1)! and k=n!, the physical loss in units of log 2 is (p+2)/2^(p+1)−(k+2)/2^(k+1) ≥ 2^(−p−1) for n≥4. Its kth root tends to one. No geometric envelope for physical losses follows from those operator bounds alone.
3. Theorem 5.6 (5.43–44) needs strict reserve. With Δ_k=2^(−k), ε_k=2^(−k−1), every step is exact and all gaps are positive, yet the total loss equals Δ₀ and the infimum is zero. The proof mentions the extra condition at the end. [Lean source](../../Artifacts/ym-terminal-frontier/GapBudgetCounterexample.lean) gives the counterexample and repair by finite telescoping.

For positive λ_k=exp(−a_k Δ_k) and blocking factor b, the loss allowed by (5.35) is log(1+‖E_k‖/λ_k^b)/a_(k+1). A sum strictly below Δ₀ gives a uniform reserve. The same two-state model with λ_k=2^(−k−1) has total absolute operator error 1/6 and spends exactly its entire initial physical gap log 2. These examples test the inferences alone. They have no Wilson collar construction.

## 7. Acceptance boundary

TG116, TG118, TG140 and TG141 replayed with 12,504 exact assertions. The five new checkers cover the reflected law, the two-square strip, spectral crossings, 30 infinite-sector enclosures and the donor counterexamples. The mathematical arguments in Sections 2–3 require independent review. Formal sources have no kernel acceptance claim. The [60-row crosswalk](YMClayP408OverlapLoopGram20261214.md) still controls A, C, G and synthesis. Both Clay flags remain false.
