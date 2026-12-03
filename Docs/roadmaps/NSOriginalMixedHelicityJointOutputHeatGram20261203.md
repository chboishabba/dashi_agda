# Original mixed-helicity joint-output heat-Gram estimates — 3 December 2026

Source: master 57e509d29202b85cbea10964911bd100fa818d81, NSTriadKNMixedHelicityFixedOutputCollapseRound225Exact.agda and original physical rate/Gram source in Docs/roadmaps/NSR568EnergyControlledOriginalFlowEnvelope20261129.md (dbad91b8). Iteration labels are provenance. This is a classical analytic estimate on the actual source, not an Agda kernel claim. Standard Sobolev, Hölder, Parseval, heat and energy estimates retain attribution. Targeted review of existing weighted output route, not a claim of novelty or replacement of that route.

## Original source identity (same nonzero cutoff outputs)
Use normalized 2pi periodic torus, unforced mean-zero physical Galerkin flow, ν>0. Let u± be physical orthogonal helicity projections. Write E±=||u±||₂², X±=|| |∇|^(1/2)u±||₂², D±=||∇u±||₂²; E,X,D are their respective sums. The exact fixed-output collapse is S_k=sum_a M_a=4 Fourier_k(u+ × u−). With P_C selecting the original nonzero output cube and v±(s)=exp(νsΔ)u± at fixed physical time t, the complete original Q_k=Σ_ab Re<M_a,M_b>/(ν(r_a+r_b)), r_a=|p|²+|q|², gives

    Q=Σ_k Q_k=16 ∫_0^∞ ||P_C(v+(s)×v−(s))||₂² ds.

This is literal Laplace representation of the original resolvent and the same signed fibre collapse after heat damping. No arbitrary new norm or replacement dynamics. Each Q_k≥0. The physical time derivative remains Q_k'=2F_k−|S_k|²; no auxiliary heat derivative substituted for physical time.

## Quantitative unweighted estimate
Let C3,C6 be the homogeneous mean-zero torus Sobolev constants H^(1/2)→L³ and H¹→L⁶ for vector fields, K=C3² C6² (finite, independent of cutoff). Cross-product inequality and Hölder imply ||v+×v−||₂²≤K min(X+(s)D−(s), X−(s)D+(s)). Heat contracts X and ∫_0∞D±(s)ds=E±/(2ν). Therefore

    Q(t) ≤ (8K/ν) min(X+ E−, X− E+) ≤ (2K/ν) X(t) E(t).
    Σ_k |S_k|² ≤ 16K min(X+ D−, X− D+) ≤ 4K X(t)D(t).

For nonnegative x±,y±, min(x+ y−,x− y+)≤(x++x−)(y++y−)/4: if a=x+/(x++x−)≤b=y+/(y++y−), then a(1−b)≤a(1−a)≤1/4; swap otherwise; zero sums trivial.

Spectral Cauchy gives X²≤ED. The actual energy identity E'=-2νD now yields a cutoff/horizon-independent **unweighted joint Gram L²-time estimate**:

    ∫_0^T Q² dt ≤ (4K²/ν²) ∫ E³D dt
                 = (K²/(2ν³))(E(0)^4−E(T)^4).

For nonnegative χ∈C_c^1(0,T), integrating the signed identity gives
    ∫ χ Σ F_k = -1/2∫χ' Q +1/2∫χ Σ|S_k|²
                ≥ -||χ'||₂ K E(0)²/(2 sqrt(2) ν^(3/2)).
Thus an actual cutoff-uniform distributional **lower** bound for the unweighted signed joint forcing follows; not a pointwise lower or upper bound. It also provides weak compactness of Q in L² on any finite time interval (no identification of the nonlinear limit follows). This is stronger than summing per-mode fixed-output constants. To get an unweighted signed upper, one still needs actual uniform integral XD, cancellation of Σ|S_k|² via an independent estimate, or another continuation route.

## Weighted joint estimate on the original carrier
Use the specific weight |k|^-1 on nonzero retained modes. By dual Sobolev, || |∇|^-1/2 P_C f||₂≤C3||f||_(3/2); Hölder L²×L⁶ bounds the product. It follows that
    Σ |k|^-1 |S_k|² ≤4K E D.
The corresponding weighted Gram Q_w=Σ |k|^-1 Q_k, via the identical heat integral, is ≤(2K/ν) E². In particular
    ∫_0^T Σ |k|^-1 |S_k|² ≤ (K/ν)(E(0)²−E(T)²).
    -Q_w(0)/2 ≤ ∫_0^T Σ |k|^-1 F_k
      ≤ K(E(0)²+E(T)²)/(2ν)−Q_w(0)/2
      ≤ K E(0)²/ν.
This actual weight is H^-1/2 of the original coherent cross product, not a freely chosen summable weight. It does not dominate the unweighted norm or supply arbitrary-data critical continuation. The earlier N2c weighted source remains independent; no claim that this exact formulation is historically new.

## Direct late/conditional upper attachment
For a physical interval [s,T] on which X≤X*, already the known small-critical and eventual-entry results supply this on the late interval. Then
    ∫_s^T Σ |S_k|² ≤ (2K/ν) X*(E(s)−E(T)),
    ∫_s^T Σ F_k ≤ (K/ν) X* E(s)−Q(s)/2,
using Q(T)≤(2K/ν)X* E(T). Hence the exact original unweighted signed integrated upper holds on the existing controlled late-time interval, and on any independently controlled local interval. The remaining gap is arbitrary-large-data intermediate X or integral XD/cancellation and continuum identification, not an all-time late estimate.

No fresh native kernel or full numerical flow run. Constants derived symbolically from the original source; no new global NS regularity or Clay claim. Source-level mathematical work committed directly to existing NS branch. Next: identify actual initial/intermediate critical cancellation on this same S, or use an independent continuation owner; do not promote weighted negative norm to unweighted.
