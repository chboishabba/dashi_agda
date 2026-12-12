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


## 4 December — actual original joint heat-Gram continuum identification on a Leray subsequence

This is a classical mathematical source proof on the SAME periodic Galerkin family of the preceding sections, not a new continuation criterion. Standard Leray/Galerkin compactness, Arzela–Ascoli, Parseval, Sobolev and weak lower semicontinuity retain their attribution. Reuse Lean #123 original one-flow finite energy, dissipation, R^-2 shell and finite test pairing owners; native kernel acceptance not inferred. The older NSGalerkinCompactnessLimit and NSConcreteAubinLionsNonlinearLimitWitnesses are consumers of the actual convergence, not additional independent analytic hypotheses for the weak solution below.

Let the Fourier cutoffs N increase without bound, with initial states the projections of the same divergence-free mean-zero u0 in L² on the normalized torus. For each finite time T the energy identity gives sup_t ||u_N||²<=E0 and integral D_N<=E0/(2nu). For each fixed retained k, the Leray-projected divergence form gives |d/dt uhat_N(k)| <= nu |k|² sqrt(E0)+|k| E0 (Euclidean vector norm and Fourier normalization), since the Fourier coefficient of u_N tensor u_N has norm <=||u_N||². For unretained modes take zero. Hence each mode is uniformly bounded and equi-Lipschitz; diagonal Arzela–Ascoli over countable modes and integer T gives one subsequence with uniform convergence of every fixed Fourier coefficient on compact time intervals. Reality, transversality and initial coefficients pass. Fatou on finite modal sums defines u(t) with ||u(t)||²<=E0 for every t and weak continuity by finite-test approximation. The already owned uniform integrated tail bound integral sum_{|k|>R}|uhat_N|²<=E0/(2nu R²) also passes to u by Fatou. Combining finite-mode uniform convergence and the two tail bounds gives strong convergence u_N->u in L²([0,T]×T³). Weak L²_t H¹ convergence follows by boundedness and identification of distributional gradient; the same argument at almost every starting time using a further subsequence of strong L²_x convergence gives Leray energy inequality, including the initial time. Standard weak formulation follows by strong L¹ convergence u_N tensor u_N -> u tensor u (Cauchy–Schwarz), convergence of projected smooth tests, and weak gradient convergence. For the canonical zero-mean pressure, Fourier multiplier k_i k_j/|k|² with the usual minus sign on the tensor coefficients is bounded modewise and its transpose maps smooth test functions to smooth functions; thus actual pressure converges in distributions by the same L¹ tensor limit. No H¹ pointwise bound, uniqueness, smoothness or arbitrary-data critical continuation follows.

**New same-source Gram convergence.** Let H_s=exp(nu s Delta) and B(a,b)(s)=H_s a × H_s b for mean-zero vector fields. The preceding heat/Sobolev proof, before helicity summation, gives
    ||B(a,b)||²_{L²(ds dx)} <= K/(2nu) min(X_a E_b, X_b E_a)
with E_a=||a||², X_a=|| |grad|^(1/2)a||². The helicity projections are bounded orthogonal Fourier multipliers and preserve all these norms. Write e_N=u_N-u. We have E_e<=4E0, integral E_e->0, hence integral E_e²->0. Also X_{u_N} and X_u bounded in L²_t because X²<=ED. Expand the difference of the actual two heat-helicity products:
    B(u_N+,u_N-)-B(u+,u-)
      = B(e_N+,u_N-)+B(u+,e_N-).
Using the min bound with the energy of each error and X of the other factor, the squared L²(dt ds dx) norm is at most
    K/nu * integral E_e (X_{u_N}+X_u) dt -> 0
by Cauchy–Schwarz. This is a direct original source convergence theorem, stronger than merely weak compactness of the scalar Gram. The original nonzero output cube projectors P_C(N) converge strongly to the projection onto all nonzero modes on L²(dt ds dx); their norms are <=1, so P_C(N)B_N -> P_nonzero B strongly. Consequently
    Q_N(t)=16||P_C(N) B_N(t)||²_{L²(ds dx)}
       -> Q(t)=16||P_nonzero B(t)||²_{L²(ds dx)}
strongly in L¹_t by difference of squared norms and the L² convergence. The previous uniform L²_t bound passes to Q by Fatou (subsequence a.e.); interpolation gives strong L^p_t convergence for every 1<=p<2 and weak L²_t convergence along this subsequence. This identifies the actual joint Gram and its physical time distributional derivative. The weighted Gram Q_w also converges strongly in L¹ since |grad|^-1/2 P_nonzero is bounded on the normalized torus.

For each FIXED nonzero k, S_N,k=4 Fourier_k(u_N+×u_N-) converges strongly in L²_t: pointwise difference norm <=4 sqrt(E0)(||e_N+||+||e_N-||), using the Fourier L¹ coefficient bound. Q_N,k converges L¹ as above, so the original finite signed identity identifies F_k=(Q'_k+|S_k|²)/2 in distributions for every fixed output. For unweighted full sum, Q'_N converges but the positive |S_N|² integral need not be bounded. The existing distributional lower estimate passes as a liminf on each nonnegative compactly supported time test; do not claim existence of a finite distributional limit for the full unweighted F_N without uniform positive-term control. Weighted H^-1/2 output is bounded in L²_t and distributionally identified, but weak convergence alone does not pay equality of squared norms; retain lower semicontinuity and possible defect. The actual intermediate integral XD or independent continuation, strong nonlinear critical control and compact-Gamma tangent/denominator transport remain. This proves classical weak continuum and original heat-Gram identification only; not Clay regularity or native acceptance. No execution, CI or novelty claim.


## 4 December — original weighted output: strong subcritical limit and critical defect isolation

Reuse the preceding SAME Leray subsequence, actual S_N=4 P_C(N)(u_N+ × u_N-) and its identified S=4 P_nonzero(u+ × u-). Let δ_N=integral_0^T ||u_N-u||² dt ->0. For every fixed nonzero output in the common retained cube, the preceding coefficient bound gives integral |S_N,k-S_k|² <=32 E0 δ_N. The critical estimate is integral sum |k|^-1 |S_N,k|² <=K E0²/nu, and the limit has the same upper bound by Fatou. For any epsilon>0 and integer R>=1 whose low cube is retained, separate modes by sup norm |k|_infty<=R. There are 24j²+2 integer modes with |k|_infty=j, and |k|>=j, so sum_{0<|k|_infty<=R}|k|^(-1-2epsilon)<=13 R(R+1). On the exterior |k|^-2epsilon<=R^-2epsilon. Hence
    integral || |grad|^(-1/2-epsilon) (S_N-S)||² dt
    <=416 E0 R(R+1) δ_N + (4K E0²/nu) R^(-2epsilon).
First fix R, let N->infty, then let R->infty. This proves actual strong L²_t H^(-1/2-epsilon) convergence, not just individual Fourier modes. R may also grow slowly with N for a quantitative finite-cut estimate. The bound is valid for the original projected output, not an unprojected replacement.

At the exact critical weight, dual Sobolev and the same cross-product difference yield
    || |grad|^-1/2 P_C(N) (4u_N+×u_N- -4u+×u-)||₂
    <=4 C3 C6 ||e_N||₂ (||grad u_N||₂+||grad u||₂).
The first factor converges strongly in every finite L^r_t by δ_N->0 and uniform energy; the second bounded in L²_t. Thus critical weighted output converges strongly in L^p_t for each 1<=p<2, with the output truncation tail of the fixed S tending to zero by dominated convergence. This still need not give strong L²_t at the critical weight.

For each epsilon>0 define Q_epsilon=sum |k|^(-1-2epsilon) Q_k; the preceding original heat-product convergence yields Q_epsilon,N->Q_epsilon strongly in L¹_t because the Fourier weight is a bounded multiplier on nonzero modes. Strong subcritical L² output gives its squared norm convergence in L¹_t, so the full weighted signed original forcing sum converges in distributions to
    F_epsilon=(partial_t Q_epsilon+|| |grad|^(-1/2-epsilon) S||²)/2.
At epsilon=0, the nonnegative critical squared output densities are uniformly L¹ and admit weak-* subsequential finite measures on [0,T]; weak lower semicontinuity with every nonnegative continuous test gives limiting measure >= || |grad|^-1/2 S||² dt. Write difference as nonnegative defect measure μ. The original critical signed forcing converges on compactly supported time tests along that subsequence to (partial_t Q_w+|| |grad|^-1/2 S||² dt+μ)/2. This isolates exactly the remaining critical weighted norm defect; uniform integrability of critical output squares would eliminate μ by the strong L^p (p<2) convergence and Vitali. No such integrability or unweighted XD estimate is proved. No native kernel, CI, or new numerical flow; standard Sobolev, Fourier counting and weak compactness prior mathematics.
