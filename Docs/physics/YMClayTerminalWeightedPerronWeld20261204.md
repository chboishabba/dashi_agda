# Terminal P0 — reuse the existing Perron and ground-state geometry

4 December 2026. Starting #1557 289c9242. Targeted master search and source-body inspection at that head. Continuation of YMClayTerminalSlabSameHCurvature20261204 and YMClayTerminalMetricSourceHalfCylinder20261204. Both Clay flags false.

## 1. Recovered owners

- BalabanClayUniformPerronContractionExact: finite cone diameter is not a volume-uniform diameter; actual uniform cone certificate remains conditional.
- BalabanFiniteInfluenceRowMassPowerExact and BalabanFiniteInfluenceNonnegativePowersExact: exact all-positive-power row bounds and positivity.
- BalabanFiniteWeightedInfluencePowerExact and BalabanWeightedInfluenceEntryQuasiLocalExact: submultiplicative spatial weights and all weighted matrix powers. These distance weights are not identical to positive Perron vector weights.
- BalabanP33FiniteWeightedRowSumContractionExact: actual vector-weighted absolute Schur row contraction, directly the algebra needed for Mw<=qw.
- BalabanSharedMarkedHessianToWeightedInfluenceExact and R271: existing physical source-row receiver; the latter concerns the optional auxiliary stochastic dynamics, not physical time transfer by definition.
- GielisSIPerronOwnerWeldExact reuses the YM row-mass theorem, explicitly does not establish Collatz-Wielandt; GielisFiniteGroundStateEdgeExact proves the finite rational edge ground-state identity and nonnegative correction. FiniteBranchingCriticalityExact explicitly disclaims the multitype PF theorem.
- scripts/check_ym_physical_cube_perron_certificate.py and Docs/physics/YMClayPhysicalCubeDobrushinCMP116Transport20261106.md already own physical-cube weighted certificate Mw<=qw, with exact rational verification and a firewall against physical admission by metadata.

Do not rebuild these as a separate Perron library. Standard finite-dimensional nonnegative-matrix and positive compact-kernel Perron theorems are used at their mathematical scope; an influence majorant is not the Wilson transfer operator.

## 2. Single weighted Perron condition pays temporal decay

On the full original finite spatial boundary of the actual b-cell Wilson slab K_b, choose product cell bundles, as in the previous terminal proof. Let A be a nonnegative entrywise majorant for within-layer influences from both incident slab potentials (sum of their rectangular oscillation bounds divided by four); let D majorize cross-layer influences in EITHER time direction. Bounds concern actual conditional TV (half L1). Use the same majorants in every layer. Define M=A+2D.

Suppose for each cutoff and spatial volume there is a strictly positive finite vector w with M w <= q w, with one common 0<q<1. The vector need not be independent of cutoff or volume for the finite-spectrum argument. In the earlier physical-cube roadmap, uniform weights may still be needed for a direct local-observable prefactor, but not for this spectral route. A sufficient and equivalent finite-matrix spectral condition with strict slack is rho(M)<q: take w=sum_(k>=0)(M/q)^k 1, so Mw=q(w-1). Conversely the weighted row norm gives rho(M)<=q. Uniform rho(M)<=q0<1 permits a fixed q in (q0,1). Irreducibility is not required.

Use r=q, so c=(r+r^-1)/2>=1 and
    [A+(r+r^-1)D]w <= c M w <= [(1+q²)/2] w < w.
Thus no second independent temporal margin needs to be established. More generally choose any r with c q<=1; the sharper smallest admissible r from this inequality is (1-sqrt(1-q²))/q, but r=q provides strict reserve without square roots.

For the finite open half-cylinder with m future slab boundaries, form the nonnegative influence matrix C_m with diagonal blocks <=A and neighboring blocks <=D, and left-boundary forcing columns d_j supported in layer 1, <=D_.j. Let u_j=(I-C_m)^-1 d_j bound coupled mismatch probabilities for a change of input cell j. Invertibility and positive inverse follow by weighted row contraction using the repeated vector w on every layer, not by an unweighted row norm. The weighted sum U=sum_j w_j u_j obeys U=C_m U+d, where d_1<=Dw and all other d_t=0. The positive vector W_t=r^t w is a supersolution of this forced equation: at the first layer the missing predecessor is precisely the forcing Dw, and at the free right end the missing successor improves the inequality. In particular every finite forced Neumann iterate starting at zero is <=W; this is the new proof body in the EXISTING BalabanFiniteWeightedInfluencePowerExact (a52babf3), reusing sumMono and positive finite-sum algebra. The physical comparison U<=W follows by the convergent positive inverse.

Hence for continuous f of the full boundary,
    sum_j w_j osc_j(E[f(x_t)|x0]) <= r^t sum_i w_i osc_i(f).
Pass to the actual finite-volume Perron time limit of K_b as in the previous proof. On each fixed finite volume, every nonconstant continuous transfer eigenfunction has a finite positive weighted coordinate oscillation seminorm. For any nonzero centered transfer eigenvalue lambda, cancellation of that seminorm yields |lambda|<=r, independent of the size or conditioning of w. The remaining spectrum of the compact self-adjoint positive transfer consists of zero/limits of eigenvalues. Thus ||P^b on centered||<=r, not just a local correlation bound with an uncontrolled prefactor. At a fixed positive physical duration b_n a_n ->tau this implies the actual same-H lower gap -log(r)/tau once the existing selected Gram and OS source are inhabited. No uniform ratio max w/min w required for this particular finite-spectrum route. No deduction of uniform weighted norm for arbitrary continuum observables. For q=0 choose a strictly positive overbound.

This is a sharper alternative to the constant-weight kappa+2eta<1 criterion. It does not assert actual weak-coupling rho(M)<1. If the true original slab within-layer influence is too strong, even the weighted criterion can fail; the direct selected marked decay remains an alternative, not an additional mandatory gate.

## 3. Translation/type quotient of the Perron test

For a translation-covariant periodic cell partition with finitely many types a, choose translation-invariant actual upper bounds A,D (actual suprema have the symmetry). For a block-circulant M on (x,a), define Q_ab=sum_y M_((0,a),(y,b)). A type weight v lifts to w_(x,a)=v_a and Mw<=qw is exactly Qv<=qv. Conversely average any positive supersolution over the finite translation group: positivity and linearity retain the inequality and give type weights. The infimum of positive supersolution bounds (finite Collatz-Wielandt via resolvent) therefore gives rho(M)=rho(Q). This identity is for the finite nonnegative influence matrix, not the physical transfer spectrum. A one-type homogeneous partition reduces to its ordinary row sum; weighting does not magically improve that case. A type refinement can help only if the actual conditional geometry supports the corresponding product bundles and bounds. Uniform physical spatial-tail estimates remain needed for the sums over displacements. No finite table of type weights substitutes for them.

## 4. Actual source payment: boundary derivatives are marked Wilson correlations

Let the original b>=2 slab integral be K_b(x,y)=integral exp(-S_b(x,z,y)) dH(z), with all temporal links and interior spatial links in z. S_b has the original spatial half-actions and temporal plaquettes, as already derived. For any differentiable changes of input bundle x_i and output bundle y_j, parameterized by s,t along actual compact-group paths, compact finite integration allows differentiation. The exact log partition identity is
    partial_s partial_t (-log K_b)
      = E_(x,y)[partial_s partial_t S_b]
        - Cov_(x,y)(partial_s S_b, partial_t S_b).
For opposite slab boundaries and b>=2, the direct mixed term is identically zero: no original plaquette touches both boundaries. The score insertions are literal derivatives of incident Wilson plaquettes; the boundary-only spatial half-action contributes deterministic marks and drops from the connected covariance. Consequently the cross-boundary rectangular oscillation is bounded by the supremum, over actual boundary changes, of the integral of the absolute connected boundary-score covariance over s,t in [0,1]. No new independent D coefficient. The corresponding within-boundary rectangular oscillation contains BOTH the local direct mixed action term and its conditional covariance. In particular increasing b alone cannot be claimed to remove the spatial half-action contribution. The identity is exact at finite cutoff on the actual conditional slab measure, not the periodic bulk covariance or free Gaussian covariance.

These are the specific CMP116/J marked estimates needed to upper-bound entries of A,D, with conditional boundary dependence retained; use the existing two-marked source and rooted shell producers if their actual domain and geometry include this boundary problem. For cross rows one can use either integrated absolute marks or a tighter signed rectangular estimate. Path lengths, number of fine boundary links, beta and support factors enter these marks; bare derivative bounds are not cutoff-uniform physical estimates. For same-boundary rows include the direct contribution. Given physical uniform entry majorants, form Q for translation-compatible types, or use the existing exact weighted row checker on M. This is the source-facing task, not a new abstract Perron proof obligation. The prior regular Hessian and exceptional source bounds must cover the ACTUAL integrated slab and all boundary sectors, not only a local relative chart.

## 5. Gielis ground-state identity on the same Wilson kernel

Use the actual positive normalized Perron h of K_b (lambda_b=lambda0^b), T_b=K_b/lambda_b, pi=h² dm, ||h||=1. Under multiplication by h the reversible operator P_b acts on L²(pi). Integrating the existing Gielis finite edge identity against the symmetric continuous weight h(x)T_b(x,y)h(y) gives the exact form
    <h f,(I-T_b) h f>
      = (1/2) integral h(x)T_b(x,y)h(y) |f(x)-f(y)|² dm(x)dm(y).
The diagonal terms reduce to ||h f||² by the actual Perron equation; complex case uses real part of cross term. For bounded continuous f this is literal Fubini; L² extension by continuity of the bounded transfer. Centered variance is Var_pi f. Hence the physical finite bound T_b<=r on h-perp is equivalent to the Poincare form lower bound (1-r) Var_pi f. This is the exact same Wilson H, not an auxiliary Langevin gap. It provides a second possible source route: a uniform actual stationary two-boundary Poincare form estimate. The finite Gielis edge positivity alone supplies nonnegativity, not the required strict uniform lower bound. No independent ground-state formula or Perron-density estimate required by the weighted half-cylinder route.

## 6. Acceptance and remaining terminal P0

Script scripts/check_ym_terminal_weighted_perron.py (e7ed3504), local OPENBLAS_NUM_THREADS=1 timeout 90s, exit 0, 3697 exact assertions PASS: 2722 forced weighted layer barriers (unweighted M row max 39/20, q=3/4), 811 translation/type quotient checks, 164 ground-state form checks. Exact rational comparators, not Wilson influence measurements. Remote blob ce0cc7b73da85e18a6689fc55d9b9456234199f4 equals local executed bytes. a52babf3 native affine nonnegative iterate and supersolution induction source-written, no Agda executable/kernel, no new postulates or CI.

All six terminal obligations retained. Physical gap actual uniform source row/marked decay (weighted route now reuses Perron; no uniform eigenvector weight condition for spectral route). Continuum actual selected mixed convergence, nuclear/OS regularity and full E(4); local fields actual curvature/stress/AF/OPE renormalization; noncollapse actual separated lower floor; same-H actual selected reconstruction; all actual compact simple G source. No claim that these physical leaves have been paid. Both Clay flags false.
