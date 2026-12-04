# Clay P0 terminal cut: original Wilson slab, local influence to same-H, separated curvature

2026-12-04. Start #1557 e5271a609804fc29de349c021712d373a387d99b. This is ordinary mathematical source proof plus a safe selected-limit proof body and exact finite regressions, NOT a Clay solution. Retain all earlier source and acceptance boundaries.

## 1. Literal terminal and ownership, not auxiliary targets

Primary Jaffe–Witten official problem, https://www.claymath.org/wp-content/uploads/2022/06/yangmills.pdf, printed pp.6–7 inspected visually 4 Dec: every compact simple G, nontrivial quantum YM on R^4, axioms at least as strong as the cited OS/Wightman ones, positive gap with finite mass threshold. Section 4 explains actual gauge-invariant local curvature/derivative operators, short-distance AF, stress tensor/OPE with the required singularities. An isolated one-particle upper gap, confinement, other matter theories and arbitrary 4-manifolds are extensions, not independent Clay requirements. Do not mistake optional stress-charge=H common-core theorem for the required local stress field, nor delete the local source requirement.

Rechecked #1536 de3fefc95db00da086c2320f371b601fe0e32c13, #1444 269a096daf445b6b6eafab8f6a6a9c414c04119b, #1551 732ccb66236604720dd677e0c7a7fa286bafb2d7, master search index. Latest #1536/#1444 commits reconcile roadmap; no new terminal inhabitant in those changes. Reopened actual source bodies:
- YangMillsDirectSourceOSLiteralClayMaxCutExact.literalClaySolution: three input families, compact-simple direct physical source, Goal1CanonicalCSource and same-system H6. YangMillsClayCMP119CorePhysicalH5Exact correctly removes the OS4 cycle. YangMillsClayGoal1CanonicalCSourceRound437Exact already drops optional common stress-H essential self-adjointness. R109 same completed marked source remains the local field owner.
- BalabanClayDenseCoreSpectralGapExact, YangMillsClayCMP119CoreSemigroupH3Exact, BalabanOSReconstructionMassGapProduction: retain same-H dense spectral projection, pre-gap construction and reconstruction. The legacy H2/H3 still consume total real-limit laws; selected E1 is the physically meaningful alternative. PhysicalPositiveTimeCylinderTest stores Set-valued labels; they alone are not inhabited physical support/gauge predicates.
- BalabanTransferEnergyDecayRatioCoordinateRound302Exact and R331: exact same-H rational decay coordinate cannot cover a general real spectrum, because exp(-tE) is real and positive at every finite E, and an exact strict order map from all real energies to Q cannot exist. R302 also declares ratio zero maps to a positive energy and is a right inverse for all rationals. This is not physical exp(-tH); zero is the limiting spectral coordinate at infinite energy, not a finite energy. Keep historical finite/rational envelope compilers only within their actual scope; rational q bounds on REAL spectral ratios are fine. Do not require exact eigenmodes at every point of continuous spectrum.
- BalabanTransferKernelTraceNaturalityExact and BalabanLiteralTransferNaturalityMasterExact derive the algebraic intertwiner from actual kernel and trace naturality. Neither constructs the physical slab kernel or proves its uniform gap. BalabanClayOSWilsonReflectionPositivityExact records imported finite Wilson RP. BalabanClayUniformPerronContractionExact correctly distinguishes finite projective diameter from uniform diameter. YMClayPhysicalCubeDobrushinFromGibbsExact and physical RG drift sources own relative conditional bound and common q; do not redo general Dobrushin comparison.
- R549 minimal Ward-gap and R77/R439/H6 same-system Gaussian reductio are already owned. Higher marked shell 170e9b31 correctly rejects arbitrary composite fourth cumulants as a proof of field-level non-Gaussianity. Below construct an explicit gauge-invariant separated curvature comparator and a direct same-H correlation reductio; no new general Gaussian predicate or alternate physical Hilbert space.

The actual required endpoint can be reverse-solved into (A) selected local mixed continuum correlations with genuine distributional regularity, full Euclidean covariance and OS reconstruction, (B) a positive real physical-time contraction on their SAME centered dense Hilbert core, (C) actual AF curvature/derivative and stress/OPE normalization/meaning with noncollapse, for each actual G. The finite marginal and outer activity estimates are P0 only to the extent that they pay these source leaves; exact native mean matching, isolated particles, confinement, optional stress charge identity, independently proving all generic compilers are not further terminal gates.

## 2. Actual original Wilson time-slab kernel, including gauge projection

For fixed finite spatial torus, let X=G^(positive spatial bonds) and dm=product normalized Haar. Actual spatial configurations x,y and temporal links g_v at spatial sites. Write s(u)=1-Re tr rho(u)/d (faithful unitary rho), S_sp(x)=sum of actual spatial plaquette deficits, M(x)=exp(-beta S_sp(x)/2), beta>=0. The exact one-cell temporal kernel is
    K(x,y)=M(x) M(y) int product_v dH(g_v)
      product_(e:v->w) exp[-beta s(x_e g_w y_e^-1 g_v^-1)].
This is the literal temporal plaquette word with the two neighboring spatial half actions, not an independent Wilson effective approximation. Gauge actions on the boundary are integrated by the temporal links. For periodic time length N>=2, integration of all temporal links followed by all spatial slices gives Z_N=Tr K^N. More generally every bounded admitted multi-time mark has its literal insertion inside this same kernel composition and trace. This follows by finite product Haar Fubini on the actual positive-bond partition by time, with each spatial action shared by two consecutive slabs; cyclic trace is justified by the continuous kernels/HS operators below. The finite rectangular torus and variable temporal extent are mathematical source constructions, not a claim that the existing Agda periodic equal-side carrier already implements them.

For x,y in X and normalized Haar, define the unconstrained convolution kernel C(x,y)=product_e exp[-beta s(x_e y_e^-1)]. Let P_g be the orthogonal average over the independent spatial site gauge action on L²(dm). C commutes with this projection (simultaneous gauge action conjugates the plaquette word) and M commutes with it. The preceding integral is exactly K=M C P_g M. This also proves symmetry. C is PSD: normalized real/imag matrix entries give a real unit feature v(u) with Re tr rho(u)rho(v)^*/d=<v(u),v(v)>. Each link kernel has the uniform positive tensor series e^-beta sum_(n>=0) beta^n <v(x),v(y)>^n/n!, and products preserve PSD. Thus K is PSD; its null space may contain nonphysical gauge sectors. For beta>0 faithfulness gives injectivity on the gauge-invariant L² sector: zero C quadratic form forces every real polynomial feature moment zero, since all tensor degrees have positive weights; Stone-Weierstrass gives density on the compact embedded group product. M is strictly positive and gauge invariant. No strict positivity on nonphysical complement, and beta=0 is the rank-one boundary.

K is a continuous strictly pointwise positive bounded kernel on compact X. It is Hilbert-Schmidt, self-adjoint and positive; the positive kernel Perron/Jentzsch theorem gives a simple largest eigenvalue lambda0>0 and continuous strictly positive normalized h, integral h²=1. Gauge invariance and uniqueness imply h is gauge invariant. Let T=K/lambda0, pi(dx)=h(x)² dm(x), and
    P(x,dy)=K(x,y) h(y) dm(y)/(lambda0 h(x)).
Then P is Markov, reversible w.r.t. pi and unitarily conjugate to T by multiplication by h; the physical vacuum is h. Thus on the gauge-invariant sector the logarithmic generator H_a=-log T/a is the actual finite spatial-volume physical-time transfer Hamiltonian for beta>0. This is the same original Wilson family after infinite temporal extent, not an unrelated stochastic model. The standard operator/measure facts used here are ordinary math; native admitted scalar, time-slice decoder, gauge projection/feature expansion and spectral theorem formalization remain. Lüscher CMP54 (1977) DOI 10.1007/BF01614090, Osterwalder–Seiler Ann Phys 110 (1978) DOI 10.1016/0003-4916(78)90039-8 retain attribution.

For integer b>=1, use the actual b-cell composed slab K^b; the stationary joint two-boundary law is
    pi(dx) P^b(x,dy)=h(x) h(y) K^b(x,y) dm(x)dm(y)/lambda0^b.
No coarse projection or Markov assumption on partially observed links. The full boundary spatial links can be bundled into physical spatial cells of a chosen positive size, preserving every coordinate. Conditional laws on these product bundles are well-defined positive continuous densities. This is a concrete normalized target for existing physical-cube relative-weight estimates.

## 3. Local influence -> uniform full spatial transfer spectrum (no global diameter)

For the actual b-slab joint law, condition the right boundary Y on left X=x. With physical spatial cell bundles i,j define C_ij as a uniform upper bound on TV change of the single Y_i conditional when only Y_j changes, and D_ij the analogous bound when only X_j changes. Include the actual h(Y) factor in C; it cancels from the cross rectangular difference in D. These are ordinary conditional TV, half L1 (convert older repository L1 bounds consistently). Suppose
    kappa = sup_i sum_j C_ij < 1,
    eta   = sup_i sum_j D_ij < 1-kappa.
No global boundary total-variation or projective-diameter bound. This is a sufficient source estimate, not asserted at the physical coupling. By existing conditional relative-weight comparison / coupled heatbath argument, for x,x' differing only in cell j, the conditional law difference for a continuous f is bounded by
    |P^b f(x)-P^b f(x')| <= sum_i osc_i(f) B_ij,
    B=(I-C)^-1 D.
For completeness couple the two right-boundary heat baths on the same finite cell product by successive single-coordinate maximal (or arbitrarily near-maximal) couplings, starting with their stationary marginals. The expected mismatch vector under one uniform random cell update satisfies u' <= (1-1/n)u+(Cu+D_.j)/n. Iterate; the row contraction drives the transient term to zero, yielding the displayed inequality by telescoping coordinate changes. This works with continuous compact blocks without assigning independent boundary variables to the interacting law. Taking suprema and summing input coordinates yields
    seminorm(P^b f) <= q seminorm(f),
    seminorm(f)=sum_i osc_i(f), q=eta/(1-kappa)<1.
Here the induced sum estimate uses ROW sums of B, not the mistaken column orientation. The proof also works for complex f using absolute differences. Every nonzero eigenvalue of P^b has a continuous bounded eigenfunction (the kernel is continuous and h positive), and a nonconstant function has positive finite seminorm on the finite product. An eigenfunction in the centered sector thus has |lambda|<=q. Compactness/self-adjointness gives
    ||P^b|_(1 perpendicular)||_2 <= q.
The estimate is on the entire finite physical centered Hilbert sector, not just a selected eigenmode, and includes the exclusion of an extra eigenvalue 1. For q=0 use any fixed overbound in (0,1). At physical duration b a, the resulting gap lower bound is -log(q)/(b a). This is exactly the real spectral calculus of the SAME K. It avoids rational energy coordinates, finite eigenmode correspondence in the continuum, and global diameter growth. For product independent cells the row condition can remain fixed even while global cross ratios grow exponentially. No volume-independent h or diameter estimate needed.

Actual input to the existing relative-weight owner: if the conditional potential of the joint boundary law is -log K^b(x,y)-log h(x)-log h(y) plus a constant, its rectangular differences in two Y cells and one X/Y cell bound C,D by tanh(osc/4) as in NativeGeneratedInteractionPhysicalEndpointCut. The h term in D cancels exactly; its Y-Y influence must be controlled (or obtain C directly by the original Gibbs half-cylinder conditional). The uniform margin is required on the real original composed slab at b=b_n with b_n a_n approaching a fixed physical time, not on bare weak-coupling links. Reuse the existing physical-cube, active RG and signed marked shell producers to pay these two local rows, including coarse complement and outer exceptional contributions. No claim of a physically inhabited q. The direct physical marked correlation route remains a valid alternative and can need weaker per-test estimates than this global spectral criterion.

## 4. Explicit temporal trace removal, selected Gram and same-H finite-time closure

The trace limit does not require a uniform whole-volume projective diameter. For a fixed finite spatial volume/cutoff, write T=P0+R where P0=|h><h| and R>=0, P0R=0. If q_a=||R||<1, then
    Tr R^m <= q_a^(m-2) ||T||_HS², m>=2.
This follows by summing actual nonnegative eigenvalues. Under section 3 q_a<=q^(1/b). Even without a uniform q, at fixed finite volume q_a<1 by compact positivity. For a bounded multi-time mark supported in k consecutive temporal cells, denote by A its actual time-ordered kernel insertion divided by lambda0^k. Pointwise absolute kernel domination |A(x,y)|<=M_F T^k(x,y) follows by inserting |F|<=M_F in the positive original integral. Hence ||A||<=M_F by |Af|<=M_F T^k|f|. For periodic N-k>=2,
    E_N F=Tr(A T^(N-k))/Tr(T^N), E_infinite F=<h,A h>.
By trace-norm inequality,
    |E_N F-E_infinite F| <= M_F(Tr R^(N-k)+Tr R^N)
                         <= 2 M_F q_a^(N-k-2)||T||_HS².
This also covers product and reflected marks on their actual finite supporting time interval. For each finite selected cutoff and spatial volume, choose actual temporal extent N sufficiently large that these errors vanish along the chosen diagonal for all of an increasing finite list of countable test pairs (including scale-dependent mark bounds). No uniform HS norm or equal-aspect-ratio statement is claimed. The physical infinite-volume/UV limit and restored rotation invariance remain actual selected-source obligations; temporal diagonal selection does not create Euclidean symmetry.

In the stationary infinite time cylinder, split at a site plane and integrate the positive-time source with the ground-state boundary factor. A bounded complex gauge-invariant future functional F gives a boundary vector psi_F in the SAME L² space. The literal reflected Gram is <psi_F,psi_G>, and translating G by b cells gives <psi_F,T^b psi_G>; this follows directly by gluing the two half-cylinders using K^b and h, with conjugation on the reflected half and the same vacuum normalization. Centering subtracts its vacuum component. The norm of the half-time translate of F is the full-time autocorrelation. Thus the section 3 bound gives for every centered positive-time finite complex span
    0<= ||psi_(tau_b/2 F)||² <= q ||psi_F||²
when b is even. For physical b_n a_n -> tau>0 choose even b_n; same test transport/physical translation convergence must be proved. Exact centering can use finite stationary expectations; finite periodic centering introduces errors controlled by the same three/four marked expectation bounds and trace tails. For fixed physical tests these errors can be made to tend to zero as above. No assumption of uniform decay for every arbitrary lattice function or of fixed cutoff test density in the continuum.

Native commit c0d58102 extends the EXISTING safe YMClayE1VariableCutoffCylinderLimitExact with selectedAffineDefectClosed, selectedPhysicalTimeGramDefectClosed and selectedSeparatedGramFloorClosed. These are actual proof bodies using selected addition, scalar multiplication, finite Gram convergence and closed nonnegative cone; no total sequence-limit operator, no new algebraic authority. The first two permit a vanishing signed finite-cutoff error in q*unshiftedGram-shiftedGram; the last transports a separated positive lower floor. For complex tests use real Gram values: real/imaginary parts and actual reflection symmetry (the earlier admitted complex half-square proof) or the actual complex Gram real-part topology, not ordering complex numbers. The fixed physical test support, centering, finite time identification and scalar laws must be attached to the same admitted source. No Agda kernel run here.

After actual OS0/1/2/3/5 and selected reflection construction on that family, define the pre-gap OS quotient and time semigroup e^-tH. On its dense centered positive-time span the preceding inequality becomes
    <psi,e^-tau H psi> <= q||psi||².
Continuity extends to its entire vacuum-orthogonal completion. By the real spectral theorem the projection to [0,r] for any r< -log(q)/tau must vanish: on its image e^-tau H >=e^-tau r>q. This excludes additional zero-energy vectors and all continuous or discrete subgap spectrum without a separate selected rational mode identity. The positive rate is in the actual physical time. Same-family OS4 follows from the gap and the required Euclidean covariance and local clustering class; do not assume it to reconstruct H. Alternatively the previous per-test unbounded-time autocorrelation proof works with source-specific prefactors without a common one-step relative Gram inequality. This is a direct mathematical same-H proof; no second independent spectral/Hamiltonian record inhabited. The legacy literal terminal adapters still need a real selected-source migration.

## 5. C and H6: explicit separated curvature comparator, finite mass threshold and direct same-H reductio

The official local AF requirement itself can pay continuum noncollapse, rather than promoting a finite elementary plaquette lower bound (even the stronger polynomial floor 79836301). Compute the actual leading FREE curvature comparator with a fixed orthonormal Lie basis of dimension d_g and normalization in which free connection covariance in Feynman gauge is delta_mu,nu delta_ab/(4 pi² |x|²). Linear magnetic curvature F12 has separated covariance delta_ab times
    C12(x)= -(partial_1²+partial_2²)(1/(4 pi² |x|²))
           = (|x|²-2(x1²+x2²))/(pi² |x|^6).
Longitudinal gauge terms cancel in the curl. For the centered Wick composite O= sum_a :F12^a F12^a: (gauge-invariant leading curvature polynomial with the specified metric), its connected two-point function is exactly 2 d_g C12(x)² by Wick. The value on the time axis at t>0 is 2 d_g/(pi^4 t^8). This computes a comparator, not the interacting correlator.

Choose any smooth nonnegative test f_t of integral 1 supported in the box of radius t/16 in each coordinate around (t/2,0,0,0). It lies strictly in positive time. For x,y in its support, separation theta x-y has temporal magnitude between 7t/8 and 9t/8 and each spatial magnitude <=t/8. Therefore |theta x-y|²<=21t²/16 and the numerator of C12 is >=47t²/64. Their ratio gives C12>=3008/(9261 pi² t^4)>1/(4 pi² t^4), and
    S_free,c(theta f_t,f_t) >= d_g/(8 pi^4 t^8).
This is an exact bound on the entire support, not a finite sample. There is no contact term since the supports are disjoint. Magnetic curvature squared is even under time reflection.

On the actual selected continuum family, let O_t be the source-renormalized curvature polynomial in the matching normalization; account for positive coupling/logarithmic normalization c(t) and actual operator mixing in the selected local source, rather than assuming bare plaquette times a^-4 is that field. It is sufficient to establish the actual relative short-distance two-mark estimate
    |S_YM,c(theta f_t,f_t) - c(t)^2 S_free,c(theta f_t,f_t)|
       <= c(t)^2 d_g/(16 pi^4 t^8)
for some fixed small physical t>0, c(t)>0. Then the centered OS norm of that actual separated field is >=c(t)^2 d_g/(16 pi^4 t^8)>0. This is a concrete lower budget for the already-required AF/OPE matching, not a new independent H6 computation. More generally a cutoff-uniform lower floor for these actual renormalized marks, with vanishing selected errors, passes via selectedSeparatedGramFloorClosed. The comparator by itself does not supply interacting short-distance matching or OS regularity/UI. The same physical test in the limit must be constructed, not a shrinking bare plaquette.

Given that nonzero centered vector psi and a positive same-H gap lower bound, finite mass threshold follows without proving an isolated eigenvalue: by strong continuity C(s)=<psi,e^-sH psi> tends to ||psi||²>0 as s->0, hence is positive at some s>0, and spectral calculus gives
    0<Delta_* = inf spec(H|vacuum perpendicular)
       <= (1/s) log(C(0)/C(s)) < infinity.
The positivity of a fixed separated norm also prevents the quotient from being one-dimensional. This establishes the spectral meaning of finite mass once the actual C/OS and gap inputs are paid.

For the stronger repository H6 Gaussian-Ward reductio, use the same gauge-invariant O rather than a claim that arbitrary composite non-Gaussianity implies interactions. If the SAME theory under its field-level free/Gaussian hypothesis has the actual massless Maxwell curvature Wick correlator above at ALL separated points (requires actual Ward/Maxwell meaning, not merely UV AF or a local quadratic symbol), then for a fixed positive-time nonnegative f of bounded support the connected autocorrelation after time translation t is bounded below by c t^-8 for sufficiently large t. Indeed reflected vs translated support separations have time t+O(1) and bounded spatial offsets; the displayed formula yields a positive lower coefficient. The already-established same-H gap instead implies <=||psi_f||² exp(-Delta t). Contradiction as t->infinity. This is a direct gauge-invariant same-correlator obstruction, avoiding a separate exact Maxwell one-particle/Fock spectral embedding when that actual separated Ward implication can be proved. The physical field-level Wick meaning and Ward implication remain; arbitrary non-Gaussian composite moments still do NOT prove field-level non-Gaussianity. Retain existing R549/R77/H6 semantics until actually supplied. For literal Clay local nontriviality one needs the actual YM local correspondence plus noncollapse, not an arbitrary massive scalar or the free comparator.

## 6. Executed acceptance and exact remaining terminal source leaves

Local OPENBLAS_NUM_THREADS=1 timeout 90s script scripts/check_ym_terminal_slab_curvature.py at 17560c9b:
- 322 exact checks on Q8 finite subgroup one spatial four-edge cycle: direct four temporal gauge-link sum equals convolution reduction for all 64 boundary pairs, symmetric strict pointwise positivity, all 255 principal minors nonnegative, rank 5 (gauge-projected). This is a finite comparator, not the 4D continuum or continuous G numerical integration.
- 176 exact independent product-transfer checks: global cross ratio 9^n versus common spectral bound 1/2, trace tail and actual periodic Walsh correlation.
- 1621 exact symbolic/rational separated curvature checks: exact differentiated free covariance and sampled support points for dimensions 3,8,14,248; the support-wide lower bound is the analytic argument above.
2119 total exact assertions PASS, local Git blob 7ff0b33d3d380ed0162204c44282e8367c30347d equals remote readback. No Agda executable, no kernel or CI, no new postulates. The actual transfer and spectral theorem arguments are ordinary source-written mathematics, not newly formalized analytic group authorities.

P0 terminal order:
1. Actual source (all actual compact simple G) and uniform physical scale: construct common b_n a_n->tau>0 and actual local conditional kappa+eta<1 on original slab/half-cylinder, OR actual selected dense local marked decay on unbounded physical times. Need actual full interacting/exceptional and surviving coarse-law estimates, not finite transfer positivity. This can be paid via the existing published matched CMP116 lane or native generated-action closure. Compute common adjoint marginal/strict beta history and remainder only as required to establish this physical source and local AF. No separate E/I marginal remains.
2. Actual selected continuum and OS: mixed curvature/derivative/stress marks, genuine convergence and distributional OS0/5, full E(4) orientation defect, physical support/gauge, complex RP and OS reconstruction on the same normalized original family. Use trace diagonal where helpful; retain real selected limits, not total limits.
3. Actual local AF/OPE matching with nonzero separated lower budget above, upper moments/UI and actual stress/curvature/derivative operator semantics. Then finite mass threshold and noncollapse on the same H. Stronger same-system Gaussian-Ward reductio needs actual all-distance field-level implication.
4. Apply actual real spectral form closure and complete existing literal group-indexed Clay witness; migrate legacy impossible total limits and exact rational spectral coordinates, native analytic witnesses and transitive kernel audit. Do not claim proof of a uniform margin, existence of continuum, or full Clay inhabitance yet.

Both Clay flags false. No optional isolated-particle/confinement/TOE requirement added.


## 7. Terminal-only B: one physical slab coarse/residual Dirichlet comparison

2026-12-04. Reopened actual BalabanDirectTransferSchurGapWeldExact, BalabanP33EffectiveSchurGapStepExact, BalabanP33ProjectionSchurCrossPollinationExact, finite total covariance, the selected real same-H source and the physical Perron construction. Their signed Schur/transfer receivers are not themselves actual physical mixing. Avoid a separate auxiliary dynamics or a repeated gap-loss bound across arbitrarily many UV shells. Work on ONE actual slab duration b_a a -> tau>0 and one physical retained boundary algebra. This is an alternative estimate for B, not an additional mandatory terminal alongside direct marked decay or the existing weighted Perron criterion.

For fixed cutoff and finite spatial volume, let (X,Y) be the stationary two-boundary pair from the literal original Wilson slab, law pi(dx)P^b(x,dy). In L2(pi) on the physical gauge-invariant boundary functions, T=P^b is self-adjoint positive with 0<=T<=I, by the actual Wilson transfer and ground-state conjugation of section 2. Let C(X) be the actual gauge-invariant retained boundary readout at a selected fixed physical coarse scale (the algebra may be generated by the gauge-invariant physical functions of the native coarse holonomies). P_c=E[.|C] is the orthogonal conditional projection on this very law. This does not assert that successive coarse boundary configurations form a Markov process. Compression P_c T P_c on the retained space is a positive self-adjoint Markov operator whose stationary pair is the actual pushforward of the two-boundary slab.

For a centered real or complex f, write p=P_c f, r=f-p, D(f)=<f,(I-T)f>= E |f(X)-f(Y)|²/2. Norm squares of p and r add exactly. Write E_C=E[.|C(X),Y] on the joint law. There are precisely TWO quantitative inputs to this direct physical comparison:
  (i) retained compression: D(p)>=delta ||p||² for every centered retained p;
  (ii) conditional residual forgetting: ||E_C r(X)||²<= (1-kappa)||r||² for every r with P_c r=0.
Here delta,kappa>0 are common cutoff/volume-independent bounds at the ONE physical duration and fixed physical coarse scale; both can be <=1. They must be proved for the original full law, including the all-sector contributions. They are not asserted by flat whitening or formal conditional expectations.

Proof of full gap without any separately small off-diagonal feedback: conditional variance minimizes conditional squared error. Since f(Y) is measurable w.r.t. (C(X),Y),
    2D(f) >= E Var(f(X)|C(X),Y)
          = ||r||²-||E_C r(X)||² >= kappa ||r||².
The middle identity uses the actual conditional expectation; p(X) is measurable in C(X). The triangle inequality for the seminorm of (I-T)^(1/2) gives D(p)<=2D(f)+2D(r)<=2(D(f)+||r||²), since T>=0. Therefore
    delta ||p||² <= 2(D(f)+||r||²).
Multiply by kappa and add the first inequality multiplied by delta; substitute kappa||r||²<=2D(f). This gives
    kappa delta ||f||² <= (2 kappa+2 delta+4) D(f).
Hence with gamma=kappa delta/(2 kappa+2 delta+4)>0,
    ||T|centered|| <= 1-gamma.
The improved (nonessential) bound uses the triangle inequality before squaring:
    gamma_opt=[2/kappa + (1+sqrt(2/kappa))²/delta]^(-1).
No assumption that P_c commutes with T. No upper norm bound on the coupled derivative blocks and no successive UV loss product. Use the same selected Gram passage to the actual continuum H, with physical m_G >= -log(1-gamma)/tau. All test sources and the vacuum subtraction must belong to this same family. For real and complex f, conditional variance is E|f-Ef|² and the same proof holds.

The second source bound has an explicit stationary conditional-law test. At given c,y, let nu_c be the marginal law of X|C=c, and nu_(c,y) its actual posterior after Y. If nu_(c,y)>=kappa nu_c a.e. as measures (a stronger sufficient condition), then for every constant z,
    int |f(x)-z|² dnu_(c,y) >= kappa int |f(x)-z|² dnu_c.
Minimize over z on both sides, average c,y, and obtain (ii). Equivalently (ii) is the actual conditional maximal-correlation bound on the entire residual space. The quadratic-form version can use averaged weighted fibre estimates and need not have worst-boundary minorization; do not require the stronger pointwise version if direct residual forgetting is available. This avoids controlling the within-boundary spatial interaction oscillation by a Dobrushin row, which may be inappropriate at weak coupling. At fixed finite compact cutoff, positive continuous original slab density and compactness give finite positive comparison constants (e.g. the minimum/maximum stationary transition-density ratio gives a posterior minorization); these generally deteriorate with volume and beta. That fact is NOT a uniform physical bound.

The retained compression must still have an actual physical gap. A strong-coupling approximation needs an actual same-source overlap/relative Dirichlet comparison; cannot assume one. To derive residual forgetting use the existing relative conditional covariance/marked localization on the FULL actual two-boundary law, not just Gaussian constrained fluctuations; ensure the estimate applies to the complete residual algebra, or use direct selected per-test full-source decay instead. The aggregate P_c is at the final physical scale, so the required kappa is not the product of unrelated per-UV-step certificates. This comparison removes the need to pay a global microscopic worst-case influence row or a separately small Schur feedback; it does not prove either of the two uniform source estimates.

Native source body b5f33436 extends EXISTING BalabanP33EffectiveSchurGapStepExact with the exact denominator-cleared nonnegative rational inequality, usable with rational caps on real Dirichlet forms. It is source-written, no Agda kernel receipt. Real analytic proof above uses the actual original Wilson joint law and the known positive transfer; no alternative Hamiltonian is introduced. Standard variance/Poincare comparison and Lüscher/Osterwalder-Seiler attribution retained. Both physical A/B/C endpoints and Clay flags remain open. 


### Independent finite exact check

b7568f84 scripts/check_ym_terminal_coarse_residual.py, committed blob cedfd3e38f3ba2b2d7a4ce74ef9c8df0cf7fcd27. Local timeout 90s PASS: actual finite Q8 gauge-integrated spatial four-edge cycle temporal-only slab (no spatial plaquettes), with the same convolution as the earlier exact temporal-sum comparator. Stationary law uniform, actual center-membership holonomy readout. Exact posterior minorization kappa=660736/711361; exact retained compression gap delta=2819200/2825761; denominator-cleared full floor gamma=465686732800/3946411646369. All principal minors of T, posterior conditional variance minus kappa times fibre variance, twice the actual transfer Dirichlet form minus posterior variance, and the final centered gap form were nonnegative (1020/1020 counted minors). Local test used the exact needed donor function definitions copied from the fetched existing script; new script blob read back matches local bytes. No continuum, continuous-group, or four-dimensional uniform constant asserted. No kernel or CI.


## 8. Exact physical slab memory elimination and bidirectional gap criterion (GRQFT cross-weld)

2026-12-04. Work on the actual original stationary Wilson physical gauge-invariant centered Hilbert space of §7, not a toy update rule, auxiliary Langevin generator, or a bare restart. Reuse BalabanDirectTransferSchurGapWeldExact, BalabanP33EffectiveSchurGapStepExact, BalabanP33ProjectionSchurCrossPollinationExact, and §7's exact conditional projection. The new source-facing route is an alternative to the conditional-posterior forgetting test, not another mandatory Clay terminal. Standard Schur/Feshbach and Mori–Zwanzig projection mathematics is prior art (Bach–Fröhlich–Sigal DOI 10.1006/aima.1998.1733; Lüscher DOI 10.1007/BF01614090). This is the specialization to the existing physical slab and its complete retained/residual algebra.

Let T=P^b be the literal positive self-adjoint contraction at b a -> tau>0, acting on the centered Hilbert space. Write E for the orthogonal conditional projection on the actual physical retained algebra and F=I-E. These preserve the centered space. In the orthogonal splitting let
    T = [[A,B],[B*,C]],  A=ETE, B=ETF, C=FTF,
where identities in each formula mean identities on the indicated summand. T need not preserve the range of E. Starting from (p0,r0), the exact projected recurrence is
    p_(n+1)=A p_n + B C^n r0 + sum_(j=0)^(n-1) B C^(n-1-j) B* p_j.
Proof: r_(n+1)=B* p_n+C r_n; substitute its iterated formula into p_(n+1)=A p_n+B r_n. In particular E T² E-A²=BB*; exact retained semigroup at integer slab times holds iff B=0. Each memory operator M_k=B C^k B* is positive because C>=0. No independent resampling or assumed Markovian coarse evolution is allowed.

### 8.1 Necessary and sufficient quantitative cut

Assume I-C>=kappa I, 0<kappa<=1, on the COMPLETE centered residual space. Define K=(I-C)^(-1)B*, S=I-A-B(I-C)^(-1)B*. These use the actual physical T. For f=p+r,
    <f,(I-T)f> = <p,Sp> + <r-Kp,(I-C)(r-Kp)>.
This is the exact orthogonal completion of the quadratic form, by expanding the square. Thus S>=0 and <p,Sp>=inf_r <p+r,(I-T)(p+r)>. If the full gap form is >=gamma I, then I-C>=gamma I and S>=gamma I (take r=Kp); hence these conditions are necessary uniformly, not just sufficient. They do not require §7's stronger posterior contraction on X|C(X),Y.

Conversely suppose S>=delta I with delta>0. Since T²<=T, its residual corner gives B*B<=C-C². Multiplication by (I-C)^(-1) on both sides and functional calculus yield K K*<=C(I-C)^(-1)<=((1-kappa)/kappa)I. Hence ||K||²<=(1-kappa)/kappa. Write z=r-Kp. Then
    ||f||² <= (1+2||K||²)||p||² + 2||z||²,
    <f,(I-T)f> >= delta||p||²+kappa||z||².
A sufficient floor is
    gamma=min(delta*kappa/(2-kappa), kappa/2).
This is a single physical-slab estimate with no successive UV loss product. Uniform positive kappa,delta give a positive same-H physical gap by the already existing selected Gram passage, m>=-log(1-gamma)/tau. If the full cutoff slab has a common gap gamma, both input margins can be chosen >=gamma. Centered zero modes are excluded by this form; constants were removed before compression.

### 8.2 Positive memory tail and finite certification target

S=I-A-sum_(k>=0) M_k, convergent in operator norm if kappa>0. For N>=0,
    0 <= sum_(k>=N) M_k
       = B C^N (I-C)^(-1) B*
       <= (1-kappa)^N B (I-C)^(-1) B*
       <= (1-kappa)^N I.
The last bound is S>=0 and A>=0, not an assumption of small off-diagonal coupling. Therefore it suffices to prove on the actual retained algebra
    A + sum_(k=0)^(N-1) M_k <= (1-eta) I,
    eta > (1-kappa)^N.
Then delta=eta-(1-kappa)^N>0. Conversely if S>=delta I, every partial sum has margin at least delta, and N can be chosen to make the tail <delta/2, uniformly if kappa,delta are uniform. This turns the whole B cut into a finite number of complete-algebra positive-form estimates at a single physical resolution, once residual coercivity is derived. N is a physical slab-memory horizon, not an assertion of fixed finite lattice size or a test-list replacement.

Negative control: A=C=1/2 and B=1/2 on two one-dimensional centered summands gives T positive, T²=T, separate retained/residual gaps 1/2, yet S=0 and full gap zero. Ignoring memory is unsound. B=0 yields the usual exact orthogonal split. A physical nontrivial local OS state is still required; these inequalities alone cannot establish existence/noncollapse.

### 8.3 Metric/source transport and actual local law

Master UnifiedEffectiveActionBoundary.JointMicroscopicState is only a flat/curved × vacuum/excited abstraction. Reuse GRQFTSourceNativeQFTRecoveryProvenanceExact, GRQFTR457SourceNativeRecoveryBindingExact, CommonEffectiveActionVariationExact and CMP119SingleSectorSharedSourceStressWeldExact; do not add a second recovery endpoint. PR #1460 fa0209cf has directional signature and Hodge source receipts, not an unconditional physical signature/OS proof. PR #1536 de3fefc9 and #1557 b734b9c7 retain original source authority. No universal Planck tick or fixed background physical preferred frame is introduced.

The exact normalized local source transport from the existing §26 log-integral identity is as follows. In a fixed smooth transported chart, write w_h(X,y)>0 for the complete joint density (including metric-dependent reference and chart Jacobian) against fixed reference dX dy, Z_h(X)=int w_h dy, conditional E_X, and score L_h=D_h log w. Under justified differentiation under the finite-cutoff integral:
    D_h log Z_h(X)=E_X L_h,
    D_k D_h log Z_h(X)=E_X D_k L_h+Cov_X(L_h,L_k),
    D_h E_X O_h=E_X D_h O_h+Cov_X(O_h,L_h).
The normalized total expectation has the same formula with unconditional expectation. Iterated differentiation gives the complete marked cumulants; if a block map varies with the metric, transport it to fixed coordinates and retain its derivative in w and O, or explicitly differentiate its kernel. The curvature stress is the renormalized derivative of the SAME source; the vacuum normalization must be retained for the gravitational consumer even when it cancels in normalized YM correlations. No bare log density, ignoring the reference derivative, or independent stress source is allowed. These are standard score/log-integral identities, not new nonperturbative bounds.

The source-side work is now explicit: (R02–06) derive the actual all-history connected interaction and metric/source derivative norm including new coarse, short and mixed exceptions; (R03–04/S05) evaluate the actual outer adjoint marginal and remainder and reverse calibrate; (R07/E) derive summable renormalized marked defects incl. metric-dependent chart and contact/mixing terms; (R08–09/B) obtain cutoff/volume-uniform residual coercivity and actual positive finite-memory retained margin above, OR the existing direct full marked decay/§7/Perron route; (C) local stress/Ward and noncollapse on the same OS H. Do not add GR recovery to the Clay premises. Separate gravity consumer needs actual diffeomorphism Ward identity and same-source metric backreaction, continuum Lorentzian recovery and controlled corrections. UV coercivity by itself does not bound B or the surviving retained law.

Status: ordinary analytic proof written for exact operator/score reduction; no independent kernel, continuous Wilson integration, new physical constants or Clay/GRQFT promotion. Both Clay flags remain false.
