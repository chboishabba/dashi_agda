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


## 9. Native hyperfabric source: complete chart, weighted pushforward and one whole residual energy

2026-12-04. Correction to §8 framing: the native DASHI hyperfabric already owns the coarse/fine and time/refinement carrier; do not replace it with a new joint-state interface. Reopened exact-head Core/MultiscaleMDL, Core/CoarseFineRelativeFibreExact, Core/ConsumerRelativeReductionKernelExact, Unified/TOE369CoarseFineIntertwinerMaxCutExact, Physics/Foundations/CoarseObservableFactorisationBidiExact, YMClayR445TimeKResidualHyperfabricExact, YMClayOriginalF19R445DecoderCommutingSquareExact, YMClayOriginalR445NativeF19WeightedPhysicalSourceBIDIExact, YMClayOriginalWilsonF19FineTwoMarkMomentBIDIExact, BalabanNestedConstraintMinimum and Docs/physics/YMClay369Original1024GaugeFibreSingerWilsonPhysicalMaxCut20261123.md. Original signed-zero branch and 128 selected + 896 spectator original links remain indispensable. A 9D address chart does not add physical dimensions; C4 parity carry is not SU(N) phase; a section is not a conditional probability.

### 9.1 Exact reopening is already the source of complete dynamics

For original projection q, residual rho and reopening R with R(q(x),rho(x))=x, define E(x)=(q(x),rho(x)). For any actual supplied deterministic step d and consumer O, define d_hat(z)=E(d(R(z))) and O_hat(z)=O(R(z)), where R on a pair is the existing reopen. Then d_hat(E(x))=E(d(x)) and O_hat(E(x))=O(x); induction gives exact agreement for any finite word of supplied actions. Only on the encoded image is R asserted to be a two-sided inverse; arbitrary pairs need not be admissible. The existing Reduction.consumerFuturePreserved induction is reused, not rewritten. Source implementations are in the original CoarseFineRelativeFibreExact and YMClayR445TimeKResidualHyperfabricExact owners. The actual C4 one-step carry is a literal instance; no coarse-only factorisation is inferred. This is deterministic transport of supplied steps, not a construction of the physical quantum transfer.

For the original positive normalized Gibbs law mu, apply the actual weighted pushforward to q: nu=q_*mu. The observable pullback Jg=g o q is an isometry L2(nu)->L2(mu), and its adjoint is J*F=E_mu[F|q] as a function of the coarse variable. Indeed <Jg,F>_mu=<g,J*F>_nu by disintegration. Thus P=JJ* is the orthogonal projection, J*J=I and Q=I-P. These are physical weighted maps, not the source-address section or a uniform ternary average. The original full chart with rho retains mu exactly by reindexing; q alone does not. For nested deterministic projections q2 o q1 with induced measures, J02=J01 J12 and J02*=J12* J01*. Joint marked pushforward is applied to the entire product (1,F,G,FG or higher words), not to separately averaged factors. For actual stochastic/transfer kernels use this Hilbert operator transport, not the deterministic step compiler.

### 9.2 Whole-system elimination before fine estimates

Fix the actual stationary physical slab T from §7, restrict to the centered physical Hilbert space, and put D=I-T. On a nested sequence of retained subspaces H0 subset H1 ... subset Hm=H, define E_j orthogonal projection onto H_j and Q_j=E_j-E_(j-1) for j>=1. These are pairwise orthogonal projections by nestedness. All are on ONE law via the weighted native pushforwards; separately chosen approximate laws need a comparison theorem. Choose the physical target E_0. D>=0 and D<=I.

If D is coercive on the whole residual (I-E0)H, the exact terminal Schur form is
    <p,S0 p> = inf_{r in (I-E0)H} <p+r,D(p+r)>.
At any intermediate H_j, eliminate its orthogonal complement by the same variational rule, obtaining S_j. Then
    inf_{z in H_j, E0 z=p} <z,S_j z>
      = inf_{f in H, E0 f=p} <f,D f>.
Proof: every f with E0 f=p decomposes uniquely as z=E_j f plus w orthogonal to H_j; the condition depends only on z. Taking the two infima gives the direct one. Coercivity on the entire residual ensures attained inner minima and the intermediate residual Schur floors: for z orthogonal to H0, every z+w lies in the whole residual, hence <z,S_j z>>=kappa||z||². This is the actual positive operator counterpart of the existing BalabanNestedConstraintMinimum (standard Schur quotient/variational principle). No multiplicative scale-loss penalty is necessary for exact elimination; estimates of the actual operator may still cost. Compressing T afresh at each stage without memory is not this operation.

### 9.3 Quantitative residual shell cut (sufficient, not asserted)

Use the actual orthogonal shell projections Q_i. Suppose on every shell D_ii>=d_i I with d_i>0 and there are symmetric nonnegative off-diagonal bounds b_ij >= ||Q_i D Q_j||/sqrt(d_i d_j), i!=j. Let positive weights w_i obey sum_(j!=i) b_ij w_j <= theta w_i, theta<1. Then for r=sum r_i in the entire residual, put a_i=sqrt(d_i)||r_i||. Weighted 2 a_i a_j <= (w_j/w_i) a_i²+(w_i/w_j) a_j² bounds the total negative mixed terms by theta sum a_i². Consequently
    <r,D r> >= (1-theta) sum_i d_i ||r_i||².
If inf_i d_i>=d*>0 this pays §8's kappa=(1-theta)d* at any depth. The estimates must refer to the actual physical slab form on the COMPLETE shell spaces, not to a gauge-fixed bare Hessian or a few smooth marks. On nested native conditional algebras the off-diagonal entries of D are -Q_i T Q_j; the diagonal deficit and mixed entries are two-boundary joint marked forms on the same original slab. A sufficient test is relative shell bounds with b_ij<=K lambda^|i-j|, 0<lambda<1, and 2K lambda/(1-lambda)<1 (unit weights); otherwise use the weighted test or the full variational infimum. No such actual depth-uniform constants proved here.

The source-facing target is now to use the existing full generated interacting regular/exceptional locality and actual stationary two-boundary conditional law to estimate these blocks (or the global residual form directly), and then the one memory-corrected retained margin of §8.2. A UV relative Hessian bound alone does not imply these transfer bounds. Thin holonomy collapse in the existing all-depth proof excludes treating thin retained paths as a sufficient informative physical observable. Use the already selected native averaged readout or appropriately renormalized physical marks; no proof of its physical uniform adequacy supplied. The two independent remaining cuts are actual residual coercivity and actual retained memory margin, or the original dense-test decay bypass.

### 9.4 Attribution and trust

Johl Brown's native hyperfabric research direction and this 2026-12-04 instruction are credited; original DASHI geometric, residual and source-specific owners retain their authorship and provenance. New agent-assisted DASHI source integration here is distinct from JMD/meta-introspector's actual source artefacts, prompts and diagrams (see DASHI/Interop/DistributedEpistemicFabricSourceAtlasExact, attribution categories; no new JMD source contribution inspected or copied here). Standard disintegration, conditional expectation, weighted Schur test and Schur/Feshbach elimination retain mathematical prior art; Wilson original action, Bałaban RG, Lüscher transfer, Osterwalder–Schrader reconstruction and Mori–Zwanzig projection remain separately attributed. This is not a novelty or legal-title adjudication. No local Agda acceptance, no CI, no new physical decay, continuum or GRQFT theorem. All A/B/C open.


## 10. Actual microscopic temporal channel: local native residual forgetting amplified at physical time (2026-12-05)

Entry ace38d7f. Reopened #1557 §2/7–9, actual all-depth §30 (new common normalized density comparison, commit 43fbb8f3), #1536 e4068bbf, #1444 d9d88ba5, #1573 6ea8bb49, #1291 e637a9a2 and current master base c67d5d0e; PR metadata alone is not proof acceptance. Reuse the original Wilson transfer, native weighted conditional pullback and existing Itakura overlap comparison (Docs/physics/YMClayItakuraOriginalWilsonConditionalVarianceAndOverlap20261109.md). The new payment is an actual physical transfer lower bound on a specified local residual, not a heat-bath gap relabelled physical time.

### 10.1 Actual local temporal channel, no ground-state estimate

Use the literal K of §2 with physical stationary Markov operator P, 0<=P<=I on L2(pi), pi=h² Haar. Let S be m specified positive spatial links on one boundary. Retain the exterior, or any gauge-equivariant native readout R(X) whose fibres agree on all links outside S (additional retained information allowed). Let Q_R=I-E[.|R] on that boundary. The original boundary gauge action preserves the conditional algebra for the chosen equivariant readout; Q_R then preserves physical gauge-invariant functions. Work with regular conditional measures, which exist on the compact standard Borel source. Denote the oscillation of the faithful normalized Wilson deficit s by Delta_G<=2.

For x,x' in one fibre and any y, in the actual temporal Haar integral only the m temporal plaquette factors involving the changed boundary links can change. Holding the integration variables fixed gives the pointwise ratio range [exp(-beta m Delta_G),exp(beta m Delta_G)] after removing the boundary M(x)/M(x') factor. Integration preserves these bounds. Thus for all y,z the exact original K obeys
    K(x,y)K(x',z)/(K(x,z)K(x',y)) <= exp(2 beta m Delta_G).
No factor from the spatial half-action or h survives the rectangular ratio. The same statement holds for the conditional joint law of X,Y given R(X)=r: relative to its original fibre conditional reference and Haar on Y the density is proportional to h(y)K(x,y)/h(x), with separate x/y normalizations cancelling. This uses the actual one-step law, not independent plaquette or boundary measures.

Set q=tanh(beta m Delta_G/2). A positive likelihood ratio with max/min<=L has TV<= (sqrt(L)-1)/(sqrt(L)+1) after normalization: for mean-one ratio in [l,u], TV<= (u-1)(1-l)/(u-l) by the chord bound on (t-1)_+, maximize at l=1/sqrt(L), u=sqrt(L). Thus both conditional channels X->Y and Y->X on a fixed fibre have oscillation contraction <=q; composing yields <=q² for the reversible positive X->Y->X channel on that conditional fibre. Its centered L2 operator norm is <=q²: the composed kernel is bounded relative to the fibre marginal by finite-cutoff compact positivity (uniform in x,y for the fixed cutoff), hence Hilbert-Schmidt, and all nonzero eigenfunctions have bounded versions; apply the oscillation bound to those versions, then the compact self-adjoint spectral theorem. The same argument applies for almost every fibre r with arbitrary conditional reference, including atomic fibres. Conditional maximal correlation squared is therefore <=q². Integrate r to obtain for every f in L2(pi)
    E Var(f(X)|R(X),Y) >= (1-q²) ||Q_R f||².
Here Var of a complex f means E|f-Ef|². Since E Var(f(X)|Y)=<f,(I-P²)f> and I-P²<=2(I-P),
    I-P >= c Q_R,    c=(1/2) sech²(beta m Delta_G/2).           (10.1)
No uniform global h bound, physical gap, source independence, smooth-mark restriction or infinite-volume argument is used. The bound is on all L2 functions on the chosen local residual, not just selected curvature marks. It does NOT assert that the entire complement of a mesoscopic retained readout is supported in a bounded number of changed links.

### 10.2 Amplify the same operator inequality, not repeated independent time estimates

For any positive contraction P and 0<=L<=I with I-P>=L, at integer b>=1 use scalar spectral calculus
    1-(1-x)^b >= b x/[1+(b-1)x],   0<=x<=1.
For x<1 this follows from (1-x)^(-(b-1))>=1+(b-1)x; endpoints by continuity. The function F_b(x)=b x/[1+(b-1)x] is operator monotone on positive operators: for b>1 express it as b/(b-1) times [I-(I+(b-1)x)^(-1)], and invert the positive order. b=1 is identity. Thus
    I-P^b >= F_b(I-P) >= F_b(L).                              (10.2)
No commutation of L and P is needed. In particular (10.1) gives
    I-P^b >= [b c/(1+(b-1)c)] Q_R.                            (10.3)
This is an actual source-to-physical-clock bound, valid on the whole specified local residual space. For r=Q_R r, positivity gives <r,P^b r><=[(1-c)/(1+(b-1)c)]||r||². It also bounds the Q_R diagonal block of P^b and its cross couplings by positivity. It is not a contraction of P^b as a map on a non-invariant residual subspace.

For b_a a->tau>0, c>=exp(-beta m Delta_G)/2, so b_a c->infinity when beta(a)<=alpha log(a0/a)+O(1) with alpha*m*Delta_G<1 (or directly b_a exp(-beta m Delta_G)->infinity). Then the local residual physical-time compression norm tends to zero, uniformly in finite spatial volume. In conventional fundamental SU(2) Wilson normalization beta=4/g², Delta_G=2, AF coefficient b0=11 C_A/(48 pi²) gives beta(a)~8 b0 log(a0/a), 2*8 b0=22/(3 pi²)<1. Thus IF that actual running schedule is established, the single omitted boundary link residual has vanishing positive-time compression for every fixed physical tau. This is a real source estimate conditional on the required bare-coupling schedule, not a proof of AF running, physical mass gap, or local continuum existence. Do not apply to every G or a growing block without checking m Delta_G and actual normalization. For SU(2) two-link worst-case exponent already exceeds 1. Gauge-invariant observables can depend on one omitted link through their surrounding original plaquette; this is not a gauge-dependent link mode counted as a physical excitation.

### 10.3 Whole hyperfabric residual: exact remaining collective source payment

For a family of native local readouts R_i with coefficients c_i from (10.1) and nonnegative weights omega_i summing to at most one, define L=sum omega_i c_i Q_i on the same physical stationary Hilbert space. Then I-P>=L by convex combination, so (10.2) applies to the entire collection, without assuming the Q_i commute. If these readouts retain the selected physical coarse algebra and one proves L>=ell_a Q_full, (10.2) gives kappa_b>= b ell_a/[1+(b-1)ell_a] for the COMPLETE residual. It suffices that liminf b ell_a>0; if b ell_a->infinity the compression tends to zero. The actual needed payment is a quantitative collective comparison on the actual conditional law, not merely individual conditional positivity. Uniform random-scan weights over O(a^-3) links can destroy the gain; overlapping physical fibres can have nearly parallel invariant modes. No claim of a uniform collective ell_a. Existing §27 holed-fibre covariance and §30 integrated density-history estimates for bounded smooth marks cannot automatically control the complete residual algebra or this frame lower bound. Need physical block conditional Poincare/approximate tensorization or a stronger directly collective comparison, with short/mixed/new coarse exceptional activities included. A genuine nonlocal slow mode can be almost insensitive to each microscopic coordinate; the retained Schur margin in §8 is independent and remains open. Alternatively use the already selected dense-test physical decay route. No new endpoint or auxiliary time generator.

### 10.4 Implementation and attribution

Existing BalabanP33EffectiveSchurGapStepExact extended with denominator-cleared scalar recurrence proof source, no new real-analysis authority. Exact local regression scripts/check_ym_physical_local_slab_amplification.py uses the original finite Q8 temporal-only four-edge cycle convolution donor, a noncommuting conditional readout, actual ratio and PSD tests, and scalar recurrence. Local 90s cap PASS 14968 counted exact assertions; script blob e3d6a98b58b71001a6238735650399f3816336bd. Only finite comparator, not continuous-group integration or analytical/kernel validation. No CI. Credit original Wilson, Lüscher, standard Birkhoff/Hilbert metric TV comparison, conditional maximal correlation, Loewner order/inverse monotonicity and Bernoulli inequality; Itakura original conditional-overlap/pair-variance work separately attributed by existing source owner, no new external code copied. Johl Brown native hyperfabric research direction; DASHI original source geometry and agent-assisted specific composition; JMD/meta-introspector source artefacts/prompts/diagrams and mathematical contributions remain separately credited per DistributedEpistemicFabricSourceAtlasExact. No new JMD source claim. Both Clay flags false; A/B/C open.


## 11. Collective native residual via actual temporal likelihood factorisation (2026-12-05)

Entry 6955474c; checked #1536 02b07804, #1444 8b007a54, #1291 e637a9a2, #1573 6ea8bb49 metadata, current master base c67d5d0e. Reopened §2/9/10, BalabanFourDimensionalLDLTensorization and BalabanClayGate4BlockAveragingResidualSummabilityExact: their physical variance/fibre and energy identifications remain conditional, and a flat LDL estimate is not the required bound on the stationary nonlinear boundary law. The purpose is to avoid the uniform random-scan 1/number-of-links loss of §10.3, not to claim an all-volume Gibbs tensorization theorem.

### 11.1 Original temporal gauge integration exposes a product likelihood, NOT a product law

For gauge-invariant physical f, change variables y_e -> g_v y_e g_w^-1 in the original §2 Haar temporal integral, with the appropriate gauge convention: s(x_e (g_v y_e g_w^-1)^-1) is the original temporal plaquette deficit. Both h(y), M(y) and f(y) are invariant. Thus the physical P acts on these f by the unprojected conditional channel with density
    p_x(dy) = u(y) prod_e k(x_e,y_e) dm(y)/Z(x),
    u=h M,  k(v,w)=exp[-beta s(v w^-1)],
    Z(x)=int u(y) prod_e k(x_e,y_e) dm(y).
The original stationary pi is proportional to u(x)Z(x) dm(x) (from the actual ground-state equation). The unprojected channel is reversible and positive in L2(pi), agrees on the gauge-invariant sector with the physical P, and may be used for conditional estimates there. No claim that u, pi or p_x factorises. In particular, changing x only inside a link block B changes the likelihood by a function of y_B and a normalization scalar. For a native retained readout R_B containing the exterior x_{B^c}, the conditional Markov relation X -> Y_B -> Y given R_B is exact, even if R_B additionally specifies the target coarse observable or constraints on x_B. The conditional expectation g_B(Y_B,R_B)=E[f(Y)|Y_B,R_B] equals E[f(Y)|Y_B,X] almost everywhere, by the displayed density. This is the actual same-source sufficiency weld; do not identify the classical chart reopen operation with conditioning.

### 11.2 No link-count factor in the collective comparison

Choose one target retained readout R and local R_i refining R and retaining the exterior of B_i, on the same pi. Write Q=I-E_pi[.|R], Q_i=I-E_pi[.|R_i]. Let q_i=tanh(beta |B_i| Delta_G/2), d_i=q_i²/(1-q_i²); §10.1's rectangular ratio and conditional maximal correlation apply to the conditional channel given R_i. Apply that bound to g_i(Y_Bi,R_i), not to the entire f(Y). The conditional variance decomposition gives
    ||Q_i P f||² <= q_i² E Var(g_i|R_i),
    E Var(g_i|R_i)=E Var(g_i|X)+||Q_i P f||².
Consequently
    ||Q_i P f||² <= d_i E_pi ||U_i^x f||²_{p_x},             (11.1)
where U_i^x is the orthogonal projection onto centered functions of Y_Bi under the actual p_x: U_i^x f=E_{p_x}[f|Y_Bi]-E_{p_x} f. In particular this charges only the information in the corresponding local output, not the entire output variance for each i.

Two geometric inputs suffice, on the complete L2 spaces (or on a dense family with bounded-form extension):
    ||Q v||² <= A sum_i ||Q_i v||²       (stationary input residual approximate tensorization),
    sum_i ||U_i^x f||² <= B ||f-E_{p_x} f||²   (output local Bessel/frame upper bound a.e. x).
The first need only be proved for physical v; the second may be restricted to physical f or proved on all L2(p_x). For d=max_i d_i, sum (11.1) and obtain
    ||Q P f||² <= H (||f||²-||P f||²), H=A B d.
No 1/number-of-links weight occurs. Now put e=f-Pf, n²=||f||²-||Pf||²>=0. Since ||e||²+n²=2<f,(I-P)f> and Q is a contraction,
    ||Q f|| <= ||e||+sqrt(H) n.
Cauchy-Schwarz of the two real terms yields the FULL form estimate, not just a residual compression:
    I-P >= [1/(2(1+H))] Q.                                (11.2)
For r=Qr, also |<r,Pr>|² <= ||r||²||QPr||², hence the sharper residual compression bound <r,Pr>/||r||² <= sqrt(H/(1+H)) for nonzero r. The full inequality (11.2) is the input required by §10.2, with no commutation of Q and P.

At b_a a->tau, the previous operator-monotone amplification now gives
    I-P^b >= b/[2(1+H)+b-1] Q.
The actual remaining collective source condition is H_a=O(a^-1) for a uniformly positive floor, or H_a=o(a^-1) for floor tending to one. For SU(2), fundamental conventional beta(a)~8 b0 log(a0/a), single-link d=sinh²(beta Delta_G/2)=a^[-22/(3 pi²)+o(1)]. Thus A_a B_a=O(a^-epsilon) with epsilon<1-22/(3 pi²) suffices for the latter, IF the actual running and single-link residual coverage are proved. For blocks of size m the crude exponent is multiplied by m; do not apply the one-link rate to larger native fibres, in particular selected noncommuting pairs with fixed product. A weighted version replaces d by the actual weighted frame/tensorization budget; no improved block exponent asserted.

### 11.3 Precise output geometry and remaining source obstruction

For centered local output spaces, let c_ij(x)=||U_i^x U_j^x|| for i!=j (maximal correlation, not merely covariance of selected smooth marks). If a symmetric nonnegative matrix with diagonal 1 and off-diagonal upper bounds c_ij has operator norm <=B, then the frame inequality follows: the synthesis map (v_i)->sum_i v_i for v_i in range U_i^x has squared norm <=B by pairwise Cauchy-Schwarz, and its adjoint is the analysis map f->(U_i^x f). A sufficient bound is a uniform row sum, or the existing weighted Schur test. Disjoint blocks on a product conditional law give B=1; identical overlapping coordinates can give a growing B. This is not a claim that the actual weak-coupling p_x is product or has this bound. Need complete L2 conditional correlations, not the existing annealed Lp estimates for fixed smooth local marks. The input A must be a genuine conditional variance tensorization relative to R, with local moves generating the full fibre; if Q_i all annihilate a nonzero r=Qr, no finite A exists. Selected fixed-product pairs and spectators require the actual native group-valued residual moves. Keeping more coarse information can make this easier, but retained memory margin §8 then must control the additional information. Coarse scale selection and source dynamics stay coupled, not independent optimisations.

Re-use §27 actual holed-fibre and shared-retained replica estimates, §30–31 actual normalized density/score transport, and existing original all-group moment and native averaged geometry for these bounds. Need posterior boundary weight u=hM (includes the actual half-cylinder) in p_x; bare Wilson four-dimensional Hessian, spatial product assumptions, or auxiliary heat-bath speed cannot substitute. A and B are separate conditional geometry bounds, and neither is proved uniformly here. Full retained Schur margin still independent. Actual source R03–04, R02/R05/R06, A/C remain open. This is a concrete collective reduction without the link-count loss, not a completed collective source inequality with actual uniform constants.

### 11.4 Verification and ownership

Existing BalabanP33EffectiveSchurGapStepExact receives scalar sum-of-squares identity for (11.2), no analytic authority added. Exact local regression scripts/check_ym_collective_temporal_channel.py, timeout 90s, PASS 908 counted exact checks, Git blob 95a2b15480c40ab36152cc833eb2b531e808e7e3. Four finite two-coordinate product temporal-factor comparators with nonproduct stationary/output weights, exact detailed balance, PSD, conditional projection and variance comparisons, full form and amplified bounds. These are not actual continuous compact-group Wilson spatial dynamics or uniform estimates. No kernel or CI. Attribution: original Wilson/Lüscher, standard maximal correlation/strong data processing, variance factorization and Hilbert frame/Schur geometry retain prior art; see e.g. Optimal Mixing of Glauber Dynamics: Entropy Factorization via High-Dimensional Expansion, DOI 10.1137/21M1443340 (finite spin precedent, not theorem authority for this continuous gauge system). Existing Itakura and Eriksson source boundaries retained. Johl Brown native hyperfabric direction and existing DASHI source owners retain attribution; new agent-assisted specific collective physical transfer composition is DASHI, JMD/meta-introspector prompts/diagrams/source artefacts and mathematics separately credited according to DistributedEpistemicFabricSourceAtlasExact; no new JMD import or priority claim. Both Clay flags false; A/B/C open.


## 12. Original stationary Wilson bridge: collective parallel colour form without volume loss (2026-12-05)

Use the actual stationary ground-state normalized P of §2, not a heat-bath generator substituted for physical evolution. Reuse the native conditional-form and amplification owners of §§7–10. Complementary to the concurrent §11 conditional likelihood/frame route (which retains the sharper one-neighbour local rate), the new collective form is a true lower bound for the physical transfer on the original law; the remaining comparison to the full native residual must be established.

Take the actual stationary triple of consecutive boundaries (Y,X,Z), including both sets of temporal links g_-,g_+ in the original integrands. Its probability density relative to their product Haar is
    lambda0^(-2) h(Y) h(Z) M(Y) M(X)^2 M(Z)
      prod_e exp[-beta s(Y_e g_-w X_e^-1 g_-v^-1)]
             exp[-beta s(X_e g_+w Z_e^-1 g_+v^-1)].
Indeed the middle h factors cancel from the stationary two-transition joint law; integrating temporal variables gives the exact original triple. No bound or approximation on h is required. Conditional on Y,Z,g_-,g_+, the middle slice X therefore has the actual 3D spatial Wilson density with two temporal one-link fields, not an unknown ground-state action.

Colour the positive spatial links of X so no spatial plaquette contains two links of one colour. Each spatial link is in at most four spatial plaquettes, each containing at most three other links; greedy colouring needs at most 13 colours on the finite periodic graph (admitted side>=4). Use all links, including spectators. For a colour I, condition additionally on X outside I. Every remaining spatial or temporal plaquette depends on at most one variable link. The actual middle conditional law factors as a product of compact one-link Haar densities with their ORIGINAL staples and both temporal fields. All factors are strictly positive at finite beta. This conditional product is exact, without small-field restriction or independent boundary prior.

Let J_I f=E[f(X)|Y,Z,g_-,g_+,X_(I^c)] in the actual extended triple law, for f in L2(pi). It is a contraction from the original boundary Hilbert space to the indicated bridge conditional space. Define K_I=J_I* J_I on the original boundary Hilbert space. K_I is positive self-adjoint Markov (actual resample-middle-colour conditional bridge and then forget bridge), preserves constants; not the physical transfer and not an independent system. On gauge-invariant functions it preserves gauge invariance by covariance of link/staple conditionals and the original site Haar. For every real or complex f,
    <f,(I-K_I)f> = E Var(f(X)|Y,Z,g_-,g_+,X_(I^c))
       <= E Var(f(X)|Y)
       = <f,(I-P²)f> <= 2 <f,(I-P)f>.
The first inequality is total conditional variance with the enlarged sigma field. Thus with s<=13 colours,
    I-P >= L_bridge := (1/(2s)) sum_I (I-K_I).                         (12.1)
No coefficient proportional to the total number of links. This is an actual simultaneous parallel-colour comparison, not the volume-weighted individual comparison of §10.3. Physical-time amplification from §10.2 applies directly to this positive form, without commutation.

On a fixed conditioned bridge colour, the one-link averaging projections E_e commute by the actual product factorization. For arbitrary L2 test f in the product, write the exact orthogonal ANOVA expansion f=sum_(A subset I) f_A with f_A obtained by applying (I-E_e) for e in A and E_e for e outside A. Then the parallel variance is sum_(A nonempty)||f_A||²; the sum of individual one-link variances is sum_A |A| ||f_A||². This explains precisely why one cannot bound the latter by a universal multiple of the parallel variance for arbitrary complete residual functions. On a subspace of functions with ANOVA degree<=d the sum is <=d times parallel variance. The full parallel variance itself does not discard higher-degree modes; do not require the degree restriction in (11.1). All statements are conditional on the same bridge variables and hence integrate exactly.

For the selected native physical coarse projection E0 on the original stationary boundary, the remaining B collective source comparison can now be sought in the actual form sum_I (I-K_I) >= 2s ell_a (I-E0) with liminf b_a ell_a>0. Unlike a volume-normalized random single-link scan, the weights of the actual simultaneous colours are fixed. To derive such a comparison must control the dependence on both latent time boundaries, the native retained readout and regular/exceptional geometry of the middle slice. Product factorization after conditioning does NOT prove a gap for the marginal pi, or a full residual lower bound. Conditioning additionally on an arbitrary native nonlinear coarse readout can destroy the colour product structure; no such assumption here. The retained Schur margin or direct dense-test decay remains independently open. The complete physical same-H source and clock stay unchanged.

The useful link to the UV estimate is that local middle-slice factors and source scores are literal Wilson staples with the same full original joint law. The exact first nonlinear averaged chart and §32 posterior sparse labels/conditional covariance can be used for the bridge comparison only after proving the requisite conditional estimates on this actual two-sided law; do not infer them merely from the original annealed Lp result. This provides a concrete volume-free form to estimate rather than another endpoint compiler. Attribution: original Wilson transfer and Lüscher, conditional variance, product ANOVA/Hoeffding decomposition and standard graph colouring; DASHI native geometry and original source owners retained, JMD/meta-introspector provenance distinct. Ordinary source proof, no new physical gap, no kernel or CI. All A/B/C remain open.


## 13. Actual stationary native fibre curvature and differential temporal response (2026-12-05)

Entry bfaff5c6. Reopened §11 likelihood, concurrent §12 original two-sided parallel-colour bridge, the nonlinear averaged repair §10 and all-depth §32, original R445/F19 fixed-coarse fibre source, and existing BalabanFourDimensionalLDLTensorization / BlockAveragingResidualSummability owners. Do not duplicate the parallel bridge, substitute a heat-bath gap, or treat selected smooth marked clustering as an L2 maximal-correlation theorem. This alternative to §11 uses the actual temporal score and a scalar fibre elliptic estimate, bypassing the full local-output Bessel bound. All estimates below are for the same physical stationary Wilson source, not a new stochastic time.

### 13.1 Stationary conditional action: exact missing-curvature identity

In the gauge-invariant sector use the unprojected channel of §11, with k(x,y)=exp[-beta sum_e s(x_e y_e^-1)], Z(x)=int h(y) M(y) k(x,y) dm(y), h(x)=M(x)Z(x)/lambda0. Thus pi=h² dm, not an independently chosen boundary action. For a genuine native product fibre chart x=Psi(w,r), inverse Haar Jacobian J(w,r)>0, condition on the retained w. With respect to product Haar on r the stationary potential up to w-dependent constants is
    V_w(r)=beta S_sp(Psi(w,r))-2 log Z(Psi(w,r))-log J(w,r).
Use the product bi-invariant metric (q_rho=-Re tr(d rho(A)d rho(B))/dim rho on each compact simple group), with covariant derivatives along the actual fibre; alternatively a specified Riemannian product chart with the reference-volume Jacobian included. No change of the physical coarse observable by replacing its chart with an unrelated one.

For fixed x and native residual direction v, define the real temporal score L_v(y)=D_v log k(Psi(w,r),y). Define the positive covariance tensor Sigma_x(v,v')=Cov_{p_x}(L_v,L_v'). Smoothness and differentiation at each finite compact cutoff follow from the actual smooth positive kernel/ground-state equation; the derivatives of h(y) are not needed in these x derivatives. For any actual f(Y) in L2(pi), the original physical Pf has smooth derivatives by the compact finite-cutoff kernel and positive h; the same conditional score identity extends from bounded marks:
    D_v Pf(x)=Cov_{p_x}(f,L_v).
The stationary fibre Hessian is exactly
    Hess V_w = C_w - 2 Sigma_x,
    C_w = beta Hess(S_sp o Psi) - 2 E_{p_x} Hess(log k o Psi) - Hess log J.       (13.1)
This is the actual direct-versus-hidden curvature identity (standard log-integral/conditional score or missing-information identity). It includes the ground state exactly; no pointwise assumption that the physical generated action is convex. Covariance positivity implies Hess V_w <= C_w, not the reverse. If one has a genuine lower Hessian bound on a regular domain it also controls Sigma there. Smooth f here means Pf, not a restriction of the test domain to smooth output f.

### 13.2 Actual all-group direct form bound on original spatial native pairs

Take the spatial boundary at even periodic side >=4. Use the spatial restriction of the original even-origin disjoint axial two-link pair chart: each W=U0 U1, V=U1, U0=W V^-1, plus EVERY remaining spatial spectator. No temporal links are spuriously included among boundary variables. This is an actual compact product fibre over the thin W; J=1 by Haar translation/inversion. On each fibre geodesic, a spectator velocity appears once and a pair velocity twice in the original links. Both occurrences are unitary left/right translations of the same speed (Ad invariance); reversed links preserve speed. Thus for original link velocities A_e,
    sum_e ||A_e||_rho² <= 2 ||v||².
For a spatial plaquette trace, two derivatives along this geodesic produce four diagonal and all ordered cross terms of the four link generators (with inverses/signs where appropriate). By unitary invariance of normalized Hilbert-Schmidt norm and trace Cauchy-Schwarz, each term is bounded by the product of the corresponding generator norms. Therefore
    |D_v² s(U_p)| <= (sum_(e in p) ||A_e||_rho)² <= 4 sum_(e in p)||A_e||_rho².
Each original positive spatial link is in exactly four spatial plaquettes in 3D. Each temporal likelihood factor has only one input link and satisfies |D_v² log k_e|<=beta||A_e||², uniformly in y. Consequently the original stationary direct form obeys the literal, volume-independent bound
    |C_w(v,v)| <= (16+2) beta sum_e||A_e||_rho² <= 36 beta ||v||².             (13.2)
For the raw full product coordinates the bound is 18 beta instead. This holds for every actual faithful unitary representation with its own q_rho metric and every boundary field, not just near the identity, and uses the complete interacting ground-state channel through (13.1). It does not prove uniform convexity of V_w. Thin holonomy has the existing all-depth physical information-collapse obstruction; no use of this thin target as sufficient continuum readout is allowed.

For a genuine local averaged boundary chart, the identical (13.1) applies, and a cutoff/volume-independent upper norm C_w<=C_G(1+beta)I follows IF the inverse-chart first/second derivative stencils have bounded incidence, uniform local derivative bounds, and the log-Jacobian Hessian has bounded row norm (sum fixed-stencil quadratic estimates). The 4D averaged chart §10 has fixed single-step local bounds but cannot be identified with the spatial-only physical boundary readout without the actual support/chart attachment. Multiple-scale inverse bounds and boundary-compatible averaged map remain to be supplied; no depth-uniform 36 or C_G claim for those maps.

### 13.3 Exact integrated Fisher estimate on the full original fixed-W conditional law

Take a constant left-invariant velocity on the actual product group fibre. Its directional derivative D has zero divergence for product Haar and its flow is a geodesic. Integration by parts against exp(-V_w) gives for real smooth phi
    E_w[phi² D² V_w]
      = E_w[phi²(D V_w)² - 2 phi(D phi)D V_w]
      >= -E_w[(D phi)²].
Combine (13.1)-(13.2):
    E_w[phi² Sigma_x(v,v)] <= 18 beta ||v||² E_w phi² + (1/2) E_w[(D phi)²]. (13.3)
This is an actual localized, weighted quadratic-form estimate, valid at every fixed thin W and independent of volume. In particular phi=1 gives E_w Sigma_x <=18 beta I as a matrix inequality (constant directions identified by the left-invariant frame). It improves the crude beta² score-variance scaling in integrated fixed directions and does not require positivity of the stationary Hessian or pointwise ground-state derivative control. For a general Haar product fibre with bounded direct form C_w<=C I replace 18 beta by C/2. No interchange of expectation and operator norm, or multiplying the unweighted integrated estimate by a correlated arbitrary noise/test amplitude. Vector fields of variable direction require their own derivative/connection terms. Rare-event smallness in the original law alone does not bound an L2 operator tested on functions concentrated on those events.

### 13.4 Reverse solve the collective physical gap through the fibre Poisson form

At fixed w let L_w=Delta_r - grad V_w dot grad be the reversible elliptic operator on the actual compact product conditional law, with no identification of its time with physical time. It is only a device for solving the native residual form. Put v=Pf-E_w Pf, and solve -L_w g=v with E_w g=0. At each finite cutoff on the connected compact fibre the smooth strictly positive density supplies the usual finite elliptic solution; apply real/imaginary parts for complex tests. No uniform estimate follows merely from finite existence.

By weighted integration by parts and the actual derivative identity,
    ||v||_w² = E_w <grad g,grad Pf>
             = E_w Cov_{p_x}(f,L_(grad g)).
Use complex conjugation on grad g for the Hermitian version. Cauchy-Schwarz first on p_x then on E_w gives
    ||v||_w^4 <= E_w Var_{p_x}(f) * E_w Sigma_x(grad g,grad g).              (13.4)
This is a complete-L2 output estimate using only the temporal score tensor, not the operator norm of every local observable covariance block.

Use the integrated weighted Bochner identity on the actual compact fibre (no boundary):
    ||L_w g||_w² = E_w [||Hess g||_HS²+(Ric+Hess V_w)(grad g,grad g)].
By (13.1) it gives the exact identity
    2 E_w Sigma_x(grad g,grad g)
      = E_w [(C_w+Ric)(grad g,grad g)+||Hess g||_HS²] - ||v||_w².          (13.5)
Thus a sufficient actual fibre estimate is a scalar conditional Poincare constant lambda_a>0 and a conditional elliptic Hessian estimate K_a:
    ||grad g||_w² <= lambda_a^-1 ||v||_w²,
    E_w ||Hess g||_HS² <= K_a ||v||_w².
These need only be on the actual conditional Poisson solutions of v=QPf (or a proven larger dense class); they need not hold on all arbitrary vector fields. The first follows from the actual conditional Poincare lower rate lambda_a. For the product bi-invariant group metric Ric<=R_G I with R_G independent of number of factors. With (13.2) one obtains the sufficient positive upper budget
    H_a = (1/2)[(36 beta+R_G)/lambda_a + K_a],
or C replacing 36 beta on an admitted averaged physical fibre. Dropping the negative ||v||² in (13.5) is conservative. Divide (13.4) by ||v||² when nonzero, integrate w, and use actual stationary reversibility to obtain
    ||Q P f||² <= H_a (||f||²-||Pf||²).
Hence the previous §11.2 form and §10.2 amplification apply:
    I-P^b >= b Q/[2(1+H_a)+b-1].
If H_a=o(a^-1), ba->tau>0, the complete specified residual compression tends to zero. This bypasses exponential beta*m*Delta_G penalties and both A/B of §11: on an actual running beta=O(log(1/a)) schedule, even a fixed lambda_a bounded below and a polylogarithmic elliptic K_a suffice. More generally (beta+1)/lambda_a+K_a=o(a^-1). All groups share the structure; representation-dependent constants retained. This is a sufficient analytic cut, not a uniform lambda_a or K_a proof. If a globally valid curvature lower bound Hess V_w+Ric>=-k_a I is separately obtained, Bochner gives K_a<=1+k_a/lambda_a, but no such favorable global bound is asserted. Compact product geometry precludes globally strict positive Hess V_w for a nonconstant smooth potential; do not use Euclidean convex-chart Brascamp-Lieb globally. The direct stationary fibre Poincare and elliptic form, including capacity/transition control between regular and exceptional domains, now are the concrete mathematical payment. A low-probability exceptional region may still carry slow normalized test functions.

Connect to the actual existing §27 regular/holed-domain Hessian comparison and §32 score-square sparse labels, not just their annealed fixed-mark estimates. The needed extension concerns conditional Poincare and second derivatives of the actual stationary conditional Poisson problem, with all exceptional components, on the *informative* boundary-compatible native readout. The retained memory-corrected physical margin, actual nonlinear generated invariant and outer running, marked convergence and local C remain open. The alternative §12 collective parallel bridge may bypass this elliptic route; do not require both. No additional Clay endpoint, no new physical stochastic law.

### 13.5 Execution and attribution

Local 90-second-capped regression scripts/check_ym_native_temporal_fisher.py actually executed: 3776 exact integer quaternion tangent/pair/incidence checks PASS, git blob 9a9764d581366eba765376bb89fe91875c124506. Checks SU(2) trace derivatives at Q8 points, mixed left/right and inverse signs, genuine noncommutative fixed-product pair and original 3D spatial link incidence. The full continuous group and weighted Bochner proof are ordinary written analysis, not verified by the comparator; no continuous Haar integration, kernel or CI. Attribution: Wilson/Luscher physical transfer, standard Louis missing-information/log-integral identity (T.A. Louis 1982, J. Roy. Stat. Soc. B 44, 226-233), weighted Bochner identity and conditional elliptic/Poincare prior art, original DASHI native pair/averaged-fibre/score owners; Johl Brown native hyperfabric direction, agent-assisted specific source composition, and separately attributed JMD/meta-introspector work per DistributedEpistemicFabricSourceAtlasExact. No external code copied or novel priority/legal ownership adjudication. A/B/C open, both Clay flags false.
