# TG107 — coherent universal inhabitation, relative curl and truncated physical transport

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 b678a7bdaacce343489a1c9be95bb09717892373, preserving TG105 and TG106. User's Coherent Universal Inhabitation Principle motivates transporting a compatible physical section rather than a chart-dependent link realization. Read [TypedHyperfabricCore](../../DASHI/Reasoning/TypedHyperfabricCore.agda) (0511dffc291fc7c336e8b5a73433dc06b9167a5f), [TypedHyperfabricPantsGluingBridgeExact](../../DASHI/Reasoning/TypedHyperfabricPantsGluingBridgeExact.agda) (3b1698ad0ab8d9b48eff23d08b4da36cced6f223), [GlobalAmbiguityBoundary](../../DASHI/Sheaf/GlobalAmbiguityBoundary.agda) (f2d291983408b932189a3ce70c6e10d388d7280d), [P.91](YMClayTerminalGradientMidpointNestedSeparator20261207.md), [TG104](YMClayP408CoupledDetailClock20261213.md), [TG105](YMClayP408SeparatorTransport20261213.md), [TG106](YMClayP408PerronFlux20261213.md), and SourceAttributionPolicy. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; SU2 heat bath Creutz, Phys. Rev. D 21 (1980) 2308, inherited. Sheaf hypergraph stalk/restriction donor Duta, Cassara, Silvestri, Lio, Sheaf Hypergraph Networks, arXiv:2309.17116 (DOI 10.48550/arXiv.2309.17116), as scoped by the actual core. Standard inverse limits/global sections, Hodge decomposition, Dirichlet difference Laplacian, orthogonal projection, Moore–Penrose inverse and conditional Cauchy–Schwarz remain classical. New DASHI deductions are the fixed-base-wall correction, explicit scale estimate, nonlinear relative comparison, and truncated physical transport receiver below. No external gap or analytic donor acceptance asserted.

## CU1. Formal coherence is not receipt equality or observability

The new [CoherentUniversalInhabitation](../../DASHI/Reasoning/CoherentUniversalInhabitation.agda) source uses the actual GlobalSection and its vertex/edge data. Contexts form a category; a family of fabrics has contravariant restriction of global sections, identity/composition up to pointwise section CONTENT agreement, and preservation of that agreement. The coherent inhabitant is a choice of section for every context compatible along all admitted arrows. This is the global-section/inverse-limit construction in the indicated setoids: section receipts and compatibility proof terms are not extra physical coordinates. It is not a proof that any specified family is inhabited. The finite flip-cycle example proves that three inhabited Boolean fibres with bijective interfaces can fail to have a coherent family. Distinct sections can have equal observations; no equality of section contents from an arbitrary noninjective readout. The current pants gluing owner certifies a seam, not an automatic change of topology. Universality here is indexed by the specified context system; it is not necessity in every model or algorithmic acquisition.

For YM, use this distinction in the physical gauge quotient. A compatible curvature section does not determine every raw link representation; flat global holonomies can carry physical data. On a contractible box with the actual fixed boundary below we can identify the flat *linear relative* kernel. Do not infer that the complete periodic or nonlinear carrier has no nontrivial flat sectors.

## CU2. Growing-cell estimate with the actual P.91 base wall

Use a rectangular cubical box in d>=2 dimensions, integer side lengths L_i>=2, L=max_i L_i, including its closed boundary. Take all forward oriented links and elementary plaquettes inside. C is the signed plaquette-link curl. The free vector space V consists of cochains supported on edges with strictly interior base (the actual base-coordinate wall fixes ALL outgoing links based on a boundary). A side length one yields empty V. For a periodic spatial P.91 cell unwrap its own seam; this proof does not cover a cell wrapping an entire torus without cut walls. A temporal slab is a box with its lower/upper ends fixed including the base-wall outgoing convention. In TG105 one may extend also the fine central planes throughout the slab, conditioning on the resulting augmented wall; then the remaining cells have exactly this inventory. Additional arbitrary frozen interior coordinates not of that form are not silently included. Any added hidden wall central-coordinate cost is retained in ST2.

Let V_rel be the larger relative one-cochain space with zero tangential links on boundary faces (normal edges entering/leaving the box permitted). Let D be the vertex-gradient map of potentials zero on all boundary vertices. For w in V, ordinary relative Coulomb projection writes w=u+D phi with D* u=0. The projection exists in finite dimensions; phi may be chosen uniquely since D is injective on these potentials. C D=0 exactly. In component i the relative cochain tensor factors are the L_i interval edges in axis i and L_j-1 interior vertices along each other axis j. Write D_j for the one-dimensional difference of an interior vector extended by zero endpoints. The relative Hodge Laplacian C*C+D D* on V_rel has no cross-component blocks: mixed signed incidence terms cancel. Its component i is the sum of D_i D_i* (edge axis, Neumann) and D_j* D_j on every other axis (Dirichlet). This follows directly by expanding the tensor differential and using opposite incidence signs. The positive Dirichlet eigenvalues are 4 sin²(k pi/(2L_j)), k=1,...,L_j-1, from the sine eigenvectors. Hence

    ||u||² <= L²/[4(d-1)] ||Cw||².                            (CU2a)

The first Dirichlet eigenvalue is >=4/L_j² by sin x>=2x/pi on [0,pi/2]. The edge-axis term is nonnegative. No gap of the physical transfer is being used.

Now correct the extra inward spokes that P.91 fixes. Every edge of V_rel outside V is a normal inward link based on a lower boundary face with its other coordinates interior. Let A be the set of their interior endpoints. On each fixed spoke, w=0 and Dphi=-u, so phi at its interior endpoint equals -u on that spoke. For each anchored vertex select one incident spoke; selected edges are distinct, giving sum_A |phi|² <= ||u||². Let theta equal phi on A and zero at the other interior vertices and on the boundary. Since ||Dtheta||² <=4d ||theta||² by bounded graph degree,

    w'=w-D(phi-theta)=u+Dtheta,
    w' in V, Cw'=Cw,
    ||w'|| <= (1+2 sqrt(d)) ||u||.

The admissible gradient subspace G_adm = D of potentials vanishing on the boundary and A. Its elements preserve every fixed link, including inward spokes. phi-theta is such a potential. Consequently, with K_d=(1+2 sqrt(d))/(2 sqrt(d-1)),

    dist(w,G_adm) <= K_d L ||Cw||;    ker(C|V)=G_adm.          (CU2)

Equality of kernels follows from the bound and closedness of the finite-dimensional gradient subspace, together with CD=0. In d=4, K_4=5/sqrt(12). These are Euclidean Lie algebra cochains componentwise. The estimate is uniform in the number of links at a given L, with explicit linear diameter scaling. It is not an assertion of a diameter-independent physical coercivity constant.

## CU3. Coherent harmonic lift and additive curvature ledger

For actual fixed boundary difference ell (supported on fixed edges) and free V, let Pi be orthogonal projection on CV. Let h=ell-(C|V)^dagger Pi C ell, the minimum-norm free return added to ell. Pseudoinversion here means inversion on V orthogonal to its kernel; no singular mode dropped without identifying it. Then

    Ch=(I-Pi)C ell,   C*Ch annihilates V,
    ||h||² <= ||ell||² + (K_d L)² ||Pi C ell||².                (CU3)

The last inequality uses CU2 and orthogonal fixed/free supports. If the admissible free spaces V_0⊂...⊂V_n are nested within a common original incidence inventory, then their curvature ranges are nested. Define Pi_j, c_j=(I-Pi_j)C ell and e_j=(Pi_(j+1)-Pi_j)C ell. The mutually orthogonal e_j give

    ||c_0||²=||c_n||²+sum_j ||e_j||².                         (CU4)

This is exact even for singular curl before gauge choice. For a minimizer at the coarser boundary, restrict its actual values to every fine wall. Conditional fine minimization with THOSE values reproduces its curvature: varying an interior fine field is an admissible coarse variation, and the minimized norm is unique in curvature space. Representatives may differ by admitted gradients. At a fixed fine wall with other values one has a different constrained minimization. Equivalently iterated minimization over interior then newly released walls equals joint minimization. This is the precise compatibility/gluing statement, not equality of separately solved arbitrary boundary instances. In the flat Gaussian reference on V orthogonal to the kernel, a conditional law proportional to exp(-beta ||C(ell+w)||²/2) is the harmonic mean plus the same centered Gaussian with precision beta(C|V)*C|V. For two boundaries the common fluctuation couples the exact Gaussian marginals with deterministic harmonic difference. This is a reference diagnostic only, not a Gaussian replacement of the Wilson completion.

## CU4. Nonlinear SU2 relative comparison in a common actual gauge chart

For a literal rectangular cell, allow independent vertex gauges at vertices not on or anchored to the fixed wall; take identity at every other vertex. This compact product subgroup preserves every fixed link, for arbitrary fixed boundary values. Given each actual cell configuration, choose a minimizer over this subgroup of the sum of squared geodesic distances of links from 1. Such minimizers exist by compactness (a measurable minimizing selection may be chosen on these compact finite-dimensional carriers). No uniqueness or smallness is asserted. At any link incident on a movable vertex a minimizer cannot be at the SU2 antipode -1: varying that vertex nontrivially decreases the squared distance of every antipodal incident link to first order in absolute displacement; the sign of the variation can make the sum of smooth derivatives of the other links nonpositive. This contradicts minimality. At the remaining fixed links no such derivative is needed. In a regular chart write the selected representatives exp(v_e), exp(v'_e), with all link log norms <=delta. Bi-invariance of squared geodesic distance implies its exact derivative under left/right multiplication is twice the inner product of the log with the signed vertex velocity. Thus the stationary conditions are D_adm* v=D_adm* v'=0, where D_adm uses the potentials in CU2. This is an actual nonlinear gauge-selection justification of the linear divergence constraint. Regularity of the selected representatives on large cells is NOT established. Gauge fixes are used to estimate the overlap of the original sampled configurations, not to change their conditional marginal law. Independent gauge transformations of the central endpoints leave the gauge-integrated physical past likelihood invariant; common wall gauges agree by identity. The actual one-sided P.88 comparison can therefore use these admissible alignments. If an original coupling includes fine central links fixed at additional places, use the augmented full fine wall of CU2 or prove a corresponding relative estimate for that inventory.

Define F(v)_p=Im of the oriented quaternion plaquette product (in the selected common coordinate frame), and d=v-v'. The derivative of exp in the quaternion algebra is the integral exp((1-t)v) dv exp(t v), 0<=t<=1. Since multiplication by unit quaternions is an isometry, its norm is <=|dv| and its difference from dv <=|v| |dv|. Along the line of log fields between v and v', every link log remains in the delta ball. In a four-factor plaquette product, the derivative of the factor for e differs from the signed imaginary tangent by at most 4 delta |d_e|, including the other three factors. Summing and using the maximum six incident plaquettes per link gives the explicit full-cell error

    F(v)-F(v')=Cd+R,   ||R||_2 <= C0 delta ||d||_2,
    C0=4 sqrt(4*6)=8 sqrt(6).                                (CU5)

This is actual noncommutative plaquette multiplication, not an independent-edge influence bound. No factor proportional to cell volume enters C0. The curvature vectors refer to the aligned representatives, not independently gauge-invariant individual imaginary components. On a periodic global domain one must still retain relative holonomies and other physical kernel directions.

Let ell be d on fixed links extended by zero elsewhere; take h as CU3. Then d-h is in V and perpendicular to G_adm, so Pi Cd=C(d-h). Applying CU2 and CU5, with k=K_4 L,

    ||d-h|| <= k ( ||Pi(F(v)-F(v'))|| + C0 delta ||d|| ).
    ||d|| <= (||h||+k ||Pi(F(v)-F(v'))||)/(1-k C0 delta)       (CU6)

provided k C0 delta<1. No sweep rate or unknown finite-cell norm-equivalence constant is used. For example delta<=1/(2k C0) yields a factor at most 2. The regular log condition is explicit and shrinks as 1/L; it does NOT hold merely from beta growing logarithmically on physical-size cells. Ordinary quaternion exp is 1-Lipschitz for imaginary vectors in chord norm by the same derivative formula. For N_i hidden central links in this cell, D_i<=sqrt(N_i)||d||. In the actual TG105 exact-marginal coupling on the regular event, CU6 may be inserted in ST2 or CD5 in place of the old arbitrary C_cell and sweep-contraction estimate. The actual required weighted bounds on the coherent curvature difference, boundary lift and central chord projection are still unpaid. This is a quantitative growing-cell relative chart theorem, not the desired uniform Wilson cost. One may work scale-locally using the same signed energy CU4; it does not allow ignoring large-scale nonlinear curvature or replacing a harmonic extension by zero.

## CU5. Remove the exceptional inverse-overlap exponential, not the exceptional physical norm

Use the actual stationary CD2 setup with microscopic loss V_f=<f,A1 f>, nested detail Q_j and retained conditional completion coupling J_j. It may include auxiliary full histories and repair noise as in ST1; its two central slice marginals and retained conditional marginals remain exact. Let G_j be ANY measurable admitted good pair event (e.g. regular aligned cells with acceptable harmonic response and wall coupling). Write Delta=f(x)-f(y) and let g_j(r,r')=E[Delta 1_G|r,r'], e_j(r,r')=E[Delta 1_(G^c)|r,r']. Here r,r' are conditionally independent fine retained draws sharing c as in CD3. Define

    M_j^G = ess sup_(r,r') E[1_G/s(x,y) | r,r'],
    E_j^bad = E_(r,r') |e_j(r,r')|².

By conditional weighted Cauchy–Schwarz and CD2,

    ||g_j||² <= M_j^G E_J[s |Delta|² 1_G] <= 4 M_j^G V_f.
    sqrt(2)||Q_j f|| = ||g_j+e_j||
       <= 2 sqrt(M_j^G V_f)+sqrt(E_j^bad).                    (CU7)

This pays no exponential inverse overlap on the bad branch. It does NOT delete the bad physical component. Summing via orthogonal Q_j and Minkowski over the levels yields, for Q=I-P_n,

    ||Q f|| <= sqrt(B_G V_f) + sqrt(E_bad/2),
    B_G=2 sum_j M_j^G, E_bad=sum_j E_j^bad.                    (CU8)

Full L² functions, same source, not a compression of A1. Since E_bad depends on f this is not an operator floor unless a suitable uniform form bound is proved.

For a bad event contained in the union of two marginal events with conditional probabilities p_j(r),p_j(r') (e.g. either of the finite stationary conditional repair trajectories exits its chart), the exact marginal laws give p_bad(r,r')<=p_j(r)+p_j(r'). Put a(r)=E[|f|²|r], p_c=E[p_j(r)|c]. Conditional Cauchy–Schwarz gives |e_j(r,r')|²<=2(p_j(r)+p_j(r'))(a(r)+a(r')). Using independent retained draws conditional on c, with no independence assumption on the completions,

    E_j^bad <= 4 E_pi [|f|² (p_j(R_j)+p_c(C_j))].            (CU9)

The bound includes BOTH fine and coarse posterior failure probabilities; it is not an unweighted rare-event assertion. For more general shared-wall mismatch events use E_j^bad directly or the analogous conditional p_bad(r,r') bound. If marginal bad probabilities differ between sides, use their sum or a symmetric envelope. This bypasses ST7's exp(2 beta N_i) multiplier entirely on exceptional trajectories at the price of an explicit witness-weighted norm.

For a normalized physical spectral vector with energies <=epsilon_a→0, V_f<=2a epsilon_a. If the actual regular budget B_G=O(a^-1) and E_bad=o(1), then ||(I-P_n)f||→0. If the actual retained compression P_n A_b P_n has a uniform positive floor gamma and b a stays bounded, then ||A_b^(1/2) f||→0 by the spectral bound but ||A_b^(1/2) P_n f||>=sqrt(gamma)||P_n f||→sqrt(gamma), contradicting ||A_b^(1/2)(P_n f-f)||≤||(I-P_n)f||→0. This is a witness-relative physical route, not an extra necessary Clay gate. Need the actual ordered-limit/same-H reconstruction and remaining ledgers. Uniform E_bad under arbitrary slow normalized physical witnesses is not implied by unweighted plaquette tails, and the regular budget is still open.

## Remaining actual physical work

The compatible local section framework now has a growing-cell relative curl estimate, explicit nonlinear chart comparison, exact multiscale curvature energy decomposition, and a source-weighted exceptional receiver avoiding the exponential diameter penalty. The unresolved producers are: regular-gauge/curvature transport on the actual growing P.91 hierarchy, with the complete moving wall posterior and boundary data; actual CU8–9 witness norm and regular cost; the terminal neutral physical margin or direct original P.408/BC5. TG106's signed three-slice contact, coherent structure factor and complementary marked sector remain distinct possible bypasses, not implied by CU2–9. Physical nontrivial holonomy, group extension, same-source A/C/B1/B3, continuum and independent/kernel acceptance unchanged. Both Clay flags false.

## Testing

Local [checker](../../scripts/check_ym_coherent_curvature.py), OPENBLAS_NUM_THREADS=1 timeout 90s, 10,805 exact rational/integer assertions and 72 numerical nonlinear SU2 controls PASS. Exact tensor Hodge blocks and curl-gradient identities, fixed-spoke corrections on six rectangular inventories including a genuine remaining gauge mode; nested four-dimensional curvature projectors, Gaussian affine reference, flip-cycle and finite stationary truncated-overlap witness bound. Quaternion comparisons on actual oriented cubical faces in common linear Coulomb log charts at three radii. Executed Git blob e9c536e72fd6d07e214e1794b983bbb5e77756a6. Local scale/seam visualization rendered and inspected; not physical measurements. Agda contextual carrier and Lean scalar source written, no kernel executable available; no CI, master mutation, full equilibrium Wilson integration, continuum proof or independent acceptance. No priority date inferred before this source implementation.

## TG108 — exceptional rows

DASHI deduction from CU7 and [CD2](YMClayP408CoupledDetailClock20261213.md).
Keep the actual coupling and conditional marginals. Let p(r,r′) be the
conditional probability of failure, λ_j the essential supremum over r
of the conditional row mean of (p(r,r′)+p(r′,r))/2 over r′ given c.
Let A_j = ‖f−P_j f‖², starting at A₀=0. For a single level write
D = E[Δ|r,r′] = m(r)−m(r′) and h = Cov(Δ,1_bad|r,r′). Then

    (1−p)D = g_j + h,       ‖D‖² = 2‖Q_j f‖².
    E p|D|² ≤ 4λ_j ‖Q_j f‖²,       ‖h‖² ≤ 4λ_j A_j.

For the first estimate subtract the same coarse mean from both m's and
bound the squared difference by twice the sum of squares. For the second
use |h|² ≤ p(1−p) Var(Δ|r,r′), then bound this variance by twice the
sum of the two within-label variances. Exact conditional marginals make
each variance a function of just one label. The symmetrized row mean
therefore suffices in both calculations.

Pair the first identity with D. Cauchy gives (1−2λ_j)‖D‖ ≤ ‖g_j+h‖.
For λ_j < 1/2 use CU7 and orthogonality to obtain

    A_(j+1) ≤ (1 + 4λ_j/(1−2λ_j)²) A_j + 4 M_j^G V_f/(1−2λ_j)².

Thus with λ_j ≤ λ* < 1/2 and L = 4/(1−2λ*)²,

    A_n ≤ L exp(L Σ_j λ_j) (Σ_j M_j^G) V_f.

This controls the whole discarded component if Σλ_j stays bounded and
ΣM_j^G = O(1/a) on a slow witness V_f = o(a). There is no independent
witness tail to pay under these row estimates. Individual pairs may fail
with probability one. At λ=1/2 two equally likely labels with every
cross pair bad and no within-label failure give g=h=0 while D can be
nonzero. This blocks a better threshold from row means alone. It does
not show such a cut occurs in Wilson transport. Unconditional rarity
does not establish the required row bounds. The actual growing wall
cost and terminal retained mode remain open.

[Exact finite checks](../../scripts/check_ym_separator_innovation.py)
include asymmetric risks, coarse offsets, a disconnected cut and
a collective mark invisible to all pair marginals. See the
[stationary spatial calculation](YMClayP408PerronFlux20261213.md#tg108--which-bare-plaquettes-lose-a-uniform-fraction).
