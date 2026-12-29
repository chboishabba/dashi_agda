# P.47 — signed mixed Ward frame for actual relative-staple curvature

7 December 2026. Johl Brown / DASHI research direction and source-specific synthesis, assisted derivation; distinct JMD, meta-introspector and reviewed donor provenance preserved. Entry #1557 71329b57506dc722507441a7c3c7fdee267e06e1. Both P.46 owners and all three P.45 owners retained. Reopened CenteredStapleWard, PhysicalBridgeDivergence, RelativeStapleHodge, original master F19 marked action Hessian tower (blob 58423ce719e0167adf35febd510a4e1b5038b613); live #1536 a6c7d9b1, #1444 ae7fc107, #1559 75f7d3f6, #1567 dfa4987d, #1579 2d9eaef1, #1582 c54f373a metadata checked. Targeted audit, not exhaustive transitive review. Classical Wilson/Lüscher/Bałaban, Haar Schwinger–Dyson and loop equations (e.g. Direct and indirect loop equations in lattice Yang-Mills theory, JHEP 04 (2026) 107, doi:10.1007/JHEP04(2026)107; arXiv:2608.05415), Casimir calculus, conditional duality credited separately. New source-specific payment is the literal opposite-pair stencil that gives an exactly diagonal mixed Ward receiver for arbitrary signed relative-staple coefficients. It does not establish connected spatial upper bounds or the strict infrared margin. P.47 tranche numbering does not replace the terminal spectral equation P.45.

## P.195 — geometric isolation of the two opposite parallel probes

Work in the actual original periodic lattice with spatial periods >=5 for the purely spatial construction and all periods >=5 for the full four-dimensional construction. Let d0 be the number of selected axes (3 or 4), m=2(d0-1), and for each positive original link e=(x,i) choose a transverse axis j=j(i) !=i, e.g. cyclic among these axes. Define the two probes
    p_-(e)=(x-e_j,i), p_+(e)=(x+e_j,i).
They are distinct and no original elementary plaquette contains both. Each occurs exactly once in the entire original exterior staple array of e, in distinct staples V_-,V_+. Among ALL relative-staple words of all selected stars there is exactly one word containing both probes: V_- V_+^-1 for star e (or its inverse). To prove it, for a star f with direction i, its parallel exterior links are f's parallel links translated by one signed transverse axis. For the two prescribed links, separated by 2e_j, the only common midpoint is x on periods >=5. For a star with direction k!=i, its exterior i-links are transverse legs of its staples. Their tails belong to x_f, x_f+e_k, x_f-e_i, x_f+e_k-e_i. Their separation along an axis distinct from i is at most one step, so cannot be 2e_j. This establishes exact uniqueness, not merely approximate diagonal dominance. The separate maps e->p_- and e->p_+ are bijective on each link-direction family. On period four the two midpoints alias, so the exact diagonal receiver must NOT be used there without modification. The ordinary P.46 nonnegative comparison remains an alternative where its own admission holds.

The original exterior paths carry both probe tails' relative orientation. Put U_-=U_i(x-e_j), U_+=U_i(x+e_j),
    T=U_j(x-e_j) U_j(x),
    R=U_j(x-e_j+e_i) U_j(x+e_i).
T connects the two tails, R their heads; both exclude the two probes. The selected relative word, up to cyclic trace, is W=U_-^-1 T U_+ R^-1, the boundary of the actual two-face rectangle. In particular ||rho(W)-I|| <= c_(P_-)+c_(P_+) by unitary telescoping of the corresponding literal plaquettes. Its conjugate at the minus tail is Wtilde=T U_+ R^-1 U_-^-1. No independent loop conjugacy classes substituted.

## P.196 — exact mixed Ward contact and diagonal receiver

Use the actual normalized left derivatives D_{l,v}=beta^-1/2 X_{l,v}, with v in an orthonormal Lie frame for the original normalized faithful unitary representation metric. Write F_l for the corresponding original normalized first action score. In the full original periodic law or the extended stationary middle triple, the action derivative in a middle spatial link includes ALL incident original Wilson plaquettes, including temporal rows. At frozen complement of both probes, their original one-link densities factor, because no original action row contains both. The path T is frozen there. Define the real gauge-invariant mixed Ward contact
    h_e=-sum_a (D_{p_-,v_a} S)(D_{p_+,Ad_(T^-1)v_a} S)
        =-<F_(p_-), Ad_T F_(p_+)>.
The minus sign fixes the positive receiver convention. Conditional expectation of h_e given the complement of EITHER individual probe is zero: the other score and transport are frozen and each original one-link score has Haar mean zero. Each h_e is gauge invariant by covariant transport between the two tails. At fixed complement of both probes and for any smooth f, twice integrating the original normalized left derivatives by parts gives
    E[h_e f | outside both probes]
      = -E[sum_a D_(p_-,v_a) D_(p_+,Ad_(T^-1)v_a) f | outside both].
There is no mixed score derivative term: the two original action scores are independent of the other probe, and T is independent of both. No global derivative of an exterior chart is used.

For f=K_f, P.195 says the derivative on the right is identically zero unless f=e. For e it differentiates only the single relative loop W in K_e, with coefficient beta/m. The actual ordered expression after normalized shifts by u,v is
    U_-^-1 exp(-g u v_a) T exp(g v Ad_(T^-1)v_a) U_+ R^-1
      = U_-^-1 exp(g(v-u)v_a) T U_+ R^-1,  g=beta^-1/2.
The two derivatives of beta s(W) give Re tr_rho(U_-^-1 v_a² T U_+ R^-1), exactly, since beta g²=1 and s=1-Re tr. Let C=-sum_a v_a² be the represented Casimir matrix, with normalized trace dim G (not assumed scalar). Thus the positive mixed receiver is
    E[h_e K_f | Q] = 1_(e=f) (1/m) E[Re tr_rho(C Wtilde) | Q]       (196.1)
whenever Q is measurable outside all selected probe pairs. Conditional centering removes any global or Q-measurable constant from K_f. This is valid for all configurations before integration, including rough fields, except the lower sign of the scalar expectation is not asserted pointwise. The equality follows by conditioning from the full two-probe complement to Q. In particular on the admitted original sparse-action moment calendar
    b_e := E[h_e K_e] = dim G/m + O_G(beta^-1/2).
Indeed |Re tr(C(Wtilde-I))|<=C_G ||rho(Wtilde)-I||, and the two actual incident plaquette moments bound its expectation. No local equilibrium approximation, no weak-field gauge fixing. For sufficiently large beta the b_e are bounded below uniformly by dim G/(2m); this is an actual signed diagonal receiver independent of volume. All moment bounds remain conditional on the admitted source calendar.

## P.197 — signed centered conditional lower and exact reconstruction

The original normalized score cap |F_l|<=C sqrt(beta) sum_(p incident l)c_p and fixed original fourth moments give ||h_e||_2<=C_G uniformly (use Cauchy in the two score factors). The support of h_e is the union of two original incident stars and the two-step path T; finite fixed radius. For two tests whose supports are disjoint the pairing vanishes exactly, because h_e is centered given the exterior of either probe and h_f is measurable there. In fact exterior of either probe suffices even if supports overlap. The original bounded incidence gives a uniformly bounded number of possibly nonzero pairings per row and column. By finite overlap CS,
    ||sum_e c_e h_e||²_2 <= C_G ||c||²_2.                      (197.1)
No physical clustering or independence of whole supports is assumed. Complex deterministic coefficients follow by Hermitian polarization. This uses local moments of original full scores, not of an approximate generated action.

Define M_alpha=sum_e alpha_e K_e for arbitrary deterministic signed or complex coefficients on any subset of the original stars (extend by zero). Let Q be measurable outside all their probe pairs. Put H_alpha=sum_e alpha_e h_e. It has mean zero given Q. By exact diagonal coupling,
    <H_alpha,M_alpha-E[M_alpha|Q]> = sum_e |alpha_e|² b_e.
Using (197.1) gives the actual lower comparison
    E Var(M_alpha | Q) >= c_G ||alpha||²_2.                   (197.2)
In particular this pays P.46's formerly open unrestricted signed collective curvature frame for periods >=5, for both the original 4D full stars and the spatial 3D stars. If e belongs to an independent eliminated original colour, both probes are retained (each shares a plaquette with e). K_e is measurable in the actual retained marginal. Project h_e onto that full retained marginal; this preserves its exact diagonal pairing and contracts (197.1), so the same signed centered variance lower holds in the actual full generated law, with retained-only rows and every generated factor. The conditional variant holds for Q in that marginal excluding both probes. It is not a variance comparison for arbitrary selected gauge-invariant physical states.

An explicit bounded coefficient receiver is available: for any original L² test f set
    (A f)_e=b_e^-1 <h_e,f>.
By duality in (197.1) and the uniform positive b_e, A is bounded L²->l² with norm C_G. On centered relative-staple marks A(M_alpha-E M_alpha)=alpha EXACTLY. This is a bounded left inverse, not an upper bound for the synthesis map alpha->M_alpha, whose norm can grow coherently. If one subtracts a component in ker A it has zero detected coefficients; it may have large physical norm. The diagonal frame is not a proof that the selected continuum dense word family equals this span.

## P.198 — same-H physical signed-frame visibility and its contact limitation

For the purely spatial m=4 construction K_e^sp is an actual function of middle slice X0. Use original stationary extended triple with both temporal link families and endpoints Z=(X_-1,X_1). h_e has zero conditional mean given Z because every individual probe is middle spatial and its original complement contains both endpoints. Let m_e(X0)=E[h_e|X0]. Then <m_e,K_f^sp>=b_e 1_(e=f), and (197.1) contracts under this projection. Original P.44 B1 two-ended predictor for the actual positive stationary transfer P=exp(-a H_a) gives, for any f in its invariant physical Hilbert space,
    ||A f||²_2 <= C_G <f,tanh(aH_a) f>,                      (198.1)
where A now uses m_e and b_e of the spatial stars; proof: bound arbitrary coefficient test sum c_e m_e by the original centered bridge source sum c_e h_e and (197.1), then take the l² dual supremum including the bounded b_e^-1. In particular
    <f_alpha,tanh(aH_a) f_alpha> >= c_G||alpha||²,
    f_alpha=sum alpha_e(K_e^sp-E K_e^sp).
This extends the P.46 D.1 estimate to arbitrary signed coefficients on admitted periods. Also
    ||A Pi_(0,E]|| <= C_G sqrt(tanh(aE)).
For any g in the actual physical band (0,E] and any signed f_alpha,
    ||alpha|| <= C_G sqrt(tanh(aE)) ||g|| + C_G ||f_alpha-g||.  (198.2)
Thus an approximate low-band realization with ||f_alpha-g||=o(||alpha||) requires coherent enhancement ||g||/||alpha|| of at least order a^-1/2 at fixed E. In particular an entirely low-band mark requires variance enhancement >= c_G/tanh(aE). This sharpens the necessary infrared scale test from the attachment by eliminating the sign restriction and allowing approximate band membership. It does not upper bound that enhancement.

For any coefficient family c, the projected contact m_c=sum c_e m_e obeys the actual physical negative norm
    <m_c,H_a^dagger m_c> <= C_G a ||c||².
The probe frame itself therefore measures a removable high-energy/contact sector. A bounded L² coefficient receiver is not calibrated finite-energy visibility. As a check against an invalid inference: take an abstract centered Hilbert pair u,v with T_a diag(1,a²), K=u+L v, h=u. The diagonal receiver and uniform h bound hold for all L, while ||K||² can be arbitrarily large and its physical low-band fraction tends to one as L grows. This is a spectral comparator, not a Wilson counterexample. The physical coherent synthesis norm or direct selected P.45 remains the real target.

For the periodic route take both probe links interior to a literal marked slab, with all incident factors contained there. At fixed slab boundary h_e is exactly a null insertion against any partner exterior to either probe. In particular its individually marked transfer kernel vanishes. Products involving both probes must be conditioned as a whole; do not erase coincident Ward contacts separately. This explains why the positive centered Euclidean variance lower need not survive as positive reflected continuum norm. No exchange of stationary and ordered periodic limits. No assertion of a physical gap from the contact-sector receiver.

## P.199 — remaining terminal source and verification

The actual signed coefficient receiver, exact diagonal mixed geometry, conditional and retained lower frame, and approximate physical band test are now written. They close the P.46 nonnegative-to-signed gap on nonaliased periods >=5, but not the covariance upper bound. P.45 relative-staple Hodge, P.46 finite shift and centered polynomial Ward quotient remain canonical. Need actual noncontact signed collective synthesis/connected response, with calibrated growing support and physical scale, or the direct normalized original terminal P.45 on the same selected dense words. A strict bound on a compressed form only proves a full gap with a genuine dense invariant-sector or low-band visibility weld. Do not infer such a weld from the local signed frame. The external integrated response criterion (Bhattacharjee, Lockwood, Romanov, https://zenodo.org/records/24045649, Nov 8 2026) concerns spatial covariance rows; the November single-box SU2 result doi:10.20944/preprints202611.1282.v3 retains its spacing-uniform thermal-pressure hypothesis. Release descriptions rechecked, not full proof review. Neither supplies the missing physical upper bound. A/C reviewed scope, selected order, OPE/native replay and independent analytical/formal acceptance remain distinct. Both Clay flags false.

Actually executed local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_mixed_staple_ward.py: 85273 exact assertions PASS, Git blob 0fe39a41dfb29f82e854837a80aef37ae894b3c6. Exact finite 3D/4D periodic incidence on odd, even, mixed periods 5–7, period-four midpoint alias counterexample, rational SU2 transported mixed trace derivative and finite conditional product dual tests. Ordinary proof written; finite fixtures do not verify continuous Wilson integrals, actual physical spectra, independent analytical acceptance or Agda/Lean kernel execution. No new formal postulates, CI, master modification or merge.
