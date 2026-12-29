# TG141 — complementary-arc midpoint, actual loop Gram and completion dependency cut

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 4ac566f86a6d4622c95f8aabe9e0db36a2d4b048, 729 commits, mergeable at recheck. User directs continued geometric bidi solution and exact remaining-lemma reasoning for the whole proof, with manuscript and roadmap kept current. Reuse [TG140 OD1–5](YMClayP408OverlapPhysicalDual20261214.md), [TG139 GB1–5](YMClayP408GeometricBidiCut20261214.md), [TG116 WT7–11](YMClayP408WeightedBC5Transport20261214.md), [TG68/BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG138 PS1–12](YMClayP408PinnedSlab20261214.md), [TG137 antipodal selection](YMClayP408AntipodalLoopScore20261214.md) and original JMD antipodal directional/consumer-sufficiency geometry. Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. Classical bridge disintegration, spectral expansion, quadratic Gram projection, Moore–Penrose inverse and Cauchy–Schwarz retain ordinary attribution. New DASHI deduction: evaluate the actual complementary-arc response against additive loop tests, with a positive mixed spectral Gram and two exact cost metrics; reconcile the whole terminal dependency ledger without adding mandatory criteria. Preserve JMD, donor, meta-introspector and reviewer provenance.

## OG1. Exact complementary-arc midpoint: no new physical actor

On the original positive symmetric K, real self-adjoint slice H, b even, u,v>=0, L=u+2b+v, Z=Tr K^(2L), write J_b=HK^b-K^bH, R_b=K^(2b)H+HK^(2b)-2K^bHK^b. X=K^(u+b/2) J_b K^(v+b/2)/sqrt(Z), Y=K^u R_b K^v/sqrt(Z). Keep the exact common bridge normalization. Direct multiplication gives

    (L_op-R_op)X = -K^(b/2) Y K^(b/2).                         (OG1)

Use OD1's actual overlap law pi_*=K^(L-b)K^(L+b)/Z and OD1's adjoints. Then

    r_*=(A*-B*)f
        = -[K^(u+b/2) R_b K^(v+b/2)](x,y)/K^(L+b)(x,y).       (OG2)

This is the negative original midpoint mark on the longer complementary bridge with both pads extended b/2, under the unequal-arc pi_*, NOT the square-kernel law of a different period. The outer endpoint joint conditional density along the complement given overlap (z,y) is K^b(y,w) K^(L-b)(w,x) K^b(x,z)/K^(L+b)(y,z). It retains the coupling between both outer ends; no independent redraw approximation. Thus the forward finite physical shift is fully identified. The algebra also holds for general literal H with its insertion width included in L and the appropriate adjoint orientations. This is not a new source of coercivity: OD4 already gives ||r_*||²<=E_j. In particular do not regard the complementary residual as a new independent mechanism that can be proved large by its definition.

## OG2. Exact signed response of additive geometric probes

For a bounded real invariant slice observable j let J be its multiplication operator, and phi_J(x,y)=-j(x)-j(y), centered under pi_*. Centering costs nothing in the numerator because E_pi* r_*=0 by conditional contraction and stationarity. In the actual HS test z_phi=K^(L-b)phi/sqrt(Z), the uncentered part is -(J K^(L-b)+K^(L-b)J)/sqrt(Z). Centering adds a multiple of K^(L-b), killed by L_op-R_op.

Put alpha=u+b/2, gamma=v+b/2, m=alpha+gamma=L-b. On an orthonormal transfer eigenbasis with positive eigenvalues lambda_i, the exact real response is

    M(H,J)=<r_*,phi_J>_pi*
      =(1/Z) sum_(i,k) lambda_i^alpha lambda_k^gamma
         (lambda_i^m+lambda_k^m)(lambda_i^b-lambda_k^b)^2
         Re(conj(H_ik) J_ik).                                (OG3)

This is the original complementary-arc pairing, not a stationary replacement or an unweighted loop count. Bounded multiplication and the actual positive pads give the finite trace pairings; the displayed expansion is justified by HS Cauchy and the bounded sum test, or finite spectral truncation followed by the same trace norm. Its kernel factors and numerator use the same Z. On the real linear space of self-adjoint slice marks, M is symmetric positive semidefinite. The first-contrast Gram D(H,J) is the analogous polarization with lambda_i^(2alpha) lambda_k^(2gamma) replacing lambda_i^alpha lambda_k^gamma (lambda_i^m+lambda_k^m). Since lambda_i^alpha lambda_k^gamma <= max(lambda_i^m,lambda_k^m), M(H,H)>=D(H,H). For equal pads the arithmetic/geometric mean gives M(H,H)>=2D(H,H). This is a genuine sign determination for the matching mark; off-diagonal pairs of unrelated loops need not have positive sign. Neither inequality is a bound on the raw feature variance.

Apply this to actual loop trace observables j, including squares and all admitted six cycles. The relative angle pvec dot qvec=(h_P h_Q/2-h_6)/2 for two adjacent plaquettes in the common root frame is itself a bounded real invariant slice observable and has exactly this mixed response. For a dictionary containing the separate product h_P h_Q and h_6, no independent invented coordinate is needed. Distinct based holonomies with the same individual traces need not have the same relative angle. Keep the original covariance subtraction. Joint two-pin probes need not be additive; they use OG1/OD3 directly, not the special spectral formula OG3. Do not claim a general path word is a linear combination of these slice loops.

## OG3. Optimal finite geometric pairing in two true metrics

For any finite real feature dictionary phi_k (centered additive ones above, or literal admissible joint two-pin tests), use

    m_k=<r_*,phi_k>_pi*,
    G_kl=<phi_k,phi_l>_pi*,
    C_kl=<(A+B)phi_k,(A+B)phi_l>_pi_L.                        (OG4)

G is the actual overlap covariance; C is the actual physical sum-transport cost, not a graph-incidence metric. C<=4G as quadratic forms. m lies in range G and range C: zero G or zero C linear combinations have zero numerator, the latter by OD2 and the bounded physical contrast WT9. Retain null directions via the Moore–Penrose inverse rather than an assumed full-rank feature set. The exact finite-dimensional projection of r_* has squared norm m^T G^dagger m. Optimizing the WT9 ratio over z_phi gives

    E_j >= m^T G^dagger m,
    q_phys >= m^T C^dagger m / D_j,
    E_j >= 4 m^T C^dagger m.                                (OG5)

The latter can also use the sharper WT8 nonlinear Jensen function. The optimum follows by the weighted Cauchy equality on the range, including singular Gram matrices. All costs and numerator slots refer to the same period and actual padded mark. This is a concrete signed test acquisition, not evidence of its affordable evaluation or positive physical margin.

For H itself available in the additive dictionary, OG3 gives a matching nonzero response whenever D_j>0, and

    E_j Var_pi*(h(x)+h(y)) >= D_j²
    (>=4 D_j² for equal pads).                              (OG6)

In particular the sign and finite nonvanishing of an additive test are PAID. Its normalized cost can still be too large. Along the SY2 late soft witness E_j/D_j<=f(v)+o(1), f(v)=(1-v)^2/v, OG6 forces the static probe variance divided by D_j to be at least 1/(f(v)+o(1)), or 4 times that for equal pads. This is consistent with slow controls; it is not a contradiction. One can use the exact transported cost C instead of G, or richer joint feature combinations; the required inequality is still m^T C^dagger m >= c_G D_j on a visible slow witness, or any alternative original P.408/BC5 exclusion. The corresponding positive lower bound for G is sufficient but stronger. No separate compulsory Gram lower floor, no mandatory complete loop dictionary, no assumption of uniform acquisition cost or source-to-feature factorization. All actual coupling/collective physical information must enter this remaining lower estimate.

## OG4. Next geometric bidi attack and stop rules

Forward: actual common two-pin measure, complementary shift and signed additive loop response now explicit. Requirements: choose a joint feature with witness-relative pairing and bounded true sum-transport cost, or a finite combination solving OG4/5 with uniform relative value. Backward: slow witnesses force every such value small, including the full overlap projection. A proposed proof cannot just add more loops or use only a local norm/pointwise sign. The residual is already the longer padded midpoint defect, so an unproved lower bound on it would repeat the original difficulty. The physical next cut is to identify a collective non-Abelian transport contribution to OG3/4, beyond the static one-pin variance, with the two conditional endpoints and closing arc intact. Use existing P.24/P.93, TG110 covariance matching and TG138 slab transport only on admitted scopes; for general fixed words keep their literal H/H* until the actual joint test is constructed. If joint two-pin recovery fails, use direct P.408 signed response, soft-band or thermal route rather than require this particular test. Do not assert a new physical estimate or reopen already-paid observation expansions. The exact slow family and original Maxwell p^-10, regular midpoint zero and noncommuting rough controls remain negative controls.

## OG5. Whole-proof completion cut — all 60 original rows accounted for

Reopened the entire original terminal ledger (S01–07, R01–09, B01–05, E01–12, C01–09, H01–06, V01–04, P01–03, N01–03, Q01–02), the original reverse-solve audit of 12 December and Paper 3. PR #1536 merged at 884f78d4 and #1557 merged at 95620f78; #1444 open at b0e53e2e; #1567 and #1597 open at 85389dec and 2bd4b402. This is an audit of current metadata and existing detailed source-body audit, not a new transitive check of the external package. The 60 historical rows are an inventory of dependencies and alternative routes, NOT 60 outstanding compulsory new theorems. Their original row IDs, kinds and owners are retained in the machine ledger. Controlling terminal A/B/C remain OPEN; scoped supplied adapters are distinguished from fully accepted inputs.

Selected shortest route: use the exact donor family and its reviewed source clauses IF applicability and trust/semantic review are established (12 December B1/B3 direct-source audit, pinned donor yang-mills-group/YM@55ba9fc36293b3f4d52c6b1f813169a0be76ee98). Do not assume external continuum or all-field acceptance from scalar OS review alone. Keep native RG and published UV alternatives available for any actual unmet premise. This is a dependency plan, not a promotion of the donor or the native proof.

| Rows | Exact remaining dependency and route disposition |
| --- | --- |
| S01, G1, H03 | Actual compact simple group and global form, faithful representation, metric/Casimir/trace conventions; instantiate original source for every required G and establish physical constants per G. General compact-group local algebra exists, defining SU2 heat route is not all groups. Open full coverage. |
| S02–03, S06 | Continuous Haar, original finite product Wilson and complex RP on the literal positive-time marked carrier. Existing admitted analytic/Agda receivers and reviewed source clauses; verify literal source instantiation and trust under A0.1 rather than reconstruct them again without reason. |
| S04 | Exact changing-cutoff mark/spectator/normalization transport. Direct B1 adapter supplies fixed literal smears from selected donor; full all-depth native pushforward remains only for native route or an actual needed correspondence. |
| S05 | Actual chosen beta(a), fixed nonzero physical scale, ordered mesh/period/width limits and same renormalization trajectory. A0.1 applicability remains; cannot infer from positivity of a perturbative coefficient. |
| S07, E01 | Literal renormalized oriented curvature/metric and local test decoder, contact and operator mixing, normalized against same continuum family. Bare clover/metric constructions and moments exist; A0.2/C1 actual renormalized matching not thereby paid. |
| R01–04 | Generated action normalization/history, actual nonlinear regular domain/Hessian, matched running marginal and uniformly controlled higher terms. Native path partial; direct adoption may bypass re-proving UV/RG only if donor supplies these needed continuum/source conclusions at the actual scope. |
| R05–09 | Uniform generated irrelevant/reblocking, outer/exceptional reinjection, marked analytic norms, surviving coarse law, and physical crossover. Native/stronger routes unresolved; not additional mandatory gap lemmas on direct original-law P.408. If used to prove A/C or B, pay actual required hypotheses, not isolated shell coefficients. |
| B01–03 | One selected dynamical payment B2/L5: common physical marked decay or sufficient original BC5 ratio on actual slow witness. Private/UV/heat/overlap identities at proved scopes; OG4/5 signed physical visibility lower bound open, or direct P.408/thermal alternative. No universal microscopic variance, all-cuts gap, or auxiliary redraw gap required. |
| B04–05, H01 | B1/B3 actual fixed-smear H/H*, paired reference cap, ordered spectral correspondence, same physical clock, dense phase-word bridge supplied at audited direct donor scope, conditional on literal applicability and actual selected rate. For native or a new mark outside scope, supply missing transport rather than infer it. |
| E02–05, E07–08 | Actual uniform renormalized joint distribution estimates, growth/regularity, selected refinement/volume convergence and continuous Euclidean covariance. A0.2 remains open at full requested field scope; scalar reviewed source not automatic all-field authority. Native proof must produce each needed bound; adopted source must certify matching hypotheses/conclusions. |
| E06, E09–11 | Selected joint distributions, actual complex RP and symmetry, OS pre-gap reconstruction/dense semigroup on the same actor. Existing conditional consumers; verify selected family and instantiate actual all-field inputs. Do not invoke OS4 to construct the pre-gap H. |
| E12, H02 | Apply SY2–3/P.85 and fixed-moment same-H exclusion to all admitted words, then phase/density and actual vacuum uniqueness to get positive spectrum on vacuum complement and OS4/local relativistic reconstruction at verified scope. Requires B2 and A. No further dynamical theorem if inputs are supplied. |
| C01–04 | Actual local gauge-invariant field algebra, same-history short-distance AF coefficient, physical OPE coefficients and remainder with mixing/contact distribution control; C1 source/field applicability open. Bare coefficients and local moment lemmas insufficient; import only genuine reviewed same-family statements or prove missing ones. |
| C05–06 | Renormalized metric/stress, local translation Ward, trace/anomaly and gauge Ward/SD at actual physical normalization. Reviewed same-system Ward/trace clauses at stated scope, full literal local-field match still must be verified, not a new assumed Ward oracle. |
| C07–09 | Genuine same-system separated noncollapse and nonzero centered OS vector (reviewed positive trace witness on donor scope, not bare DASHI metric); once actual matching, nonzero vector and same-H spectral exclusion supplied, finite threshold follows by spectral calculus/strong continuity. No isolated particle required. |
| H04–06 | Instantiate literal real/complex semantic field/Hilbert/Hamiltonian/group predicates and end-to-end compiler with same family, nontriviality and gap; existing source-written consumers, actual inputs/semantic trust pending. |
| V01–03 | Transitive source/axiom/semantic trust audit, exact pinned local Agda/Lean kernel acceptance, full regression with negative controls. Finite exact scripts are not kernel replay. Separate source-written, external-reviewed and locally accepted statuses. |
| V04 | Independent mathematical review/publication and Clay governance. Neither mathematical proof claim nor promotion from a finite test count or a connector status. |
| P01–03 | Alternative literal published CMP Q/domain/T'/R/analytic applicability and marked error, if selecting published UV reconstruction. Not a parallel compulsory task if adopted same-family source is valid. |
| N01–03 | Alternative complete native constrained scheme, coefficient/remainder and regular/outer history closure if native fallback selected. Not mandatory alongside a valid donor route. |
| Q01–02 | Alternative physical slab majorants and uniform contraction/Poincare; bypass if original P.408/BC5 proven. Do not require both. |

Dependency order (bidi): forward source applicability and A0.2/C1 supply the literal actor; backward gap needs a common spectral exclusion and nontrivial same-system fields; shared requirements are B2 physical estimate and actual source/field compatibility, not an extra new RG framework. G1 applies to all mathematical inputs, including B2 (one per-G constant, not common across groups). B1/B3 scope is not a fresh wholly missing derivation, and B2 is the sole selected DYNAMICAL payment, not the sole remaining obligation of the entire Clay problem. Source/field/semantic and kernel audits must be completed independently before the end-to-end statement. Then independent acceptance separately. Both Clay flags false.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_overlap_loop_gram.py: 4,686 exact rational assertions PASS, executed Git blob 51d85c648439339d84598fa5c5f819e503584c07. Fixtures use exact rational orthogonal transfer eigenbases, positive symmetric finite kernels, nonconstant Perron modes, equal/unequal pads, degeneracies and singular feature Grams. Test the midpoint shift, original arc normalization, mixed spectral response, both actual metric inequalities and slow ratios. This is finite algebra, not continuous Wilson integration, new physical sign/margin, full source/field proof or independent acceptance. No Lean/Agda kernel replay, manual CI or master mutation. Both Clay flags false.
