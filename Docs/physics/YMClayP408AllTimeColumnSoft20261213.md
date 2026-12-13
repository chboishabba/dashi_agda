# TG112 — all-time conditional columns and full-space physical innovation

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted, entry #1589 37d2e3d6429858e5bf06ebf9376e1ab3c09c4dbb. Focus only on B2/L5. Reuse [original P.408 open-chain and transverse column action](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [original slab Birkhoff bound](YMClayTerminalPeriodicThermalMarkWeld20261207.md), [P.206–207](YMClayTerminalSignedPlaquetteSusceptibility20261207.md), [TG111 ZW1–6](YMClayP408ZeroWallScore20261213.md), and [BC5](YMClayP408RetainedBridgeAmplification20261210.md). Classical Wilson (DOI 10.1103/PhysRevD.10.2445), Lüscher (DOI 10.1007/BF01614090), Birkhoff–Hopf positive-kernel contraction as in the original slab owner, tensorization of maximal correlation by tensor product of conditional-expectation operators, conditional variance and spectral calculus. Preserve distinct source/donor/JMD and reviewer attribution. New DASHI deduction: volume-free full conditional L2 column contribution, including a physical soft operator comparison without retained temporal ends; not a proof of induced intercolumn mixing.

## AC1. Literal all-time conditional factorization and two-block transmission

At fixed original finite spatial cutoff select a deterministic conflict-free spatial link colour I, with no spatial plaquette containing two selected links. Select exactly those same spatial links at every time; retain all other spatial links and all temporal gauge links throughout the history, sigma field Q. Every original spatial action factor meets at most one selected column; every temporal face meets at most the two successive members of a single column. Thus on the actual raw original finite periodic law, conditional on Q, the complete selected column histories are independent nearest-neighbour compact chains. No independence of the surrounding Q law or selected columns before conditioning. The positive kernels can contain arbitrary time-dependent exterior transports and one-site positive factors. In the normalized fundamental SU2 case this is the original open-chain quaternion dot product after Haar-preserving transport, with possible closing twist on a ring. More generally the normalized real trace of each mixed temporal face lies in [-1,1], so the log cross-ratio diameter of a one-edge kernel is <=4 beta regardless of retained left/right transports or site weights. No group-dependent stronger bound claimed.

For an actual gap of d>=1 temporal edges, integrate the intervening selected links with the actual exterior fields. Birkhoff–Hopf gives diameter D_d<=4 beta rho^(d-1), rho=tanh beta. Multiplicative positive boundary weights cancel in the cross-ratio. For two disjoint retained time intervals on the original temporal ring with blank arcs of d_+,d_- edges, their conditional pair density has cross-ratio diameter <=D_(d_+)+D_(d_-). Indeed the joint block kernel is the product of the two integrated gap kernels and positive internal block weights; the latter cancel and the two log cross-ratios add. Do not discard the closing holonomy or second arc. The statement holds for the full block coordinates, not just one chosen marked link.

For a positive normalized pair density p(x,y) with log cross-ratio bounded in absolute value by D, integrate p(x,y)p(x',y')<=exp(D)p(x,y')p(x',y) in x',y'. Interchange the inequality to get

    exp(-D) <= p(x,y)/(p_X(x)p_Y(y)) <= exp(D).

Consequently for centered functions the conditional pair operator has norm <=eta=min(1,exp(D)-1): subtract the product density, use pointwise relative error <=exp(D)-1 and Cauchy in the two marginal probabilities. Norm <=1 also follows by conditional Jensen. This is a bound on maximal correlation, not only TV for bounded marks. For one open chain use D_d; for the ring use sum of diameters. For a finite product of independent pairs (one per selected column conditional on Q), the centered L2 spaces split orthogonally into nonempty subsets of centered factors. The product conditional expectation preserves these blocks and its norm on block S is <=prod_(i in S) eta_i<=max_i eta_i. The Hilbert direct sum gives the same maximum globally. This is ordinary tensorization, with no extra volume/number of columns factor. It also applies to arbitrary collective functions of the complete two blocks, not just sums or products of single-link marks. For any fixed exterior, marks may include exterior arguments.

On the original stationary infinite-time cylinder use the same fixed spatial cutoff and original local Gibbs specification. To justify the conditional product and open-chain bound on this source, condition additionally on selected column endpoints at times -n,+n. Interiors factor over the finitely many columns. For a fixed finite window, changing either endpoint changes its corresponding positive message up to a scalar by projective oscillation at most 4 beta rho^(distance-1) by the same positive kernel estimate; the product of two messages changes the window density by a uniformly vanishing multiplicative ratio as n->infinity. Thus for each full Q exterior for which the finite conditional specification holds, the interior window distributions converge independently of the additional endpoints and are product across the finite column set. Consistency on finite windows determines the conditional law. This uses the ordinary original finite-interval conditional Haar specification and finite cutoff before sending endpoints away, not equality of stationary and selected-period continuum limits. The product two-block bound holds with the single open gap D_d, by taking the fixed-window limit. The constants in the final bound are independent of spatial volume even though convergence at this step was taken at fixed volume. Both endpoints are now UNRETAINED in the final all-time Q.

## AC2. Actual complete private contribution to the signed P.408 decrement

For any F,G supported in disjoint time intervals on the original law, conditional on Q their exterior arguments are fixed and AC1 gives

    |Cov(F,G|Q)| <= eta sqrt(Var(F|Q) Var(G|Q)).

Complex marks use the Hermitian covariance. With Q now also denoting the conditional expectation on the actual original history Hilbert space, Cauchy over the exterior law gives

    |< (I-Q)F, (I-Q)G >| <= eta ||(I-Q)F|| ||(I-Q)G||.     (AC1)

This is the exact private term in total covariance, with no factor for support cardinality. The two projected marks QF and QG keep all induced partition weights and possible common exterior response. On the original periodic law apply to both actual placements of the P.408 right mark, with both blank arcs admitted, then subtract. If their distances are >=c/a for some fixed c>0 and the mark norms are polynomially capped, the actual private signed contribution is superpolynomially small on the original conditional calendar exp(-2 beta)/a >> log(1/a) (the original column source uses the sufficient fixed slope beta<=(1/2-eps) log(a0/a)+O(1)). Indeed rho^m<=exp(-2m exp(-2 beta)); both arc terms obey this bound. No stationary-to-selected order exchange. No conclusion for QF/QG, which are generated exterior functions and need not be temporally local. This pays the selected private sector for arbitrary collective bounded words on the original law and stated calendar, not all colours successively after elimination.

## AC3. Soft physical operator with no retained temporal ends

Use the original stationary central-slice isometry J and positive transfer T=exp(-a H_a). Q is now time-shift invariant because the selected spatial columns are repeated throughout time. Write U for the unitary history shift (not the physical heat operator); r=(I-Q)J f. Conditional expectation commutes with U because the sigma field and stationary measure are invariant. By (AC1),

    Re <r,U^d r> <= eta_d ||r||²,
    (1-eta_d)||r||² <= (1/2)||r-U^d r||²
                    <= (1/2)||Jf-U^d Jf||²
                     = <f,(I-T^d)f>.

The last equality is the original stationary physical transfer covariance, not a compression iteration. Set A_col=J*(I-Q)J. Hence for eta_d<1,

    0 <= A_col <= I,
    (1-eta_d) A_col <= I-T^d.                              (AC2)

For P_E=1_[0,E](H_a), compress (AC2) and use the adjoint factorization exactly as ZW2:

    ||P_E A_col f||² <= [(1-exp(-adE))/(1-eta_d)] <f,A_col f>.    (AC3)

No commutation of A_col with T needed. This bound is on the full central physical Hilbert space. In particular a normalized hypothetical slow witness has squared history innovation <=(1-exp(-adE))/(1-eta_d) if supported in [0,E]. It does not assert that the witness is measurable in the CENTRAL-SLICE complement: Q includes the retained all-time histories.

For beta>=1 choose d=1+ceil(0.5 exp(2 beta) log(16 beta)). Since -log tanh beta>=2 exp(-2 beta), D_d<=1/4, eta_d<=exp(1/4)-1<1/2. If a exp(2 beta) log(16 beta)->0, then ad->0. This is a stated quantitative coupling-calendar assumption, not a verification of the adopted calendar for arbitrary G.

For the normalized centered bare spatial plaquette marks X_w of P.206, each face touches at most one free central link (hence one selected column). Conditional product gives E Var(X_w|Q) as the sum over selected columns of the variance of the signed incident star contributions. Each star has at most four spatial faces in dimension three (six is a harmless bound); conditional variance averaged over Q <= its original unconditional variance, bounded by finite Cauchy and original uniform normalized plaquette second moment. Thus

    <X_w,A_col X_w> <= C_G ||w||_2²,
    ||P_E A_col X_w||² <= 2 C_G ad E ||w||_2².              (AC4)

This holds on the actual original stationary law for any deterministic complex coefficients, including every normalized zero-momentum/orientation combination. For the lower contact form, Q is contained in the complete complement of the selected central links (that larger observation includes their values at noncentral times); P.206 therefore gives c_G sum_incident |w_p|² <= <X_w,A_col X_w>. Average over a finite conflict colouring to cover the full mark coefficient norm, with no claim that the colour projections commute. For a calibration z_a multiply squared bounds by |z_a|². An uncalibrated contact bound alone is not a full physical word estimate.

## AC4. Do not confuse no temporal ends with no collective obstruction

A_col removes private columns from the whole stationary history with no need for complete time endpoints. AC2–4 strengthen TG111 for this distinct selected geometry and weaker physical clock. In particular, the extra temporal-end information required by TG111 is not an independent necessary obstacle to this route. The exact Q complement still includes the whole interacting exterior history. The field B_col X=J*Q J X carries the remaining low physical contribution. Conditional independence of the selected columns given Q gives no independence of their exterior means, and after integrating a colour the generated marginal is no longer a bare independent-column chain. AC1 cannot be iterated through subsequent colours merely by retaining labels. At fixed physical zero momentum, a retained common slow variable plus independent fast conditional columns satisfies all AC1–4 while the normalized common component returns arbitrarily close to one. This is an inference countercontrol, not a Wilson counterexample. A single selected-colour payment cannot bound BC5's coherent signed midpoint excess for a padded physical mark. No new compulsory producer or uniform global conditional gap required.

To close B2/L5 one still needs the actual induced intercolumn/wall covariance on the original isotropic source, relative to the calibrated fixed-smear reflected Gram at physical scales (or a direct BC5/P.408 sufficient estimate). The physical growing-cell/exceptional-row route remains an alternative, not an added mandatory obligation. Same-source A0.1/A0.2/C1, G1 and independent acceptance unchanged. Both Clay flags false.

## Verification

Local OPENBLAS_NUM_THREADS=1 timeout 90s Python [checker](../../scripts/check_ym_column_soft.py): 81,372 exact rational/integer assertions plus 6 numerical clock controls PASS. Exact finite positive inhomogeneous pair kernel products, periodic second factors, marginal density ratios, Walsh product maximal-correlation blocks, noncommuting rank-one soft form and retained-common slow controls. Executed Git blob 57174a9bd12a89d0a2f33eec8f82a94ab6b08721. Local illustrative calendar/column visualization rendered and inspected; not Wilson data. Lean scalar inequality appended (source only; no Agda/Lean executable on PATH). No continuous Wilson integration or independent proof acceptance, no manual CI or merge. No proof of B2/L5 closure.

### TG113 — annealed generated intercolumn Hessian locality

[Analytical owner](YMClayP408GeneratedColumnHessian20261214.md). GH1–6 strengthen the actual forest switch to weighted Lp conditional covariance; obtain actual signed induced-action Hessian with volume-free exponential weighted temporal row/tail for uniformly fixed coupled blocks, no TG112 small-slope condition beyond inherited moment admission. Direct generated interaction at physical time separation tau costs O(exp(-sigma tau/a)) for polynomially capped tests. Near-time spatial retained propagation and full calibrated BC5/P.408 B2/L5 remain open. No generated iteration, random operator supremum or isotropic mixing assumption. 3,092 exact controls PASS; Lean scalar source only; both Clay flags false.
