# TG105 — actual latent-wall gluing and signed SU2 conditional completion transport

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 24b4c6a86d0065151230d00b024dc046c108e7a8. Reuse [TG104 CD1–6](YMClayP408CoupledDetailClock20261213.md), [TG103 WA1–4](YMClayP408WallAssembly20261213.md), [TG102 HR1–4 and its explicit LILA, PNP, RTX, pants-gluing provenance](YMClayP408HyperfabricRepairReturn20261213.md), [P.91 nested planes and P.87–88 likelihood](YMClayTerminalGradientMidpointNestedSeparator20261207.md), [P.81–82 actual auxiliary separator refresh](YMClayTerminalSeparatorRefreshRelativeMoment20261207.md). Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; standard SU2 heat-bath law also Creutz, Phys. Rev. D 21 (1980) 2308. Conditional probability, maximal coupling, monotone quantile coupling, stochastic order, signed discrete curl energy and Gauss-Seidel are classical. The new deductions specialize these to source-valid compatible full-history completions and give an explicit nonlinear local transport bound. No external gap or typed donor theorem import asserted.

## ST1 — use the actual common wall; never factor the stationary slice marginal

In the same finite-volume stationary raw Wilson lift as HR2, take an open time slab with central time strictly inside, and retain its two end slices (and all their incident fixed wall data). Extend the SPATIAL nested P.91 plane sets through the slab. Use outgoing-link base-coordinate convention, including the last periodic spatial seam; alternatively insert temporal separators only away from the central time. This is the spatial component of the P.91 inventory with two exterior temporal planes, not a 4D separator with a plane at the central slice that would retain every central link. Each original face touches at most one open cell, because base coordinates in each spatial axis differ by at most one and both sides of any separating plane cannot occur off that plane in one face. Retain all outgoing coordinates at a wall base. Conditioning on the full wall W fixes every crossing factor's wall arguments and both end Perron factors. The remaining original density is a product over open spacetime cells. This is not a statement that the stationary slice marginal factors given only the central wall.

For adjacent central retained fields F_j ⊃ F_(j+1), condition on fine slice value r (with coarse c implicit), so W includes c and all fine fixed central links inside each cell are r_i. The stationary slab conditional law disintegrates exactly as

    mu_r(dW,dX) = nu_r(dW) product_i mu_i(dX_i | W_i,r_i).       (ST1)

Here W_i is the complete local incident wall inventory; nu_r is the actual posterior including the integrated original cell weights and Perron factors. No dropping their r dependence. With r,r' as in CD3, choose any measurable coupling Lambda of nu_r,nu_r'. At fixed W,W' choose one exact-marginal conditional cell coupling per i and take their product. Both full history marginals are then the original conditional laws by Fubini; restriction to the central slice is an actual CD3 conditional completion coupling. If both local interfaces and r_i coincide, use the diagonal coupling of that cell, with zero hidden central chord distance. If a boundary gauge transformation is used, Haar and all original plaquettes give the corresponding equivariant conditional pushforward, but local alignments must agree on shared interfaces before charging a globally aligned chord cost. Do not identify independently gauge-aligned seam values.

A canonical finite-sweep realization for affected cells: start with independent samples from the two actual conditional cell laws, update matching free links in the same order using the shared quantile coupling ST3, leaving every fixed coordinate untouched. Each marginal remains exactly the original conditional law at every update because each is its own exact Gibbs heat-bath kernel. No need to claim mixing of the coupled dynamics or numerical access to conditional normalizers in order to define this mathematical coupling. Unaffected cells start and stay identical. One can use any finite number of sweeps or a suitable joint limit with preserved marginals; finite sweeps suffice below.

## ST2 — exact budget decomposition and posterior wall matching guard

Use the raw identity alignment unless a common seam-compatible gauge is specified. Let d(r,r') be the total normalized representation chord distance of the changed retained central links. For each conditional cell coupling set D_i=sum of chord distances of its hidden central spatial links, and Phi_i(W,W';r_i,r'_i)=E exp(beta D_i). Each D_i>=0. Then CD5 and cosh²(z/2)<=exp(z) for z>=0 give

    h_j(r,r') <= exp(beta d(r,r'))
         int product_i Phi_i(W,W';r_i,r'_i) dLambda(W,W').      (ST2)

The product is exact for the exponential bound because the chosen coupling is conditionally independent over cells; the outer wall integral is not a product. Identical local interfaces give Phi_i=1. The sufficient budget is twice the sum over levels of the essential suprema of the right side, in the SAME stationary source and same calendar. A per-cell bound on a simultaneous independent redraw of many fine physical coordinates does not imply a bound on d(r,r'). Large direct fine changes remain charged. This avoids counting untouched hidden geometry and supplies a concrete completion coupling, but not yet the required O(a^-1) total.

For explicit common-wall matching use the overlap submeasure min(dnu_r,dnu_r') on the diagonal, with independent normalized residual laws on the complement (zero residual case diagonal). Its match probability is 1-TV(nu_r,nu_r'). There is a local exact source guard even though nu_r is not local. In the full stationary slab conditional density under r and r', on the common other-coordinate carrier, the log unnormalized ratio differs only at original faces containing changed retained links. Perron factors are fixed functions of the external coordinates in that comparison, hence cancel. Retained-only factors also cancel after normalization. Put L=sum over affected nonconstant face occurrences of the sum of changed-link representation chords on that face. Multiplication by unitary factors telescopes; the real normalized trace difference on each face is at most that sum. Hence the oscillation of the log ratio is <=2 beta L. This remains a likelihood ratio range bound after conditional integration to W. By the WA2 chord bound,

    TV(nu_r,nu_r') <= tanh(beta L/2).

One can instead use the actual wall Hellinger affinity or signed midpoint score variance under P.87 and conditional data processing. Neither small unweighted TV nor a large match probability alone pays the unmatched exponential product in ST2. In particular a latent binary wall with probabilities (3/4,1/4) vs (1/4,3/4) and N deterministic hidden cells copying its sign has minimum count-cost E 4^number_changed=(1+4^N)/2. This separate finite mixture control is not a Wilson counterexample; it shows why deleting the wall mismatch term would be invalid. Coupling the exact wall first is essential.

## ST3 — exact angular/radial repair with a quantitative local exponential cost

Consider an original free nonaliased interior SU2 link q whose six oriented unit quaternion staples sum to S (or the actual incident inventory with fixed links included). Its conditional density is proportional to exp(beta q·S) relative to Haar. Put R=|S|, n=S/R and t=beta R; choose an arbitrary unit n at R=0. The law of q=n z with z=(1-s,sqrt(s(2-s)) omega), omega uniform on the imaginary S², is

    p_t(s) = Z_t^-1 sqrt(s(2-s)) exp(-t s),   0<s<2.

The angular direction and radial variable are independent. For two actual exteriors S,S' use the same uniform radial CDF quantile u and angular omega in their chosen relative frames, q=n z_t(u,omega), q'=n' z_t'(u,omega). This exactly couples both original heat-bath laws, including S=0, and is the identity if the staples agree (same chart). It is not a Gaussian replacement. Gauge-equivalent exteriors may instead use the conjugated common angular direction in the corresponding gauge frames.

Assume 0<t<=t'. Denote the coupled radial deficits s,s' and eps=1-t/t'. Monotone density ratios p_t'/p_t give s'<=s. The density of v=t s is proportional to sqrt(v) sqrt(2-v/t) exp(-v) on (0,2t); its ratio for t' relative to t is increasing on the common interval, with extra support to the right. Therefore t' s'>=t s at shared quantiles. Thus

    (t/t') s <= s' <= s.                                      (ST3)

This holds for all quantiles, not just mean intensities. For t=0 the first inequality is trivial and s'<=s remains valid. Let theta=acos(1-s). If s<=1, integrating dtheta/ds=1/sqrt(s(2-s))<=1/sqrt(s) gives radial chord |z_t-z_t'|<=|theta-theta'|<=2 sqrt(s) eps. For arbitrary s use |z-z'|² <= (s-s')²+|s(2-s)-s'(2-s')| <=4|s-s'|, so radial chord <=min(2,2 sqrt(2 eps)). The actual link chord is at most |n-n'| plus radial chord. The exact identity |S-S'|²=(R-R')²+R R' |n-n'|² bounds the centre displacement.

A quantitative local exponential-cost estimate, valid for t>0: s is stochastically dominated by Gamma(3/2, rate t), since its density divided by that gamma density is proportional to sqrt(2-s) on (0,2) and zero thereafter, decreasing. For k>=0, the gamma variable is the squared norm of three independent standard normals divided by 2t. Bounding that norm by the sum of absolute values and using E exp(h|N|)=2 exp(h²/2) Phi(h), 2 Phi(h)<=exp(sqrt(2/pi) h), gives

    E exp(k sqrt(s)) <= exp(3k²/(4t)+3k/sqrt(pi t)).
    Pr(s>1) <= 8 exp(-3t/4).

For the second bound use the gamma moment at 3t/4. Split at s=1, apply k=2 beta eps on its lower side and the all-quantile bound on its upper side, subtracting 1 from the latter since exp(k sqrt(s))>=1. Thus

    E exp(beta |q-q'|)
      <= exp(beta |n-n'|) [
           exp(3 beta² eps²/t + 6 beta eps/sqrt(pi t))
           + 8 (exp(beta min(2,2 sqrt(2 eps)))-1) exp(-3t/4)
         ].                                                  (ST4)

This is an explicit transport bound on the actual single-link update and its full radial tail. At eps=0 the extra radial factor is exactly one. At regular aligned stars R,R'>=4 the last exponential tail has at least exp(-beta) decay even with the crude radial chord 2. This is a conditional local estimate; neighbouring exteriors change during coupled sweeps. One cannot multiply ST4 across coupled neighbours as if their staples were independent. For t=0 use the exact quantile coupling and diameter 2 for the full link, not division by t. Neither condition of regular stars nor the coupling cost of their centres is yet uniform across actual coarse cells.

## ST4 — signed geometric relaxation, not unsigned influence counting

For an oriented plaquette-link incidence matrix C (entries +/-1, with orientation retained), work in a common regular quaternion log chart U_e=exp(v_e), |v_e|<=delta, including all fixed boundary coordinates in the chart. Consider one free link e with k_e incident plaquettes. At the flat chart origin the derivative of the staple centre's log is

    -1/k_e sum_(p contains e) C_(p,e) sum_(e'!=e) C_(p,e') v_(e').

Indeed cyclically move the selected link to the first position in each plaquette and use q or q^-1 as appropriate; the conditional staple is the inverse remaining word or remaining word respectively. First derivatives of the imaginary log give the displayed signs; at the origin each staple is one and derivative of |S| is zero. Products, normalization away from zero, and quaternion log are smooth on a sufficiently small chart. Their derivatives differ from their origin derivatives by O(delta), with constants depending only on the local inventory. For two input fields v,v' in this chart,

    |R-R'| <= C delta sum_(e' incident) |v_e'-v'_e'|.

Here the summation variable e' denotes neighbours, not the second field. If the shared radial samples have angles O(delta), ST3's angle bound gives their angular difference O(delta²) times the same sum. Taylor's mean-value bound for the log of n z then proves the actual coupled update difference, denoting d=v-v',

    d_e(new) = -1/k_e sum_(p contains e) C_(p,e)
                      sum_(l!=e) C_(p,l) d_l + error_e,
    |error_e| <= C delta sum_(l incident) |d_l|.              (ST5)

Other links unchanged. This is a local regular difference estimate, including the moved centre and common angular noise; not an absolute linearized dynamics with independent noise. It requires both input configurations and actual sampled output angles within the chart. An unsigned sum over the three other links of each staple would lose the signed geometry and does not yield a contraction.

On a fixed finite cell, fix its literal boundary values and choose an admitted gauge chart removing residual flat directions (only gauge transformations preserving the fixed interface are allowed). Write I for free links, B for fixed links. If H=C_I^T C_I is positive definite on this chart, the signed flat update on differences is exactly cyclic Gauss-Seidel for the Dirichlet curl energy |C_I d_I+C_B d_B|². In a rectangular contractible cell with ordinary connected fixed boundary, flat one-cochains are vertex gradients; an anchored forest eliminating all remaining interior gauge gradients suffices. For a base-coordinate wall do not assume the same forest is allowed: retain the actual fixed crossing links and check H on its admitted free chart. Nontrivial flat modes, if present, must remain explicit. No inverse is used on an unverified flat kernel.

For fixed boundary difference, let d_*=-H^-1 C_I^T C_B d_B. The flat error d_I-d_* evolves by H-orthogonal projections M_e=I-e_e (e_e^T H)/H_ee. A full sweep has H-operator norm kappa<1: each factor decreases energy, and equality for a full sweep would imply every row equation already zero, hence zero vector by H>0. By ST5, finite composition and norm equivalence on this fixed cell, whenever both complete sweep trajectories stay in the regular chart,

    ||d_I(new)-d_*||_H <= (kappa+C_cell delta)||d_I-d_*||_H
                             + C_cell delta ||d_B||.        (ST6)

For sufficiently small delta depending on the cell, kappa_delta<1. This is the constructive regular signed relaxation of compatible interiors, with exact boundary harmonic response retained.

There is an exact marginal-preserving finite-sweep cost certificate from ST1. Start with the two stationary conditional cell laws and apply k sweeps. Let p_bad bound the sum of the two conditional probabilities of leaving the chosen log-chart (including the fixed boundary guard); at each intermediate update each marginal is invariant, so union bounds over at most k N_free+1 partial configurations give a bad trajectory probability <=min(1,(k N_free+1)p_bad). If both boundary values are in the common regular chart, the staple centres have angle O(delta), and on the event every partial configuration stays in the chart the sampled relative angles are also O(delta). Choose the regularity constant in ST5 accordingly. On this good event iteration of ST6 and finite-dimensional norm equivalence give D_i<=C'_cell (kappa_delta^k+||d_B||) for the hidden CENTRAL links, in this common chart. The initial difference is bounded on the chart; constants include the Dirichlet extension and equivalence of norms. On a bad trajectory use D_i<=2 N_i where N_i counts those hidden central links. Thus a rigorous, but potentially expensive, upper bound for this particular coupling is

    Phi_i <= exp(beta C'_cell (kappa_delta^k+||d_B||))
       + exp(2 beta N_i) min(1,(k N_free+1)p_bad).            (ST7)

This is an actual finite-cell conditional certificate, not a global rare-event bound. The cost can always also be capped by exp(2 beta N_i). Boundary values outside the chart use the trivial diameter cap or the exact quantile coupling, not ST6. In fixed regular cells with sufficiently small boundary discrepancy, enough regular sweeps give subexponential good-branch cost; the actual bad-branch cost still needs weighted control. Larger physical cells can have kappa approaching one and growing norm constants; no uniform contraction is claimed. A fixed-cell control is not an all-cutoff mass-gap argument.

## Exact remaining max-cut and acceptance

ST1–7 provide a source-valid conditional completion construction and explicit wall/cell costs, including both original posterior marginals and the full local radial tail. The new concrete producer is to bound the ST2 product integral (or its harmonic-overlap / witness-relative CD4 counterpart) on the actual growing P.91 tower. In particular pay the direct fine seam chord, the mismatched wall posterior contribution, and the growing-cell regular harmonic extension and exceptional weighted norm. P.87 signed score variance and actual physical clock may be substantially sharper than ST7's worst chord exponential cap. The terminal neutral compression still needs its own strict physical margin, or bypass through original signed P.408. A0/C, group coverage, source correspondence and independent/kernel acceptance unchanged. Do not claim that exact gluing or a regular single-cell contraction turns either Clay flag true.

[Checker](../../scripts/check_ym_separator_transport.py) locally executed (OPENBLAS_NUM_THREADS=1, timeout 90s): 35,715 exact assertions and 250 numerical controls PASS, local Git blob 101d2957ef387872ea46ad8bf1eb2542ccb77419. Finite Q8 two-cell diagnostic with nonidentical actual wall posteriors: maximal wall match probability 0.9630591631, conservative hidden count-cost independent 12.7365946884 versus glued 1.5802132689. Both complete conditional marginals independently checked. Literal 3-torus x interval face inventory, including last periodic spatial gap, checked. Fixed 4D two-unit contractible cell with one interior vertex, one anchored fixed link and seven free links: exact positive signed curl Hessian, H-orthogonal coordinate updates and exact strict sweep contraction; numerical H-norm 0.809433974. Original quaternion signed update tested on four decreasing log-chart sizes; observed update error quadratic in size. Numerical radial quantile tests use SciPy quadrature and root solving, not exact continuum integration; the analytic stochastic-order proof is separate. Local plot rendered and visually inspected, not claimed a physical measurement. Lean scalar source-written only. No CI, master mutation, full Wilson equilibrium integration, global coupling bound or kernel replay. Both flags false.

### TG107 — coherent universal inhabitation, relative curl and truncated physical transport

[Analytical owner](YMClayP408CoherentCurvature20261213.md). CU1–9 coherent section content across contextual restrictions, exact base-wall relative Hodge quotient with linear L constant, orthogonal curvature ledger and Gaussian reference, explicit nonlinear SU2 gauge chart curvature comparison for delta L small, truncated overlap with source-weighted exceptional norm instead of diameter exponent. Actual growing physical regular cost, weighted exceptional payment and retained neutral margin OPEN; TG106 preserved. 10,805 exact + 72 numerical checks PASS, Agda/Lean source only; both Clay flags false.
