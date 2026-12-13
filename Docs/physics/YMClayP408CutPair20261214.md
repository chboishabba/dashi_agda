# TG128 — restore only the temporal plaquettes at the reflection cuts

14 December 2026. DASHI, ChatGPT-assisted. Entry #1589 db36b38f8. Reuse [TG65–68 and BC5](YMClayP408RetainedBridgeAmplification20261210.md), [P.408 witness-scaled crossing](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [P.8.3 and P.9.1–2](YMClayTerminalSlabSameHCurvature20261204.md), [TG101 endpoint cap](YMClayP408EndpointSwapPurity20261213.md), [TG127 SC3–10](YMClayP408ShiftedScore20261214.md). Wilson DOI 10.1103/PhysRevD.10.2445, Osterwalder–Seiler DOI 10.1016/0003-4916(78)90039-8, Lüscher DOI 10.1007/BF01614090. Preserve donor, JMD and reviewer provenance. The new step is to isolate the entire restoration in two reflected pairs of time layers, including centering and a quantitative first-cycle calculation. This is an alternative to integrating the homogeneous spatial tangent. No equality of the two intermediate laws is used.

## CP1. Exact decoupling on an interacting interior

Keep TG68's site-reflected period 2T and endpoints S at 0,T. All marked paths and reflected partners are a positive physical distance inside their respective halves. Take real U=h0−2h2+h4, W=(h0−h4)/2, or the admitted oriented direct sum with actual reflected conjugation. Work with the same fixed calibration. At isotropy the two first differences X=h0−h2 and Y=h2−h4 have midpoint W and difference U. Thus by BC2 their reflected norms give

    N_U=E_j,   N_W=D_j+E_j/4,
    N_F=Cov(F,Theta F)=Var(E[F|S]).                           (CP1)

The last identity uses conditional independence of the reflected open halves. At isotropy the means of the contrasts vanish by translation. We do not need a comparable identity between W and the middle placement contrast at intermediate couplings.

Keep ALL spatial plaquettes at beta and ALL temporal plaquettes except those in the four steps incident to S at beta. On each exceptional step the crossing temporal plaquettes are indexed by the spatial links of the three-torus. Retain beta on a spanning tree and put the chord couplings at zero, with matching trees for the two reflected steps at each cut. At every stage the full finite periodic measure is normalized once and is reflection symmetric. The interpolation uses actual Wilson weights with inhomogeneous couplings. The physical law at its end is unchanged.

Integrate the temporal links of each such step. For fixed spatial slices these are independent Haar gauge variables before weighting. Normalizing each one-edge Wilson kernel by its trivial coefficient costs only a configuration-independent scalar. P.9.1 deletes leaves one by one, hence the integrated interface kernel on each tree is identically one. S is now independent of the two interiors and the interiors are independent of each other. This remains true for their complete gauge-invariant internal path marks. Consequently N_U=N_W=0 exactly, for arbitrary interior interactions and without a thermal trace bound. The uncentered squares need not vanish.

## CP2. Finite signed increment with no near-mark products

Restore one chord on one side of one cut together with its reflected chord. Run each from zero to beta in ceil(beta) equal steps (beta>0). For one step let P,P' be the old and new probabilities, C the sum of the two normalized real traces, and

    w=dP'/dP=exp(h C)/E_P exp(h C),    0<h<=1,   |w−1|<=exp(4)−1.

For each real F set c_F=(E_P F+E_P' F)/2 and F°=F−c_F. Reflection gives the same center for its partner. The exact change is

    N'_F−N_F = E_P[(w−1) F° Theta F°].                       (CP2)

The two uncentered products about c_F contain identical squared half-shifts of the mean. Using only the old mean instead adds |E_P' F−E_P F|² to the right side. This term has no fixed favorable effect on a difference of two Gram entries. For complex components take the Hermitian expression and sum.

With epsilon=D_beta/16 held fixed on a putative positive late witness, R=(N_U+epsilon)/(N_W+epsilon), the exact finite difference is

    R'−R = E_P[(w−1)(U° Theta U° − R W° Theta W°)]/(N'_W+epsilon).   (CP3)

R starts at 1. At the isotropic end R>=1/4 implies E_j/D_j>=13/60. Equivalently, without any intermediate ratio use the linear signed sum

    E_j−delta D_j =
      sum_steps E_P[(w−1)((1+delta/4) U° Theta U° − delta W° Theta W°)].  (CP4)

This last equality uses the exact forest start. Both marks use the same probability and likelihood in each summand. No differentiation of moving conditional marks, no claim that intermediate N_W−N_U/4 is positive, and no omission of the two contact terms of SC6 on its different path. Here every changing factor is separated from both marks. There are 2(2 V_s+1) ceil(beta) steps for V_s spatial vertices. This count is by the 3 V_s spatial links minus V_s−1 tree links, at each of two cuts.

## CP3. Eliminate the fast sector for the complete increment

Apply SC10 separately under each P with the SAME two marks in the signed pairing. That proof needed finite range, conditional projections, and support separation, not uniformity of plaquette couplings. Choose the final grid's time seams to include the changing cut by cyclic translation. Its spatial walls may be chosen arbitrarily. Conditional on that grid Q the two reflected rows lie in separate open cells or are fixed, since all outgoing links at cut bases are retained. Thus, writing C=C_++C_−,

    Q(w−1) = (Q exp(h C_+))(Q exp(h C_−))/E_P exp(h C) − 1.    (CP5)

These are conditional functions with the same actual grid coordinates, not independent random variables. Each depends only on the retained row or its one incident cell's boundary. In the shifted-grid notation of TG127 the contribution for F differs from

    E_P[ Q(w−1) (B F°) (B Theta F°) ]

by at most 4(exp(4)−1) exp(−2n sqrt(eta)) ||F°||². Do not commute B with reflection. With positive physical buffers, polynomial raw caps and beta=O(log(1/a)), TG127's n of order log³(1/a), eta=log^(-2)(1/a) pay the entire CP4 sum to every mesh power at fixed physical period. CP3 also follows on the stated positive inner witness calendar by N'_W+epsilon>=epsilon and the raw upper on R. No division by a vanishing intermediate contrast. Take the mesh limit before the late-period limit. The surviving score is a bounded two-cell likelihood on the shared grid even for the full calibrated mark response.

## CP4. A larger already-paid interface at full beta

There is a uniform bypass of some cycle updates. On a cubic spatial torus of side N choose one longitudinal direction, keep ALL longitudinal rows, and keep a transverse spanning tree in each of floor(N/L) planes spaced at least L apart cyclically. Use L=ceil(log³(1/a)) for the usual growing spatial side, requiring N>=L. This keeps N³+floor(N/L)(N²−1) rows per interface. Conditional on the gauge vertices at these planes, all intermediate longitudinal gauge paths are private. By P.16–17 their factors lie in [1−e_L,1+e_L] with

    e_L=C_G beta^(dim G/2)(1−c_G/beta)^(L−2)

on the inherited large-beta calendar. This includes a return path to one plane. After replacing these factors by 1, each transverse forest integrates to 1 exactly. With J=N² floor(N/L) the one-interface weight lies between (1−e_L)^J and (1+e_L)^J. This is not a multiplication of cycle estimates on shared edges. The four-interface density ratio relative to the decoupled interior and wall law, after normalization, lies between exp(±4J log((1+e_L)/(1−e_L))). Thus the starting centered Gram is superpolynomially small for polynomially capped marks. The same holds at any subordinate activation: deleting a longitudinal edge breaks that path into pendant trees, and partial transverse trees are forests. Choose a spanning tree inside this connected skeleton. Its aggregate CP4 change through the skeleton is therefore paid, without assuming favorable signs of individual steps. The other transverse links create shared cycles, where the private-path argument stops.

## CP5. First genuine plaquette chord in defining SU(2)

Return to the exact tree start for this local calculation. Choose a tree containing three sides of a spatial plaquette. Add the fourth side at coupling t together with its reflected partner at only one cut. Strip all pendants. Write X for that cut's plaquette holonomy, Y for the adjacent interior plaquette, chi=Tr_f. By P.16 with three edges at beta and one at t, the normalized interface has expansion

    1 + t a chi(X) chi(Y) + O(t²),     a=lambda_f(beta)^3/4.

Indeed d k_t/dt at zero is chi/2 and its fundamental convolution multiplier is 1/4 by character orthogonality. The other three normalized kernels have probability mass one, so the Taylor remainder is uniform in holonomies by differentiating just the varied edge. Under the starting independent law let v_F=Cov(F,chi(Y)). The conditional predictor given S changes by t a chi(X) v_F+O(t² ||F||_infty), by the normalized quotient. Its variance removes the varying mean. Hence

    N_F(t)=t² a² Var(chi(X)) |v_F|² + O(t³ ||F||_infty²).       (CP6)

The scalar variance is genuinely present. Conditioning on all other links of the standalone cut slice, one raw link has Haar density bounded by C(1+beta)^(3/2) by the TG101 maximum-ball proof. Its plaquette trace under Haar has bounded density on [−2,2] by the unit quaternion marginal, also after translation or inversion. Thus conditional probability in an interval of radius c(1+beta)^(-3/2) about any value is <=1/2 for sufficiently small c. This gives Var(chi(X))>=c'(1+beta)^(-3). No independence of plaquettes is used. The signed CP4 coefficient is exactly the same scalar times (1+delta/4)|v_U|²−delta |v_W|². The remote covariances are on the interacting open interior. A lower bound for the local scalar alone cannot settle their competition. Nor may CP6 be summed over chords as if all later cycles were unicyclic.

## CP6. Simultaneous first response, including shared tree routes

For any spanning tree at one cut, let e index the missing chords and l_e the number of tree edges in its fundamental cycle. Vary their couplings as t d_e with fixed d_e>=0, reflecting the same changes. At zero only ONE insertion survives per first derivative. CP6 therefore has the following simultaneous version, with no orthogonality assumption on the cycles. Write X_e,Y_e for the corresponding ordered loop holonomies and

    z_e=d_e lambda_f(beta)^l_e Cov(F,chi(Y_e))/4.
    lim_(t down to 0) N_F(t)/t² = Var(sum_e z_e chi(X_e))
                              >= c (1+beta)^(-2) sum_e |z_e|².   (CP7)

The limit is at finite volume; no uniform many-chord remainder is used. For the lower bound color the chords by plaquette conflict in the three-dimensional cut, using at most 13 colors by degree. Given all but one color, the free links are independent and each loop contains only its OWN chord among all non-tree links. Thus the conditional variance is a sum over that color. Each conditional link is a unit quaternion with density proportional to exp(r x_1), 0<=r<=4 beta in rotated coordinates, and its loop character is twice a unit linear functional. For r>=2, the axial variable u=r(1−x_1) has density proportional to exp(−u) sqrt(u(2−u/r)) on [0,2r]. Both [1/4,1/2] and [1,3/2] have probabilities bounded below by positive constants, by comparison with the integrable upper exp(−u)sqrt(2u). Independent copies give Var(x_1)>=c/r². Each transverse second moment is E[1−x_1²]/3>=c/r by the first interval, with zero cross covariances by symmetry. For r<=2 compare to Haar by bounded density ratio. Sum the color inequalities and divide by 13. This proves CP7, also sharpening the single-cycle floor. It does not turn a lower bound for each positive Gram into a lower bound for their signed difference.

## CP7. Two chords with a shared path

Take two fundamental cycles sharing a tree path of L>=1 edges, with the other two paths internally disjoint from each other and that path. Orient all three between the branch vertices. Integrate pendant trees and private path interiors as in P.9.1. Align the two shared-path holonomies to identity by independent endpoint frame changes on the two slices. Denote the remaining path holonomies by a,c on the cut and b,d on the adjacent slice. With both varied chord couplings at zero, let K_1,K_2,K_12 be first and mixed partials of the normalized interface. Write r_i=lambda_f(beta)^(l_i−L). Then

    K_12 = r_1 r_2 [P + lambda_adj(beta)^L (Q−P)]/4,
    P = chi(a c^−1) chi(b d^−1)/4,
    Q = chi(a)chi(b)chi(c)chi(d)/4
        + (4/3) (vec a dot vec c)(vec b dot vec d).             (CP8)

Here vec denotes the imaginary quaternion part. Indeed differentiation leaves the product chi(a h b^−1 k^−1) chi(c h d^−1 k^−1) integrated against k_beta^{*L}(h k^−1) dh dk, times r_1 r_2/4. At fixed h the k dependence lies in fundamental tensor fundamental, hence only the singlet and adjoint by the [SU(2) Clebsch–Gordan rule](https://pdg.lbl.gov/2024/download/db2024.pdf#page=266). The convolution retains the constant and multiplies the other part by lambda_adj^L. Independent h,k Haar gives P by two Schur contractions. Setting k=h gives Q after averaging the common three-dimensional rotation, since its first moment vanishes and its second contracts the two dot products with factor 1/3. Thus the shared-path correction relative to P is bounded by 2 r_1 r_2 lambda_adj^L by |chi|<=2. P itself need not equal the product of separate cycle means.

At fixed cut variables, let bars and covariances be over the unperturbed interacting interior. The mixed predictor derivative is exactly

    Cov(F,K_12) − bar K_1 Cov(F,K_2) − bar K_2 Cov(F,K_1).

Both quotient terms survive. For nonzero chord couplings retain the exact two-path product in the integral and use the current tilted law with K_i/K and K_12/K inside this formula. The two-channel truncation in CP8 applies only to the derivatives at zero. No extrapolation of the adjoint estimate to fully occupied short cycles.

Next isolate the short shared-path terms in the full chord inventory, including higher representations and both normalized predictor corrections. The decisive open term is the aggregate signed CP4 response on the remaining shared-cycle interfaces, relative to D_j. B2/L5 remains open. A0.1, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Checker](../../scripts/check_ym_cut_pair.py) passed 17,492 exact checks on finite inhomogeneous positive transfers, Q8 Haar trees and cycles, cyclic skeleton geometry and binary tetrahedral shared-path contractions. The stale-center control failed in 32 cases as predicted. Finite controls only. No continuous Wilson integration, kernel replay or independent acceptance.
