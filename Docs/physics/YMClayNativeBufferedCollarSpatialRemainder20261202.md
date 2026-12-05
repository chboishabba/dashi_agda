# Native conditional spatial comparison: buffered collars, rough sectors and summable remainder on restricted trajectories

2 December 2026. Continues 4765fc36cc2111c02a50530987cc87e7370b5d7c. This is an ordinary mathematical proof cut on the actual one-step original Wilson fibre. It gives full-Haar spatial comparison with a nonzero exceptional floor, and a summable quantum remainder on explicit volume trajectories. It does NOT prove unlimited-volume spatial summability, repeated effective-action stability, the strict infinite-volume quantum coefficient, or the physical A/B/OS terminal. All constants are allowed to depend on the fixed faithful unitary representation, the marked support/derivative caps, and fixed chart thresholds. They are independent of the torus and inverse coupling above a fixed threshold.

## 1. Donor audit and scope

Reopened the actual adaptive collar theorem and relative path/Hessian construction. Checked current #1557 4765fc36, master 57e509d29202b85cbea10964911bd100fa818d81, #1536 133c2e98ad9ac1291e8d42270644c2969cbbcb, #1444 06cf30070cbe4a1c507b124aadebb9fffe3eb5b8, #1551 732ccb66236604720dd677e0c7a7fa286bafb2d7. Targeted donor inspection: BalabanFiniteWeightedInfluencePowerExact consumes an actual weighted row majorant; BalabanLangevinDirectInfluencePaymentRound271Exact requires absolute Hessian domination and a weighted row estimate; YMClayPhysicalCubeDobrushinFromGibbsExact requires an actual uniform relative boundary influence. They do not supply the needed all-sector source estimate. Reuse their valid finite compilers if the source bounds reach their domains; do not claim the estimates below inhabit their full uniform hypotheses.

Use the exact native root-tree Haar chart, 45 free links per coarse root. Periodic root l-infinity distance is denoted d(x,y). Every interaction connects roots at distance <=1. Root balls satisfy |B_r|<=(2r+1)^4, shell cardinality <=80(r+1)^3, uniformly even when periodic wrapping begins. Write beta for the actual one-step inverse coupling.

## 2. Buffered conditional bad-field suppression under arbitrary exterior

An important strengthening of the previous adaptive collar argument is that a fixed unscaled deficit threshold forces the FIRST small-shell radius to occur inside a fixed buffer. This holds deterministically and does not require an unconditional Gibbs tail.

In the stationary chart of the previous note, put D_r=sum free links rooted in B_r d(U_e U*_e^-1), T_r=D_(r+1)-D_r. The affected action after linear subtraction obeys a D_r-b T_r <= A_r <= b(D_r+T_r), a=1/384, b=25. At each r the conditional probability, given its entire exterior, of beta D_r>=u and T_r<=delta D_r (delta=a/(4b)) is <=exp[-a u/4+C |B_r|]. This follows by the same full-Haar numerator/denominator comparison and one-link Laplace ratio proved in the adaptive collar note.

Fix any theta>0. Select an integer R0 sufficiently large that theta(1+delta)^R0>90(2R0+1)^4 (exponential beats polynomial). If a marked free link has d(V_e)>theta, D_0>theta. If there is no small shell for r=0,...,R0-1, then D_R0>theta(1+delta)^R0, contradicting d<=2 on each of at most 45|B_R0| links. Hence a first small shell occurs at r<R0 (including small tori where saturation occurs earlier). Condition now on the entire exterior of B_R0, arbitrarily. For each possible first radius, the event is contained in {beta D_r>beta theta, T_r<=delta D_r}; use the conditional estimate given exterior B_r and then the tower property, because r<R0. Thus

  P(d(V_e)>theta | exterior B_R0) <= C_theta exp(-a theta beta/4),

for every exterior, in the regular conditional kernel defined by the positive finite Haar density. C_theta can be enormous but is finite and volume independent. The buffer size is independent of beta. This is a genuinely conditional estimate, unlike the previous unconditional one-point tail.

There is also a local-background version without an actual global saddle. Use the piecewise reference J(W). The previous exact affected action bracket is

  D_r/48-30T_r-480 eta_r |B_r| <= A_r
      <=30(D_r+T_r)+1350 eta_r |B_r|,

where eta_r need only majorize d(J_p) on affected and anchored faces, all anchored within B_(r+1). This follows from the same path and product inequalities without looking at any other coarse plaquette. With delta=1/5760, the conditional bound is exp[-beta theta/192+1830 beta eta_r |B_r|+C|B_r|] on the small-shell event. Choose R0 by the same growth test with this delta and theta. Take a fixed eta0>0 small enough that 1830 eta0(2R0+1)^4<=theta/384. If every coarse plaquette required by J in the buffer is <=eta0, the same argument gives

  P(d(U_e J_e^-1)>theta | W, exterior B_R0) <= C_theta exp(-beta theta/384).

No hypothesis on W outside a fixed enlarged buffer. This is not a uniform saddle expansion on rough W. It is a conditional local tail around J on smooth patches. The thresholds are very conservative; no quantitatively useful physical calibration is claimed.

## 3. Sparse mixed bad blocks on the actual joint fine/effective source

Fix a sufficiently small convex good-link exponential chart about J (or the stationary field when globally small-curvature); choose theta small enough that d(V)<=theta implies membership in the chart. Define a bad root x as either (i) some coarse plaquette in its fixed enlarged R0 buffer exceeds eta0, or (ii) some free link at x is outside the chart around J. Case (ii) with no (i) has uniform conditional probability <=q_l(beta)=45 C_theta exp(-beta theta/384) given W and the entire exterior of B_R0(x). Choose the buffer radius R>=R0+2 to contain all coarse witness anchors and free collars.

For the original SU2 Wilson source on the previously proved reflection-compatible chessboard domain, the literal pushed-forward effective coarse law satisfies the earlier sparse marked coarse-plaquette inequality: for j DISTINCT plaquettes with deficit >=eta0, probability <=q_c(beta)^j, with q_c=min(1,4 exp[-kappa_beta(eta0/16)]). Here kappa is the previously established original fine chessboard rate; for each fixed eta0, q_c decays exponentially for sufficiently large beta (the pressure correction is logarithmic). This input is not an assumption of independent plaquettes and is not extended to every group by this proof.

Take m specified distinct bad roots. Greedily select k>=ceil(m/(4R+1)^4) roots with pairwise distances >2R: each selection removes at most (4R+1)^4 roots. Their buffers are disjoint. For any assignment of the selected roots into coarse-rough roots and fine-bad-but-coarse-good roots, condition on W. On the latter subset the conditional fine probabilities multiply as upper bounds by successive conditioning on each free collar exterior (other marked centers lie outside it). On the former subset union over a bounded number L_R of possible coarse witnesses per root; disjoint buffers guarantee distinct coarse witnesses, even if their plaquettes share some links. Integrate W using the actual coarse sparse law. Summing assignments gives

  P(all m specified roots bad)
   <= min(1,(L_R q_c+q_l)^ceil(m/(4R+1)^4))

when L_R q_c+q_l<=1; use 1 otherwise. This is a sparse joint bound for the full actual fine-plus-coarse probability law, with coarse roughness and conditional fine roughness combined. It does not require a globally smooth coarse configuration (an event that can have small probability at large volume).

The same argument with the stationary conditional tail alone gives sparse bad-link root bounds on every fixed globally small-curvature W for every fixed compact connected simple group with faithful unitary representation. For l-infinity nearest-root paths, at most 80 choices per step. Thus a connected bad-root path of n distinct sites starting in X costs at most |X| (80 q_eff)^n, with q_eff=(L_R q_c+q_l)^(1/(4R+1)^4). Sum n>=d when 80 q_eff<1. This is an actual exceptional spanning-event estimate. It does not assert covariance cancellation outside those events, or domination of all terms of a polymer expansion by those paths.

## 4. Actual full-fibre local spatial covariance with exceptional floor

Let F,G be bounded smooth local functions of the free links at fixed W. Suppose fixed finite support caps (diameters bounded; coefficients and first chart derivatives uniformly bounded), and support distance d. The raw original coarse scores s_h and s_k have these properties: each fixed coarse direction touches a bounded finite set of selected crossings, and only incident plaquettes contribute. For sufficiently separated marks take B_r centered at the support of F, with F a fixed distance from its center, G outside, and r>=a fixed support-dependent constant. Use r<=min(floor(d/3),floor(beta)) after allowing a fixed additive support constant. The boundary shell means just the exterior free links touching plaquettes affected by the interior; its cardinality is O((1+r)^3), or the coarser O((1+r)^4).

Two settings:
(a) W globally in the fixed small-curvature domain of the actual stationary field. Use charts about that field and its unconditional local exponential tail (or section 2's stronger conditional one).
(b) W only smooth, with coarse plaquettes <=eta0, in B_(r+R0+3); use J charts. Every interior or boundary link has its own R0 buffer inside the smooth patch. Section 2 gives the same one-link exponential exceptional probability, with no restriction on W elsewhere. Shrink eta0 further as needed for local Hessian coercivity.

Condition the full Haar law on its actual exterior z of B_r. When the boundary is in the good chart, restrict the interior to the Cartesian product of the same chart boxes; denote its normalized expectation by E_good,z. This is a fixed domain, not a moving indicator. In either setting the interior chart potential, with good boundary fixed, is uniformly strongly convex for sufficiently small fixed box and sufficiently large beta. To see this in (b), at J differentiate the local relative path inequality on rows rooted in B_r with tangent zero outside. The affected plaquette derivatives control the interior tangent squared norm uniformly. The trace pairing remainder is bounded by C times local reference curvature times the squared tangent norm using bounded local second derivatives. This gives a positive Hessian bound at zero interior and zero boundary. Bounded local third derivatives and bounded incidence preserve the bound when all affected interior and boundary coordinates are in the fixed small box. The other exterior coordinates do not occur in any affected plaquette. The Haar log Jacobian is a bounded diagonal correction, absorbed for large beta. Setting (a) follows in the same way from the relative stationary bound. Uniform off-diagonal Hessian row and column sums are O(beta) with finite range one.

Apply the previous weighted Neumann-gradient covariance proof on this interior box: for local smooth f,g its covariance is bounded by C beta^-1 exp(-alpha distance) ||grad f||_2 ||grad g||_2. In particular interpolate the boundary chart coordinates from zero to their actual good values along straight coordinate segments. The change in E_good,z[F] is the integral of covariance with minus the boundary action derivative. Each boundary site contributes a source whose interior gradient has bounded local support and magnitude O(beta), independent of volume. The distance from F to that support is >=r-C_support. Sum over the boundary shell to obtain

  |E_good,z F - E_good,0 F| <= C (1+r)^4 exp(-alpha r).

This constant is independent of beta for fixed smooth mark norms, including the raw scores. The full conditional expectation m_F(z) differs from E_good,z[F] by at most 2||F||infty P(interior bad|z), by the exact decomposition of the conditional expectation. On rough boundaries use the trivial difference bound 2||F||infty relative to the constant E_good,0[F]. Integrate the error over the actual exterior law; the tower property converts the bad-interior term into the actual probability of any bad interior link, and similarly bound the boundary event by a union bound. At most C(1+r)^4 individual links are charged, each with exponential-in-beta bad probability in the stated domain. Hence

  E|m_F(z)-E_good,0 F|
    <= C (1+r)^4 [exp(-alpha r)+exp(-c beta)].

Since G is measurable with respect to that exterior, Cov(F,G)=E[(m_F(z)-E_good,0 F)(G-EG)]. This proves the actual untruncated conditional covariance estimate

  |Cov_beta,W(F,G)| <= C [exp(-a d)+exp(-b beta)]

after choosing r as above, absorbing polynomial factors into smaller positive exponents and increasing C for small separation. If a torus is too small for the ball, either the chosen d makes r small enough or the near-distance trivial bound applies. There is no infinite volume global good-event bound anywhere. The exponential-in-beta floor is independent of d, so it is NOT a spatial mixing estimate at fixed beta on unrestricted volume.

In setting (b) the patch may fail to be smooth. Average the conditional covariance over the actual effective coarse law of the SU2 original source, using the sparse coarse curvature inequality for individual coarse plaquettes. The patch contains at most C(1+r+R0)^4 coarse plaquettes. Its rough probability is <= C(1+r+R0)^4 q_c(beta). On that event use the raw mark covariance bound 4||F||infty||G||infty. Since r<=beta, q_c exponentially decays at fixed eta0 and R0, this changes only constants/exponents in the floor:

  E_{W ~ actual pushforward} |Cov_beta,W(F,G)| <= C [exp(-a d)+exp(-b beta)].

The mark functions may depend on W through the raw scores, provided the uniform local fine-link support/gradient and boundedness caps hold for all W (they do for fixed-support unit Wilson scores). This averages the actual constrained connected score, with rough coarse fields retained, but NOT the classical/quantum saddle decomposition at rough W. It also does not bound Cov_W(E[F|W],E[G|W]), the surviving coarse-law term.

## 5. Spatially summable quantum remainder on a calibrated restricted class of volume trajectories

On globally small-curvature W use the previous full-Haar stationary IBP theorem for unit local coarse directions h_x,k_y at roots x,y:
  |R_beta(x,y)|<=C/beta,
  R_beta=D_xy Gamma_beta-beta D_xy s_*-D_xy L.
Its constant is uniform in positions, W and volume. At separated roots the direct second derivative of the raw Wilson action vanishes, and the exact effective Hessian is minus beta² times the connected raw score covariance. Section 4 gives its actual bound with a floor. The classical Schur and first quantum Hessian themselves are exponentially local uniformly by the actual saddle inverse and fixed connected contraction proof. Thus, for beta>=beta0, enlarging constants to include neighbouring roots,

  |R_beta(x,y)| <= C min(beta^-1, beta² [exp(-a d(x,y))+exp(-b beta)]).

This is a derived joint distance/coupling estimate, not merely the previous pointwise expansion. Let q>=0 fixed, and sum over y with polynomial weight (1+d)^q and the bounded coarse-link/color multiplicity per root. Set L=ceil((8/a) log beta), enlarging if necessary. The near part costs C beta^-1 (1+L)^(4+q). For the decaying far part use exp(-a d)<=exp(-a L/2)exp(-a d/2), and the uniform shell growth bound; hence it costs <=C_q beta^-2. The exceptional floor costs at most C_q beta² M^(4+q) exp(-b beta). Consequently

  sup_x sum_y (1+d)^q |R_beta(x,y)|
   <= C_q [ beta^-1 (1+log beta)^(4+q)
            + beta^-2 + beta² M^(4+q) exp(-b beta)].

In particular the weighted row remainder tends to zero uniformly on every polynomial-volume trajectory M<=beta^K with fixed K, and on the more restrictive exponential-volume class M^(4+q)<=exp(b beta/2). Equivalently the row truncated to distance <=Rmax has the same bound with M replaced by 1+Rmax up to a constant; this is valid in arbitrary larger tori. These are actual spatially summable remainder estimates on their explicitly restricted domains. They do not establish an unweighted row bound uniform in all M for each fixed beta, let alone an exponential-weighted norm in that unrestricted setting. The physical UV/IR trajectory usually needs lengths growing exponentially with inverse coupling; the constants obtained here are not shown sufficient for that physical calibration. Do not feed this into an existing uniform-in-volume RG compiler without checking its volume and weight domain. Also the expansion used here is valid at globally small curvature, not arbitrary W. Section 4's averaged rough-background covariance does not establish the same rough-background remainder estimate.

## 6. Exact remaining max-cut and acceptance

The new source results are (i) buffered arbitrary-exterior conditional bad-link bounds, including locally smooth patches of globally rough W; (ii) sparse mixed fine/coarse bad roots on the actual joint SU2 source, with explicit dependence on the prior chessboard applicability; (iii) actual full-Haar conditional covariance spatial comparison with an exponential-in-beta floor, including averaged rough backgrounds; (iv) spatially summable one-loop remainder on restricted volume trajectories. All of these retain actual native Haar/Wilson ownership, not a generic source socket.

To remove the floor, need a spatially localized comparison of rough-collar effects themselves, e.g. an actual disagreement coupling or defect/connected-polymer decomposition with proof that all remainder terms connect the marked supports. Sparse bad paths do not imply this cancellation, and weak central mixing is not automatically a full weighted boundary influence criterion. Need actual repeated effective-action stability including local/nonlocal generated interactions and rough-background decomposition; the finite-range original Wilson derivative and collar bounds are not invariant by fiat. Separately certify the actual infinite-volume low-momentum polarization second moment (prior finite rational sign and numerical quadrature are insufficient). Only then can the actual coupling history, physical UV/IR scale and normalized A residual and B surviving coarse-law decay be addressed through existing consumers. H2/H3/C/H5/H6 remain genuine continuum/physical obligations. Both Clay flags remain false.

Executed exact finite regression scripts/check_ym_native_buffered_collar_20261202.py (0f36832005f32d6efe6d17f56646754e814a13b7): 375 periodic ball, shell and disjoint packing assertions; 3072 exact rational collar subtraction and mixed-event combinatorics assertions; total 3447 PASS locally. This is finite geometry/algebra only, not a continuous Haar numerical integration, chessboard proof or verification of the analytic covariance arguments. Ordinary mathematical source proof written pending independent review and Agda formalization; no Agda executable in current container, no CI, no new postulates, no Clay promotion.
