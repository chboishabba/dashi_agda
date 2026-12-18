# TG136 — square-exponential posterior concentration and bipartite score cancellation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 e215d8861e323a3d2cc9266a301fc54e174cdf6e, 724 commits, mergeable at entry. Re-audit TG94, TG124–135 and related PRs #1536, #1444, #1557, #1597, #1567. Use [TG135 RP1–9](YMClayP408RecursivePressure20261214.md), [TG134 IO1–10](YMClayP408InnovationOrbitScore20261214.md), [TG130 CH2, CH5–8](YMClayP408CutHeat20261214.md), [TG131 SP2–7](YMClayP408CutPressure20261214.md), [TG132 HJ6](YMClayP408CutHeatJets20261214.md), [original all-set moment §3 and even-period supplement](YMClayTerminalAllGroupUniformMarkedUV20261204.md), and [BC5](YMClayP408RetainedBridgeAmplification20261210.md). Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090, Hall DOI 10.1006/jfan.1994.1064; axial free-box comparison follows Chatterjee DOI 10.1016/j.jfa.2016.04.032 as in TG135. Classical Chernoff, positive subset expansion, Peter–Weyl/Schur orthogonality, bipartite graph parity and conditional variance retain ordinary attribution. New DASHI deductions: remove the RP6 clipping logarithm by actual joint square-exponential moments, and use the complete square representation matching to remove the degree-five score remainder on the admitted lattice. Preserve donor, JMD, meta-introspector and reviewer provenance. No new compulsory criterion.

## BP1. Audit the selected dynamic producer

TG135 RP8 already pays the WHOLE upper HJ6 heat interval, not just TG134's common mixed part. RP9 already integrates the observed character Gram on the next segment, retaining both marks' conditional face covariance squares on the same posterior. The individual direct and mixed derivative terms above the RP8 threshold do not need independent bounds. Below it, RP9 and TG124 Laurent, TG125 near-band, direct P.408 and other admitted routes are alternatives. B2/L5 remains the sole selected dynamical producer: a common positive witness-relative BC5 margin or another sufficient original physical attenuation estimate. Do not relist TG94's B1/B3 same-source adapters as wholly absent; their scoped construction is present. #1536 and #1557 are closed; #1444, #1597, #1567 are open, and inspected head metadata and source scope do not furnish the missing physical margin. This is not independent acceptance of their results. A0.1 source applicability, A0.2/C1 reconstruction, G1 and V1/V2 remain as scoped. Both Clay flags false.

## BP2. Actual joint square-exponential cost, no clipping logarithm

Use RP's defining SU(2), even nonaliased rectangular periodic calendar, B=log beta, epsilon=B/L, L=floor(alpha (beta/B²)^(1/7)), n cut links and m=n epsilon. For X_P=beta d_P, 0<=X_P<=2 beta. The original all-set moment on distinct faces is

    E exp(kappa sum_(P in S) X_P) <= A^|S|

with kappa,A fixed positive constants (A>=1). For sufficiently small fixed c>0 and x in [0,2 beta],

    exp(c x²/beta)-1 <= (c x²/beta) exp(c x²/beta)
                      <= (C/beta) exp(kappa x),

since c x²/beta<=2c x and sup_(x>=0) x² exp(-(kappa-2c)x)<infinity. Expanding the product of 1 plus these nonnegative terms and applying the original all-set moment to each subset gives

    E exp((c/beta) sum_(P in S) X_P²)
       <= (1+C A/beta)^|S| <= exp(C' |S|/beta).        (BP1)

No independence or tilted moment assumption. For deterministic S with |S|<=4m, the probability that sum_S X_P² exceeds K m is <= exp(-c' m/beta) for sufficiently large fixed K. Thus the large-coordinate part of any unit weight w in RP6 has absolute size O(sqrt(m)), after centering by original means (the latter squared norm on S is O(m) by the first moment). The set S={P:|w_P|>1/(2 sqrt(m))} is deterministic for each w and has size <=4m. Keep RP6's small-weight pressure estimate, which already has threshold C sqrt(m) at rate exp(-c m). Their union gives

    P(|w dot (X-E X)|> C sqrt(n epsilon))
       <= C exp(-c n epsilon/beta).                   (BP2)

All constants uniform for deterministic unit w. No simultaneous probability bound over every w. The removal is B from the directional threshold, B² from the covariance cost, not a better polynomial beta exponent.

For every fixed observed y, including prefixes, the posterior likelihood relative to the original law is <=exp(C n z^4), z=exp(-3t), q=n z^8. In the window q<=n^theta for any fixed theta<1, n z^4=sqrt(n q)=o(n epsilon/beta) on the logarithmic calendar. For a direction chosen after fixing y use BP2 for that fixed direction and the likelihood bound. Since ||X-E X||<=C beta sqrt(n), its exceptional contribution to the second moment is negligible uniformly. The posterior covariance therefore satisfies

    ||Cov(X|y)||_op <= C n epsilon.                   (BP3)

This is an improvement of RP7 on exactly the same original posterior. It is not a summable physical susceptibility or a conditioned-mark estimate.

## BP3. The fifth-order support does not exist

On the admitted even spatial torus of growing side lengths >5 the nearest-neighbor graph is simple bipartite, and every cycle of length four is an elementary square (no wrapping short cycles). In CH7's polymer weight the nontrivial one-edge kernel has zero Haar mean at a leaf, including after a derivative in y_e. Hence a nonzero connected edge support has minimum degree >=2. With at most five edges it contains a cycle of even length, necessarily four. A fifth distinct edge either creates a leaf or joins two vertices on that square. In the latter case bipartiteness permits only pairs already adjacent in the square, excluded by simplicity. Thus the only possible nonzero supports of size <=5 are the squares.

More strongly, on a square the two-valent vertex Haar integral forces the representations of the two incident edges to be equal, using the literal adjoints for reversed orientations. All four carry one common nontrivial SU(2) irrep. With heat eigenvalues l(l+2), l>=1, and z=exp(-3t), the fundamental common irrep gives z^4 chi(x_P) chi(y_P), as in CH5. The next common irrep has exponent 32/3, not 3+8/3. The higher-irrep sum including a fixed y derivative is O(z^(32/3)): character suprema and generator norms grow polynomially in l and the heat series converges uniformly for z bounded away from one. This is exact Schur selection on the support, not replacement of the raw plaquette by its mean.

In the CH7 deletion ratio for a differentiated e the quotient of deleted-graph factors is independent of y_e, uniformly 1+O(z^4) for a fixed square by the deletion estimate. Its square contribution correction is O(z^8). All connected supports of size >=6 have derivative cost bounded by the convergent geometric expansion, O(z^6) per e; the log derivative denominator introduces only O(z^8). Consequently

    D_e log r_x(y)
       = z^4 sum_(P contains e) chi(x_P) D_e chi(y_P)
           + O(z^6),                                  (BP4)

uniform in x,y,e,n. The same proof on arbitrary induced edge inventories uses only completed squares. This sharpens RP5's O(z^5); no claim about odd or short tori, nonfundamental gauge groups, or low observation heat times.

## BP4. Pay more of the total upper heat integral

As in RP8 retain the same actual predictor f=E[F|raw cuts], N=N_F(t), J=J_F(t). The common flat part of chi(x_P)=2-2X_P/beta disappears in the conditional covariance. Bounded incidence makes the observation character derivative matrix uniformly bounded in operator norm. Conditional Cauchy in the actual gradient direction, BP3 and the full squared norm of BP4's error give

    J_F(t) <= C (q epsilon/beta² + n z^12)
                         (N_F(0)-N_F(t)).             (BP5)

Use the posterior variance of f, NOT the raw mark. CH2 gives N'=-2J and N(infinity)=0. Choose

    q_new=beta^(15/7)/B²,  t_new=(log n-log q_new)/24.

At t_new, q_new epsilon/beta²=O(B^(-5/7)); n z^12=q_new^(3/2)/sqrt(n). Both coefficients decay exponentially in auxiliary t, at rates 24 and 36. Thus

    N_F(t_new) <= C [B^(-5/7)+q_new^(3/2)/sqrt(n)] N_F(0).

Compared with RP8 q_old=beta^(15/7)/B^4, this permits a factor B² greater q, paying an additional (log B)/12 of heat time as beta grows. On the slow-witness calendar E_j=O(D_j) the signed integral above t_new is o(D_j), mesh first. No direct or mixed subterm estimate is needed there, and no physical time acceleration is implied. Use the better valid cutoff at finite meshes.

## BP5. Extend the exact paired face response to theta<1/3

Put q_0=n^theta, 0<theta<1/3, t_0=(1-theta)log(n)/24. Then q_0>q_new at sufficiently large n. Write c_P(y)=Cov(f,X_P|Y=y) on the original posterior and A=-2 z^4 sum_P c_P grad chi_P(y)/beta. By BP4 the residual squared L² norm is <=C n z^12 N(0). Its integral from t_0 to infinity is O(N(0) n^((3theta-1)/2))=o(N(0)). Cauchy against the full gradient in CH2 and this residual now pays replacement of J by E|A|² on the intermediate interval, with absolute integrated o(N(0)) error.

The existing RP9 deletion of the edges of each incident square pair costs O(z^12 N(0)) per pair. There are O(n) pairs by incidence. This integrated error also tends to zero for theta<1/3 (previously the O(z^5) score remainder imposed theta<1/5). The RP9 Haar Gram is unchanged: distinct squares are orthogonal by a private edge and each fundamental character has unit Haar norm and product Laplacian eigenvalue 12. Restore the conditional coefficients as in RP9, using the common actual marginal. With the inherited lower threshold t_low,

    E_j-delta D_j =
       2 int_[t_low,t_0] (J_U-delta J_V) dt
       + 96/beta² int_[t_0,t_new] z^8 E sum_P
           (|Cov(f_U,X_P|Y)|²-delta|Cov(f_V,X_P|Y)|²) dt
       + o(D_j).                                     (BP6)

The upper signed pairing is exact to the stated integrated error. This matches TG134's full common-score segment exponent without resolving individual innovation terms. Both covariance slots use the same physical pads, original period and posterior. No sign comparison follows from BP3 or the parity cancellation. In particular the preceding two-state slow spectral control is not excluded by an observation-channel bound.

## BP6. Remaining genuine calculation

The upper mixed and direct corrections are paid as one quantity above t_new; on [t_0,t_new] the observed derivative geometry is paid, leaving only the signed conditional mark-face response in BP6. Below t_0 retain the complete transverse heat response. Neither is an additional compulsory obligation if the original BC5 or direct P.408 margin is obtained elsewhere. The next substantive calculation is the paired response of the conditional mark-face covariance to the two original temporal neighbours, preserving posterior mean subtraction, both physical pads, and U,V signs; alternatively close the original signed retained reflected packet overlap. No positive uniform physical margin, general-group or source promotion, independent acceptance or Clay completion.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_bipartite_posterior.py: 1,118 exact rational/integer assertions PASS, executed Git blob ed836029de0be64a4b294b5884394766fe147da2. Enumerated small nonaliased cubical support graphs, correlated finite subset expansions, dyadic square-exponential envelope controls, SU(2) heat exponents and cutoff algebra. These finite fixtures do not prove the continuous pressure or differentiated orbit estimates or integrate Wilson equilibrium. Lean and Agda unavailable; no kernel replay, manual CI or master mutation. Both Clay flags false.
