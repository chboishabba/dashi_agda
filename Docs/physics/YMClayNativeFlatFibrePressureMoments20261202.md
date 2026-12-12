# Native vacuum constrained fibre: volume-uniform pressure, Gaussian moments and leading quantum Hessian

2 December 2026. Continues PR #1557 at 9333daaa1215ca7ecaecc872c4f6d06b1e950b0f. Mathematical proof written here for the original native Haar fibre at W=I, including all configurations. No new Agda kernel acceptance, no uniform higher-loop estimate, no physical gap or Clay promotion. This independently supplies the analytic argument missing from the remote drift regression.

## 1. Source and normalization

Use the actual 15 tree edges and four selected coarse crossing edges per coarse cell, fixed to I. The remaining 45 free links per cell have independent normalized Haar reference, by the exact native tree-gauge chart. Let V=M^4, M>=2, and let G be a compact connected simple Lie group with a fixed faithful unitary representation of dimension N. Set d(g)=1-ReTr(g)/N=||I-g||_F^2/(2N), and let k=dim G. On the Lie algebra use the real inner product ReTr(X*Y)/N. With this normalization d(exp X)=||X||^2/2+O(||X||^3). Write

  s(U)=sum_{fine positive plaquettes p} d(U_p),
  D(U)=sum_{free links e} d(U_e),
  Z_M(beta)=int exp(-beta s(U)) dH(U),
  E_beta,M = normalized expectation.

The exact native nonlinear path-filling bound and the ordinary four-factor unitary triangle inequality give, throughout the compact domain,

  D/48 <= s <= 24 D.

Indeed each free edge is a product of at most six conjugated plaquettes in the root-fixed vacuum chart, each plaquette occurs at most eight times, and each free edge belongs to six plaquettes. In particular the only zero of s is the identity field. The quadratic Hessian in orthonormal Lie coordinates is H_M = D_free^* D_free tensored with I_k, with 1/48 <= H_M <= 24. These are dimensionless constrained fluctuations, not an unconstrained physical Hamiltonian. The previous vacuum propagator argument gives uniform weighted inverse row sums; the underlying free edge graph has bounded degree and polynomial volume growth.

## 2. Full compact-Haar pressure bracket, independent of volume

Partition the periodic coarse root cells into Cartesian blocks of side lengths between R and 2R for M>=R (split each cyclic coordinate into intervals of these lengths; the one-block case is allowed). Assign each free link to the block of its root. Separate the plaquettes into interior ones whose free variables all lie in a single block, and crossing ones. Zero-variable plaquettes contribute zero. Put s_int=sum interior d, s_cross=s-s_int and let L be the free links occurring in crossing plaquettes. For 0<epsilon<1 use two factorized actions

  s_-=(1-epsilon)s_int+(epsilon/48)D,
  s_+=s_int+24 sum_{e in L} d(U_e).

Then s_-<=s<=s_+ exactly on the entire domain: for the lower bracket use s>=s_int and s>=D/48; for the upper bracket each crossing plaquette is bounded by four times its sum of link deficits and each link occurs at most six times. Thus Z_+<=Z_M<=Z_-, with the two bracketing integrals products of finite block integrals. These are actual compact integrals, not a truncation to a small field box.

Each bracketing block has a unique identity minimum and positive Hessian. For s_- this follows from the on-site positive term; for s_+ from s_+>=s>=D/48 (hold all other blocks at identity). Their free dimension is k times the number of links of that block. At fixed R and epsilon there are finitely many block types, including boundary/wrap conventions, since the original Wilson stencil is of fixed finite range and period two. The standard fixed-dimensional compact Laplace method therefore gives, uniformly over those types, the expansion of each block log integral as

  -(dimension/2) log beta + dimension/2 log(2pi)
  + (# free links) log j_G(0) - (1/2) log det H_block + o(1),

where j_G(0) is the one-link normalized Haar density in the orthonormal chart. The complement of a chart neighbourhood is included and controlled by its positive finite-block action gap. For M<R use the finitely many actual whole tori, with their unique identity minima. There is no claim that a whole unbounded volume stays in the chart.

For completeness compare the bracket Hessian determinants to the actual H_M. All dimensions are 45 k V. Let H_int, H_cross be the Hessians of the two plaquette sums, so H_M=H_int+H_cross. Both H_cross and the boundary penalty Hessian are supported on L. Since each block boundary has fixed width and the block side is at least R, |L|<=C V/R, with a constant from the native finite incidence; the no-boundary case gives zero. Both H_+ and H_M lie in [1/48,48] in operator order (H_+>=H_M; interior upper 24 and penalty upper 24). Their difference has rank <=k|L|. For the lower bracket, compare H_-=(1-epsilon)H_int+(epsilon/48)I to H_epsilon=(1-epsilon)H_M+(epsilon/48)I. Both lie in [epsilon/48,24+1/48], their difference has rank <=k|L|. If A,B are positive with eigenvalues in [l,u] and rank(A-B)<=r, then A^(-1/2)BA^(-1/2) differs from I by rank <=r, and every eigenvalue lies in [l/u,u/l]. Hence |log det B-log det A|<=r log(u/l). The remaining comparison H_epsilon vs H_M has eigenvalue ratios in [1-epsilon,1], since H_M>=I/48. Thus its normalized log determinant discrepancy is <=45 k |log(1-epsilon)|. These estimates give an explicit error of order |log(1-epsilon)| + (1+log(1/epsilon))/R per cell, independent of M. Constants may depend on the fixed group.

Define

  A_M = 45 log j_G(0)+(45k/2)log(2pi)-(1/(2V))log det H_M,
  f_M(beta)=(1/V)log Z_M(beta), b=45k/2.

Combining the two block Laplace estimates and determinant comparisons, first choose epsilon small, then R large, then beta large at those fixed choices. This proves

  sup_{M>=2} | f_M(beta)+b log beta-A_M | -> 0.

The order of choices is essential: no uniform rate in beta has been proved. This is a volume-uniform leading free-energy asymptotic on the entire vacuum-constrained Haar fibre, not just the earlier fixed-volume Laplace result. There is no assumption of weakly interacting exceptional configurations, no cluster expansion, and no use of the unconditioned sparse chessboard bound for a conditional law.

## 3. Volume-uniform rescaled mean energy

Each f_M is differentiable and convex in beta because f_M'=-E s/V and f_M''=Var(s)/V. For 0<h<1 convexity gives

 [f_M(beta)-f_M((1-h)beta)]/(h beta)
 <= f_M'(beta)
 <= [f_M((1+h)beta)-f_M(beta)]/(h beta).

Apply the uniform pressure asymptotic at all three beta values. The A_M terms cancel exactly, so for fixed h the asymptotic lower and upper bounds on beta E s/V are b log(1+h)/h and -b log(1-h)/h. Then let h decrease to zero. Consequently

  sup_M | beta E_beta,M s/V - 45k/2 | -> 0.

The finite-volume average alone would not imply a local moment bound in an arbitrary nonstationary background. At W=I the exact action/reference are invariant under coarse-root translations. Since there are 45 link types and 96 plaquette types per root, positivity and s>=D/48 imply E beta d(U_e) <= C uniformly in M and e for sufficiently large beta, with C depending only on the group. Likewise for every plaquette type. This yields tightness of each rescaled local fluctuation, but not yet uniform integrability.

## 4. Actual local Gaussian identification, using all-sector Haar integration by parts

Let X_e=sqrt(beta) Pi_g(U_e-I), where Pi_g is the orthogonal real projection of the representation matrix space onto the Lie algebra. On the full compact domain ||Pi_g(U-I)||<=||U-I||. Let L_v denote the sum of left-invariant link derivatives with coefficients v_e in the Lie algebra. For a real direction at a free link, the local expansion of L_e s at identity is (H_M Pi_g(U-I))_e; its error is bounded by C times the sum of d(U_j) over the finitely many incident plaquette links. This follows from ordinary smooth Taylor expansion at the identity in the chart and compactness away from the identity: if any argument is outside the chart, that sum of deficits has a strictly positive lower bound, and all terms are bounded. The same argument, or direct derivative of the linear matrix projection, bounds the difference of L_e X_e/sqrt(beta) from the identity directional map by C||U_e-I||. Other link derivatives of X_e vanish. These group-dependent constants are uniform in volume and link type. The SU2 exact quaternion regression at 9333daaa checks the explicit local drift inequality for the actual ordered plaquette, including antipodal configurations. The abstract compact Lie proof does not require quaternions.

For a finitely supported real Lie-algebra test t, take v=H_M^-1 t. The existing range-one Neumann inverse and polynomial graph growth give ||v||_1<=C||t||_1 uniformly in M. If a fixed test wraps on a small torus, use its actual summed periodic coefficients. Haar integration by parts on the whole compact product group gives

 E[(sqrt(beta) L_v s) exp(i r <t,X>)]
 = E[L_v exp(i r <t,X>)/sqrt(beta)].

The mean energy bound in section 3 makes the replacement of sqrt(beta)L_v s by <t,X> in this identity cost at most C beta^(-1/2)||v||_1. Replacing the derivative of X by its identity value costs at most C |r| beta^(-1/2)||v||_1||t||_infty, by Cauchy-Schwarz and the uniform deficit means. Thus phi_M(r)=E exp(i r <t,X>) satisfies

  phi_M'(r)=-r <t,H_M^-1 t> phi_M(r)+O(beta^(-1/2)(1+|r|)),

uniformly in M on bounded r intervals for fixed support and bounded coefficients. Solve this scalar inhomogeneous ODE using phi_M(0)=1; the variance is bounded by 48||t||_2^2. This proves the local characteristic convergence to the actual Gaussian covariance H_M^-1 (uniformly for each fixed t). The local finite-dimensional laws converge along any beta->infty, M sequence: pass to a fixed M subsequence or M->infty; in the latter case the native inverse kernel converges by its summable Neumann walk expansion. Levy's continuity theorem identifies the Gaussian finite-dimensional law. This is a full-source constrained vacuum result, not a statement of Gaussianity of the continuum interacting gauge field.

## 5. Uniform integrability of local rescaled curvature and link energy

This is the new weld beyond weak characteristic convergence. In either subsequence regime from section 4, tightness and smooth Taylor expansion in probability give

  beta d(U_p) => (1/2)|| (D_free X)_p ||^2

for every fixed plaquette type at a root. To see the chart error vanish in probability, use E d(U_e)<=C/beta for each incident link and the fact that the chart logarithm differs from Pi_g(U_e-I) by O(d(U_e)) near identity. This works for any fixed finite marked neighbourhood. No moment convergence is used in this distributional step.

By root translation invariance, the sum of the 96 expectations at one root is beta E s/V. For the corresponding finite-torus Gaussian with covariance H_M^-1, the sum of expected quadratic plaquette energies at a root is exactly (1/(2V)) Tr(H_M H_M^-1)=45k/2. In the M->infty regime these individual Gaussian expectations converge by the local inverse kernel limit, and their sum remains 45k/2.

All 96 energy variables are nonnegative. Weak convergence implies a lower bound on the liminf of each mean by its limiting Gaussian mean (truncate continuously at a finite threshold and then increase that threshold). Since the sum of the actual means converges to the sum of those Gaussian means by section 3, every individual mean must converge to its own limiting mean. For nonnegative variables, weak convergence plus convergence of the mean implies uniform integrability: subtract the expected truncated variable min(Y,L) from E Y and bound the tail E[Y 1_{Y>2L}] by 2 E[(Y-L)_+]. Along each sequence beta->infty the rescaled plaquette energies are therefore uniformly integrable. The subsequence argument proves the uniform asymptotic statement

  lim_{L->infty} limsup_{beta->infty} sup_{M>=2,p}
    E[beta d(U_p) 1_{beta d(U_p)>L}] = 0.

Indeed if this failed, choose a sequence beta_n->infty, thresholds L_n->infty and bad M_n,p_n; extract a fixed type and fixed-M or diverging-M subsequence and apply the mean convergence just proved. By the literal native path bound at each individual link, beta d(U_e)<=6 sum_{p in filling(e)} beta d(U_p) with at most six plaquettes (and periodic repetitions counted), so the same uniform integrability holds for the rescaled link energies. Finite sums preserve uniform integrability. It follows that the actual local X_e coordinates have uniformly integrable squared norm, and all fixed-support Gaussian second moments converge, including mixed signs by polarization or |ab|<=(a^2+b^2)/2. This pays the weak-to-quadratic-moment gap without any assumption of a good global event. It does not prove uniform fourth or higher moments.

## 6. Weld to the actual integrated-action Hessian, uniformly for fixed local marks

Use the actual fixed raw Haar domain and coarse exponential parameter x; s(x,T) is the same original fine Wilson action. At x=0 and identity T, s_h=0. For a fixed-support bounded coarse direction h, smooth Taylor expansion gives sqrt(beta)s_h(0,T) = (H_WT X)[h]+o_P(1), where H_WT is the true mixed classical Hessian block. Globally |s_h|^2 is bounded by C_h times a finite sum of incident-link deficits (use the zero constant term, smooth local Taylor bound and compactness away from identity). Section 5 gives uniform integrability of beta |s_h|^2. For two fixed local directions h,k, their rescaled score covariance thus converges to the Gaussian score covariance, uniformly in M by the same subsequence argument. The bounded local second derivative s_hk converges in expectation to H_WW[h,k]. The exact full-sector Hessian identity is

  beta^-1 D_hk Gamma_beta(I)
   = E s_hk - Cov(sqrt(beta)s_h,sqrt(beta)s_k).

Consequently

  sup_M | beta^-1 D_hk Gamma_beta(I)
          - (H_WW-H_WT H_M^-1 H_TW)[h,k] | -> 0

for fixed local coarse directions with uniformly bounded coefficients and support cardinality in a fixed neighbourhood. For pairs translated arbitrarily far apart an additional argument would be needed for a uniform spatial row norm; no such norm is asserted. This upgrades the fixed-volume leading Hessian limit of the previous quantum construction to a genuine volume-uniform local leading Hessian limit on the actual full Haar source. The Schur complement is the existing native classical marginal normalization. It is a relative o(beta) error in the unscaled Hessian, not an order-one quantum correction estimate. Multiplying this error by beta does not justify a running-coupling step.

## 7. Next P0 obligations and acceptance boundary

This cut pays volume-uniform constrained vacuum pressure, mean rescaled energy, bounded local characteristic convergence, uniform integrability of quadratic fluctuations, local second-moment convergence and the leading local effective Hessian correspondence. It applies to fixed faithful unitary representations of compact connected simple groups; it is not an all-group continuum construction. It also does not cover nontrivial W, arbitrary exceptional boundary conditions, or the full history-dependent effective action.

To pay the order-one quantum coefficient and interacting remainder still needs a quantitative uniform local expansion to at least the next beta order (including higher moments and connected spatial summability), and a background-uniform source treatment at actual coarse fields. For A, need calibrated physical trajectory and summable normalized effective-vs-bare residual; for B, full surviving coarse-law physical mixing; for H2/H3/C/H5/H6, the literal physical limits, same-H spectrum, local field and nontriviality obligations remain. Neither leading constrained Gaussianity nor vacuum fibre equipartition resolves those.

Verification: exact native scalar incidence bracket regression scripts/check_ym_native_flat_fibre_pressure_brackets_20261202.py at 381ff80b5cc90525a50992e5ced476b6a2f4393a; executed equivalent local Python using the same integer native row enumeration (local ym_bloch.ROWS rather than committed RF alias). Five M/R partitions (2/1,3/1,3/2,4/2,5/3), 12 integer tangent fields each, 305/305 exact integer/rational assertions PASS, including full/interior/crossing energy, actual 48 and 24 bounds, crossing multiplicity <=6 and both quadratic bracketing inequalities. These are finite geometry checks, not numerical verification of the analytic limits. Reported prior quaternion checks 12,334 concern drift only. The ordinary analytic proof above requires independent review and formalization. No Agda executable available in this container; no CI, no new postulates, no Clay promotion.
