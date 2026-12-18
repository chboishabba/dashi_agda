# Actual integrated Wilson effective action: full-sector jets and classical marginal subtraction

2 December 2026. Continuation of YMClayNativeDyadicGoodFibreCoercivity20261202.md at fa8c947a60. Ordinary mathematical proof, with exact finite arithmetic tests. This does not assert a quantum beta-function enclosure, uniform all-sector localization, or a Clay solution.

## 1. Literal effective action on a fixed Haar domain

Use the actual native dyadic pair holonomy B, the within-block root tree of 15 links per block, and its fixed coarse selected crossing edges. Set the tree links to identity, the selected crossing links to W, and use the remaining 45M^4 independent raw group coordinates T. This parametrization integrates the exact tree gauge by normalized Haar and retains all other links, including every bad-field region. For a fine side 2M and beta>0, define

  s(W,T) = sum_p (1 - Re Tr U_p(W,T)/N),
  K_beta(W) = integral exp(-beta s(W,T)) dH(T),
  E_beta(W) = -log K_beta(W).

The Haar integration domain is fixed, compact, and independent of W. The positive integrand is smooth. In local coordinates W(theta) (e.g. independent exponential charts at the selected W), derivatives at any finite volume may be interchanged with integration by compactness and boundedness of each fixed-order derivative. This step is on concrete compact SU(N) Haar, not the legacy arbitrary total-functional socket. The effective density K is exactly the native original pushforward already used by W1 and E1. No replacement of K by bare coarse Wilson weight.

Put S=beta s and use subscripts h,k,l for commuting parameter derivatives. All expectations below are on the complete conditional fine law at W, with density exp(-S)/K. Direct differentiation yields

  D_h E = E[S_h],
  D_hk E = E[S_hk] - Cov(S_h,S_k),
  D_hkl E = E[S_hkl] - Cov(S_hk,S_l) - Cov(S_hl,S_k)
             - Cov(S_kl,S_h) + Cum3(S_h,S_k,S_l),

where Cum3(X,Y,Z)=E[(X-EX)(Y-EY)(Z-EZ)]. For a W-dependent marked test F,

  D_h E[F] = E[F_h] - Cov(F,S_h),
  D_hk E[F] = E[F_hk] - Cov(F_h,S_k) - Cov(F_k,S_h)
              - Cov(F,S_hk) + Cum3(F,S_h,S_k).

Derivation: differentiate an ordinary normalized expectation by quotient rule, then expand the derivative of a covariance by applying the resulting identity to XY, X and Y. This proves the identities including sign, normalization and moving-observable terms. These are actual all-sector derivatives; the conditional good chart may be used to estimate them at a fixed W, but one must not differentiate a W-dependent good-region indicator as if its integration domain were fixed.

For a unit Frobenius tangent supported at one coarse link e, only its selected fine crossing edge is differentiated in this raw Haar representation. There are six incident fine plaquettes. Cauchy-Schwarz for trace and the unitary Duhamel estimate imply |S_h|<=6 beta/sqrt(N); for two such tangents |S_hk|<=6 beta/sqrt(N) in independent single-link exponential coordinates at the expansion point (zero if the selected edges share no fine plaquette and are distinct). Thus each first derivative of the actual integrated action is bounded uniformly in volume, and each second derivative is bounded by 6 beta/sqrt(N)+36 beta^2/N by covariance Cauchy-Schwarz. The same bounds extend by homogeneous scaling in the directions. These are local-entry estimates, NOT a uniform Hessian row norm, much less a decay theorem. The genuinely nonlocal part is exactly the conditional score covariance. A uniform bound on the score covariance row sum, not on one entry, is needed by the existing SZZ/Combes-Thomas route.

## 2. Exact good/exceptional mark ownership

At a fixed W let G be the good Cartesian log box of the preceding note (when W has small coarse curvature), and p=P(G|W), epsilon=1-p. Use conditional expectations on G and its complement, with absent zero-probability terms omitted. For arbitrary bounded scores X,Y the exact decomposition is

  Cov(X,Y)=p Cov_G(X,Y)+epsilon Cov_bad(X,Y)
          +p epsilon (E_G X-E_bad X)(E_G Y-E_bad Y).

For |X|<=M_X, |Y|<=M_Y, the difference from Cov_G is bounded by 6 epsilon M_X M_Y: each conditional covariance has magnitude <=M_X M_Y by variance Cauchy-Schwarz, and the difference of conditional means is bounded by 2M_X and 2M_Y. Similarly |E X-E_G X|<=2 epsilon M_X. Therefore the actual effective Hessian differs from the restricted good expression by <=2 epsilon M_hk+6 epsilon M_h M_k, with the explicit score caps of section 1. In particular this is an exact accounting of the missing all-sector contribution rather than a tacit use of a truncated partition function.

At fixed W, the scores as functions of T have support on the finite fine plaquette neighbourhood of the selected crossing edge; in the good log chart their gradient is bounded by local mixed derivative bounds, independent of volume (e.g. ||grad S_h||_2<=24 beta/sqrt(N) for a unit Frobenius direction, using at most 24 edge occurrences). The preceding restricted good-fibre covariance theorem therefore yields an exponentially local good contribution to the effective Hessian for distinct separated coarse links. The direct S_hk term is zero beyond the shared-plaquette range. The full exceptional term above is not negligible merely because fixed marked plaquettes are rarely bad: epsilon is the probability of the complement of an entire box, and can tend to one with volume. Actual local good regions with arbitrary exterior/bad collars and estimates for the cross-sector conditional means are required to turn this exact decomposition into uniform all-sector Hessian localization. The sparse exceptional contour estimate at a05156774b alone cannot pay this. Do not replace epsilon by the probability of a single bad plaquette.

## 3. Exact classical marginal projection by a native commuting cochain interpolation

The quadratic Wilson action at the identity on Lie-algebra cochains is Q_f(a)=sum fine plaquettes ||d_f a||_F^2, up to beta/(2N). The coarse quadratic action Q_c(A)=sum coarse plaquettes ||d_c A||_F^2 uses the SAME normalization. Use periodic side M>=2 and spacing doubled by the native B. Its derivative is literally the sum of the two selected positive links, not the nonlinear printed Q.

Construct the right inverse I_1 as follows. In direction i, each fine half-link has value half the multilinear interpolation of the coarse i-link in its three transverse coordinates. At even transverse coordinates take the coarse value; at odd transverse coordinates take the mean of adjacent coarse values. Do not interpolate along the active i coordinate; both halves have identical value for fixed transverse coordinates. All operations are in the linear Lie algebra, not group multiplication. At the selected two-link coarse path, transverse coordinates are all even, so B_lin I_1 A=A.

For a coarse two-cochain F in plane i,j define I_2 F as one quarter of the multilinear interpolation in the two transverse coordinates, constant over both active subdivisions. The one-dimensional forward-difference identity for the vertex interpolation I_0 and half-edge interpolation I_edge is d_f I_0=I_edge d_c: at either half step the vertex difference is (next-current)/2. Operators on distinct axes commute. Applying it term by term in the alternating curl gives exactly

  d_f I_1 A = I_2 d_c A.

For a periodic Hilbert-valued sequence f, normalized interpolation has the exact squared norm identity

  (sum_x ||f_x||^2 + sum_x ||(f_x+f_(x+1))/2||^2)/2
    = sum_x ||f_x||^2 - (1/8) sum_x ||f_(x+1)-f_x||^2.

Thus transverse interpolation is a contraction in normalized norms. Since active-axis subdivisions contribute four copies and transverse subdivisions four copies, the 1/4 plaquette factor cancels the dimension-four multiplicity in squared energy. Put F=d_c A, D_trans=sum over plaquettes of the squared forward differences of F along its two transverse axes, D_act the analogous two active-axis differences, D=D_act+D_trans. Tensor the preceding identity (the interpolation in the other axis commutes with differences and is a contraction) to obtain

  0 <= Q_c(A)-Q_f(I_1 A) <= D_trans/8.

This gives the correct dimension-four classical marginal scaling, coefficient exactly one in the long-wavelength limit, not four (the piecewise crossing-link reference J used for gauge coordinates has energy 4 Q_c). The interpolation is a different section, with the same block holonomy to first order. It need not coincide with the root tree gauge: gauge-fix it by an additive vertex primitive with value zero at all coarse roots, which leaves d_f I_1 and B_lin I_1 unchanged.

## 4. Actual minimization over the fluctuation fibre

Define Q_eff(A)=min{Q_f(a): B_lin a=A}. Gauge-fix all within-block tree links by a vertex primitive zero at roots. The constrained root-gauge kernel has the actual volume-independent inequality ||h||^2<=48||d_f h||^2 from the signed path filling in the preceding note. This makes the finite constrained minimization strictly convex and the minimizer unique in that gauge; global coarse gauge/harmonic directions are not eliminated.

Let f=I_2 F and let d_f^* denote the actual discrete adjoint with counting inner products. In direction i, (d_f^* f)_i is the sum of three backward differences of signed components f_ij along j. A j difference is zero at an odd j subdivision, and at an even j subdivision equals 1/4 times the transverse interpolation of the coarse backward difference. Counting the two active i positions, one active j position and four transverse positions gives a squared norm factor <=8/16=1/2 for each such j derivative. Cauchy-Schwarz over the three terms yields

  ||d_f^* I_2 F||^2 <= (3/2) D_act.

For a gauge-fixed interpolation and arbitrary fixed-coarse tangent h,

  Q_f(I_1 A+h)
    = Q_f(I_1 A)+2<d_f^* I_2 F,h>+||d_f h||^2
    >= Q_f(I_1 A)-48||d_f^* I_2 F||^2,

by the constrained Poincare inequality and completing the square. Here I_1 can denote its gauge-fixed representative, whose curl is unchanged. Every feasible a differs by such a tangent after gauge fixing. The interpolation is feasible, so

  0 <= Q_c(A)-Q_eff(A) <= D_trans/8 + 72 D_act <= 72 D.

Independently the sum of four fine curls on the selected even transverse plane is exactly F on each coarse plaquette. Those four face sets are disjoint by coarse plaquette label. Cauchy-Schwarz gives Q_eff>=Q_c/4. Thus the actual quadratic Schur complement has a nonnegative curvature-derivative remainder after subtracting its marginal Wilson coefficient, with explicit volume-independent bound. In particular for smooth sampled physical coarse fields the remainder is suppressed relative to Q_c by two powers of physical coarse spacing when the derivative energy has that scaling; this is a classical quadratic statement, not a nonlinear RG norm claim. For constant harmonic cochains F=0, Q_eff=Q_c=0: no mass term arises from the classical blocking.

## 5. Weld to the actual integrated action, not just the classical minimizer

At fixed finite volume and W=identity, the exact nonabelian short-path reconstruction of the preceding note shows that s(I,T)=0 forces the gauge-fixed fine field to be J(I)=identity. Thus the compact raw free-link domain has a unique minimum, and its Hessian on the free Lie algebra is strictly positive by the volume-independent constrained reference bound. This is enough for the ordinary fixed-dimensional Laplace method.

For clarity, the actual normalized conditional law at W=I concentrates near that unique minimum: outside a fixed chart neighbourhood the continuous nonnegative action has a strictly positive minimum, so the integral there is exponentially small compared with the beta^(-d/2) local Gaussian normalizer (d is the finite number of real free coordinates). Inside, write T=exp(z/sqrt(beta)) and use Taylor at zero and the local positive quadratic bound for Gaussian domination. The Haar chart density is smooth positive at zero. The normalized z-law converges with polynomial moments to the centered Gaussian with covariance H_TT^-1, where H=D^2 s(I,I). In particular s_h(I,I)=0, and sqrt(beta) s_h converges in the necessary second moments to H_hT z. Therefore the exact full-sector Hessian identity gives

  lim_(beta->infinity) beta^-1 D^2 E_beta(I)
    = H_WW - H_WT H_TT^-1 H_TW.

Here all derivatives use the same raw tree-gauge chart; no differentiation of a moving good-box domain. The quadratic form of the Schur complement is Q_eff/N, by the Wilson action normalization and the variational characterization above. We have therefore identified the classical marginal term of the ACTUAL integrated effective action at fixed volume, not merely that of a separate Gaussian model. The classical quadratic vacuum term can be removed by subtracting E_beta(I). The Schur remainder bound of section 4 applies uniformly in volume to the limiting quadratic form, but the Laplace convergence itself here is only for each fixed volume. The exterior exponential minimum and prefactors used in that convergence have no claimed uniform volume estimate. Exchanging beta->infinity with the physical volume/cutoff trajectory would be unjustified.

## 6. Reverse payment for P0: exact remaining quantum subtraction

The existing BalabanCMP109116FiniteEffectiveActionHessianRound103Exact assumes the physical potential is a localized sum and its second variation is the CMP109 source E2. BalabanCMP119RegularELocalizationSourceRound244Exact assumes the selected regular E is the localized composite sum. BalabanYM4SourceNormalizedCouplingRecurrenceExact derives the inverse-coupling telescope and two-sided UV tube from the actual beta-step enclosure, but does not supply that enclosure. These are appropriate consumers of a proven physical source decomposition, not proofs of its uniform estimates.

The construction here gives actual source jets, all-sector score identities, the good/exceptional split, and the correct tree-level marginal normalization. The actual next quantum payment is the localized fluctuation/determinant correction to D^2 E_beta, including the complete exceptional source. At finite volume the Gaussian Schur limit does NOT identify the order-one inverse-coupling step; that step is the quantum correction to beta times the classical term. To prove actual running coupling, construct a source-local gauge-invariant marginal extraction on the same effective action, derive the coefficient and its remainder with history-dependent bounds uniform in cutoff/volume, retain higher-field and derivative operators, and prove the physical coupling trajectory through any intermediate-coupling window. Do not use the classical coefficient 1 as the quantum beta function or infer a gap from the positive constrained Hessian.

A: exact integrated relative score/mark derivatives now supply the source formula for the actual K versus W_b comparison. Need actual coupling match/subtraction and source-local summable residual on the full physical trajectory; good-box Hessian and fixed-volume Laplace are insufficient. B: effective Hessian is a local direct term minus actual connected conditional scores; need unrestricted local score decay, source-owned exceptional correction, repeated RG and surviving coarse-law positive physical mixing. No physical gap from the classical Gaussian action (massless transverse modes remain). C/OS/nontriviality/group coverage remain dependent on actual physical source and selected terminal construction, not on another algebraic wrapper.

## 7. Verification

scripts/check_ym_native_effective_action_quadratic.py, commit 135793a5510554f552e994c2d22d991964a3c958. Local Python Fraction regression executed on three seeds per M=2,3,4 (fine side 4,6,8): 4827, 24327, 76827 assertions respectively, total 105981 PASS. The executed version has the same operations as the committed script (one explanatory comment omitted in commit). Checks exact curl commutation, right inverse, interpolation norm bracket, adjoint divergence bound, harmonic sum, constrained tangent bound, adjoint pairing and variational inequality. Does not compute the quantum coefficient, continuous Haar, Laplace asymptotics, or Agda acceptance. No CI, no new postulates, no Clay promotion. Analytic proof written here pending independent review and formalization.
