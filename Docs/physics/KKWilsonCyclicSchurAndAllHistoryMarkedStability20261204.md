# Actual shared periodic KK quadratic Schur reference and all-history marked stability

2026-12-04. Source mathematical derivations, not a kernel receipt or a proof of the Clay terminals. Original Wilson, Gaussian elimination/Schur complement, Fourier analysis, Bałaban and martingale orthogonality retain attribution. DASHI-specific part is the weld to the literal shared-fibre source and the current YM marked history; no priority claim for those classical methods.

## Donors and scope

#1573 entry 69ce13953dde812315fa9c850430119580e76cad: KKWilsonSharedPeriodicFibreExact, KKAdmittedSharedPeriodicFibreExact (already contains actual conditional weighted covariance transport), KKWilsonSitePlaneCoordinatePermutationExact (already derives the actual coordinate permutation), GoldenCoupledConstitutiveRelaxationExact, GoldenRelaxedSelectionExact. #1557 1f16d881e653f3c252d2bc3efa9e25d25fe3ede7: latest §§28–29 of YMClayAllDepthOrthogonalGeneratedWholeCut20261204, terminal slab §7 and the complete terminal ledger. §28 exact incoming 1/4 contraction in its 4D averaged inverse-stiffness chart is not a bound on the generated 5D interacting action. §29 depth-uniform whole covariance comparison is an actual donor for inherited long components, not newly generated coarse defects. This note extends its bounded mark result to Lp marks and supplies a different, original KK flat reference. No new endpoint.

## 1. Actual quadratic mixed curl and cyclic Schur geometry

Use the original lowerThenVertical and verticalThenUpper paths of KKWilsonSharedPeriodicFibreExact. In the identity tangent, write horizontal A_mu(x,y) and vertical B(x,y) in the same Lie algebra with the positive invariant metric inherited from the selected trace representation. With forward differences d_mu,d_5, the mixed word tangent is d_mu B - d_5 A_mu, and its gauge variation cancels exactly (native mixedSplit and gaugeCancel). The six horizontal tangents are d_mu A_nu-d_nu A_mu. Expanding the actual real Wilson trace deficit through second order supplies the same positive trace normalization c_G for both families, up to the common convention for the energy Hessian. In this normalization the quadratic energy divided by c_G is beta times the horizontal curl norm squared plus eta times the mixed curl norm squared. This Taylor statement is at the original identity configuration, not a statement about integration over the nonlinear group.

For a nonzero base Fourier momentum p, let d=(exp(ip_mu)-1)_mu, lambda=|d|²>0. Orthogonally split A into a transverse component perpendicular to d and a longitudinal component parallel to d. The Fourier identity sum_(mu<nu)|d_mu A_nu-d_nu A_mu|²=lambda|A_T|² shows exactly three transverse base polarizations in four dimensions. The mixed curl splits into -d_5 A_T and its longitudinal part. This derivation retains the vertical scalar B; it does not throw away the longitudinal sector or the fifth winding.

For each transverse polarization and Lie algebra coordinate, separately for its real and imaginary parts, the literal cyclic chain of K>=1 layers has energy
    E(x)=a sum_(j=0)^(K-1)|x_j|² + eta sum_j |x_(j+1)-x_j|²,
    a=beta lambda, x_K=x_0.
Fix x_0=u. The remaining K-1 variables are actual upper-layer fluctuations in the retained base chart. For beta>0, eta>=0, the quadratic operator L=a I+eta D_5*D_5 is positive definite for p!=0. With unitary cyclic Fourier transform its eigenvalues are a+4eta sin²(pi l/K). The exact Gaussian marginal/Schur stiffness is
    k_K(a,eta)=1/(L^-1)_(00)=K / sum_(l=0)^(K-1) [a+4eta sin²(pi l/K)]^-1.
This includes K=1 (k=a) and K=2 (two directed mixed labels; k=a(a+4eta)/(a+2eta)). By completing the square in the actual quadratic variables, Gaussian integration differs from minimization only by a u-independent determinant. From x_0 alone and the constant trial x_j=u,
    a <= k_K <= K a.
For eta>0, K>1 and a->0 at fixed K,
    k_K=K a [1-a sum_(l=1)^(K-1)(4eta sin²(pi l/K))^-1+O(a²)].
No uniform expansion when the fifth length grows is claimed. On the fibre x_0=0 the Dirichlet eigenvalues are a+4eta sin²(pi l/(2K)), l=1,...,K-1, by the actual sine modes (zero at 0,K). In particular the lower bound is a+4eta sin²(pi/(2K)), not a K-independent strictly positive number at a=0 for growing K with fixed eta. This is the real geometry of the relative shell; one may not import the 4D coercivity constant without choosing the physical fifth-length scaling.

For the longitudinal sector write A_L=d v and mixed residual d(B-d_5 v). The sum along the cycle of d_5 v vanishes; w=sum_j B_j is the actual linearized winding. For fixed w, the minimum of eta lambda sum_j |B_j-(d_5 v)_j|² is eta lambda |w|²/K by Cauchy-Schwarz, attained when the residual is constant. This is a separate retained scalar mark when winding is retained. It must not be misidentified with a transverse vector or suppressed by a gauge choice. At p=0 the preceding split is undefined; constant horizontal and vertical zero modes require their original gauge/holonomy treatment, not inversion of a singular stiffness.

## 2. Native denominator-cleared arbitrary-layer stationary elimination

KKWilsonCyclicTransverseSchurExact implements the original mixed tangent and its gauge cancellation, and an arbitrary K rational recurrence for the above transverse chain (not a parallel nonlinear group source). A segment of m edges with a site mass at each interior point, but no endpoint mass, has minimized energy A(x²+y²)-2Bxy. Start A=B=eta. Use integer/rational polynomial numerator coordinates A=P/Q, B=R/Q. The recurrence upon adding an edge is
    D=P+(a+eta)Q;
    P'=eta(P+aQ), R'=eta R, Q'=D.
The invariant P²+aPQ-R²-a eta Q²=0 holds initially and is multiplied by eta² under the step. This supplies the equal endpoint coefficient after elimination. For E_num=P(x²+z²)-2Rxz+Q[a z²+eta(z-y)²], the literal identity is
    D E_num - Q [P'(x²+y²)-2R'xy] = (D z-Rx-Q eta y)²
on the invariant. The module writes the induction, exact square completion, stationary equality and nonnegative coefficient transport; no reciprocal assumed in those identities. For a>0, eta>=0, Q>0 inductively and D>0, so in ordinary rational mathematics the eliminated value is attained at z=(Rx+Q eta y)/D. Thus iterating on the original periodic segment, identifying endpoints and counting the base mass once gives
    k_K = [a Q + 2(P-R)]/Q
at chain index K-1. The native module writes the arbitrary-depth local identities and one/two-layer formulas; a global native minimum and literal Fourier/Lie-Taylor transport still need formalization. This recurrence computes the same unique stationary Gaussian coefficient as the Fourier formula by the variational characterization. It requires O(K) scalar recurrences, no full matrix inverse; this is an exact source-level reference, not a measured runtime result.

## 3. All-history covariance comparison for unbounded marks

Extend #1557 §29.2 on its SAME fine probability law mu and filtration H_0 subset ... subset H_J. Let nu=mu(.|A), mu(A)=1-epsilon, 0<epsilon<=1/2, and sigma=sqrt(epsilon/(1-epsilon)). For a law lambda let D_l^lambda be the successive conditional projection differences for l>=1 and D_0^lambda F=E_lambda[F|H_0]-E_lambda F. These are orthogonal in L²(lambda); the full covariance budget consists of c_l^lambda(F,G)=E_lambda[D_l F D_l G] (use conjugation for complex). Thus by Cauchy-Schwarz over the joint sample/level index,
    sum_l |c_l^lambda(F,G)| <= ||F||_(L²(lambda)) ||G||_(L²(lambda)).
Bilinearity gives the analogous absolute total change bound under replacing either mark. These facts apply with NO factor J.

Assume real F,G in L^p(mu), p>2; denote Lp norms U,V. Zero norm cases trivial. Clip F to +/-t U and G to +/-t V for t>=1 (F_t,G_t). Then ||F-F_t||_2 <= U t^{-(p-2)/2} by the tail moment inequality, and ||F_t||_2<=U. Under nu, each L² norm is at most sqrt(2) times its mu norm, by the actual density cap. Hence replacing F,G by clipped marks changes the whole absolute covariance budget by at most 2UV t^{-(p-2)/2} under mu and 4UV t^{-(p-2)/2} under nu. Apply the existing §29.2 bound to the clipped marks (32 t² UV sigma^{1/2}). The result is
    sum_l |c_l^nu(F,G)-c_l^mu(F,G)|
        <= UV [32 t² sigma^{1/2}+6 t^{-(p-2)/2}].
Choose t=sigma^(-1/(p+2)) (sigma<=1), obtaining
    <=38 UV (epsilon/(1-epsilon))^((p-2)/(4(p+2))).
The epsilon=0 case is equality of laws. Complex marks use the real/imag decomposition, e.g. a safe factor four in the constant. The proof uses actual conditional projections and the pinned donor; no separate law per level. For p=4, exponent 1/12. Polynomially growing actual Lp norms and the donor's superpolynomial inherited-path suppression still give superpolynomial error on the entire covariance budget. This reduces the sup-bound requirement, not the need to establish uniform physical Lp moment bounds for renormalized marks. It does not control the surviving covariance itself or the newly generated exceptional activity.

## 4. Joint next cut, not a new endpoint

R02/E: use the transverse reference and separate winding block above, with the actual mixed nonlinear Hessian, Haar and constraint reactions. Derive the relative energy/Hessian and weighted inverse estimates on actual good domains with all-sector reinjection. Do not equate a generated Hessian to the flat Gaussian inverse covariance. R03/04/05: normalize the actual gauge marginal in the physical chart, including its fifth-direction dependence; 4D universal beta coefficient and 1/4 incoming contraction do not transfer to five dimensions by symbol substitution. R06/07: use the actual marked conditional covariance source in #1573 and the inherited-defect comparison with the Lp extension; prove new coarse-root bounds and actual moment caps. R08/09/B: apply the existing direct one-physical-slab retained Dirichlet / residual forgetting estimate only to the actual complete law and fixed physical duration; a static Gaussian KK stiffness is not a time transfer gap. R07/E/C also retain joint marks, contacts and OS continuity on same physical source.

B/D/G: same quadratic elimination already occurs in GoldenCoupledConstitutiveRelaxationExact, but actual constitutive stiffness is an induced Hessian, with the negative score covariance from KKAdmittedSharedPeriodicFibreExact; statistical defect removal controls the full signed budget only with actual tail/moment inputs. It cannot supply material/detector rates or select fivefold versus sixfold unconditionally. C: actual seven-level optical channel has independent CP/continuous convergence obligations; do not import a Wilson equilibrium Poincare constant into driven NV dynamics. A: intrinsic original-grade nonlinear action still distinct from Albert rigidity. The prior admitted permutation and covariance source remain intact; finish literal reflection/density admission and selected OS reconstruction using YM owners. No native or CI execution in this tranche; all source terms pending local acceptance.
