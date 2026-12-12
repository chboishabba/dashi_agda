# W99 — Joint harmonic/material glancing recovery and interval bulk source jets (2026-12-06)

Entry #1547 116afccf4a748badcc808813b903fe253be7a3ac. Reopened original retarded owner 02de72db39ea27abb598d0f586399f9d1ce3e839, full-pair 647269cb54d332f8e021eedeb2f5965088e64198, shared history e7ab0564117729dce1d639c907e227e927c06167, W93, W97 and W98. Recent 25 PR metadata reviewed. Donor ideas: #1576 at 8a36d41486f2e78555779da6ddd5181dd5d564aa (actual Fourier roadmap Docs/roadmaps/DashiExtensionFourierP020261205.md: preserve original operator under coordinate/conductor transport), #1569 05dc901da4b0964d98fd950d92794986bd541660 (homogeneous norm scale transport), #1562 b87aa3a1b7faf192e5d9a95bd12e32bea322d1c7 (boundary resolvent), #1559 968682868eac8a86ba0b35222af6f1b87ad27c06 (joint residual recovery). The last three are PR-description-level inspiration, not imported or accepted proof bodies. #1557 source positivity metadata reviewed, not imported. Classical Fourier-Laplace boundary symbols, Airy turning points, Weyl energy identity, Schur elimination and rational cubic spline/interval AD are prior art. New contribution is the explicit original F8 attachment and failure boundary.

## 1. The W98 finite-band estimate cannot be upgraded by a larger constant

For r=P_t+N P_n,l=P_t-N P_n and c=N/a, the bulk Fourier wave term -c² k²P in both equations contributes
    -c² k² Re[(alpha r+beta l)* P].
Adding (alpha+beta)c² k²|P|²/2 to the energy cancels its P_t part. The remainder is -(alpha-beta)N c² k² Re(P_n* P). Integration by parts gives volume coefficient derivatives bounded by energy, but boundary
    -1/2 [(alpha-beta)N c² k²|P|²]_0^d.
With W98 alpha>beta inner, alpha<beta outer, both contributions are positive. The layer P=e^{-kn} has half-line k²|P(0)|² / int(k²|P|²+|P_n|²)=k (finite collar has ratio k/(1-exp(-2kd))). No uniform standard trace absorption. This does not disprove all coupled uniform estimates or exhibit an actual constraint-compatible unstable solution. Preserve W98 as finite-band estimate; any frequency-uniform upgrade needs a constraint/flux cancellation or a different microlocal symmetrizer.

## 2. Exact joint flat mixed-order wall symbol

Freeze a local orthonormal wall frame, write tangential physical frequency q=k/t, Laplace z, decaying normal mode exp(-lambda n), lambda²=z²+q², Re lambda>0, Re z>0. In this section only, q is written k as in the checker. Retain derivative material/metric couplings of the actual owner but omit curvature and zero-order wall corrections; p_an=0, p_n=-lambda p, original principal normal gauge p_nn=trace(E4 h). This is a mixed-order flat model, not the full curved boundary. Set positive K,w to their frozen material coefficients. From original material stress, dr=w ik v_3+K z u, dp=w ik v_3/3+K z u, T0i=-w z v_i-K ik_i u, Ti0=-T0i. Israel yields exact traces
    h00=(6w ik v_3+10K z u)/lambda,
    hii=(2w ik v_3+2K z u)/lambda,
    h0i=(6w z v_i+6K ik_i u)/lambda,
    p_nn=-4K z u/lambda.
All other components zero. The resulting exact reduced material residuals a and harmonic C are
    a_u=(lambda³+8K lambda²-2K k²)u/lambda,
    a_v=(lambda D-6w z²-4w k²)v_3/lambda, D=z²+k²/3,
    a_i=z²(1-6w/lambda)v_i, i=1,2;
    C0=-6K lambda u, C3=-6w D v_3/lambda,
    Ci=-6w z² v_i/lambda, Cn=0.
Clock and fluid cross terms cancel, not by setting material modes to zero. Exact residual welds:
    a_u+(lambda+8K)C0/(6K)=-2K k² u/lambda,
    a_v-(1-lambda/(6w))C3=-2w k² v_3/lambda,
    a_i-Ci=z² v_i.
Thus zero joint rows force u=0, v_i=0 and v_3=0 (for k!=0 from second weld, for k=0 from C3 since z!=0). This recovers every flat branch including acoustic resonance and transverse degeneracy; no division by the reduced clock/fluid determinant.

Stronger uniform flat trace bound: let Re z>=gamma>0, W=|z|+|k|. Factor lambda²=(z+ik)(z-ik), so |lambda|²>=gamma max(|z|,|k|)>=gamma W/2. Similarly |D|>=gamma max(|z|,|k|/sqrt(3))>=gamma W/(1+sqrt(3)); |lambda|<=W and |lambda|>=gamma. Hence |u|<=|C0|/(6K gamma), |v_3|<=(1+sqrt(3))|C3|/(6w gamma), |v_i|<=gamma^-2(|a_i|+|Ci|). Inserting C0,C3,Ci directly into the metric trace formulas gives max-entry norm |p|_max <= (10/3+1+sqrt(3)+1)gamma^-1 |C|_max < 8 gamma^-1 |C|_max. This bound is independent of k and K,w in the metric trace (K,w cancel), conditional on the exact homogeneous flat metric rows and scalar decaying admittance. It is NOT a bound for arbitrary normal forcing, curved propagation, or full energy. With nonzero flat metric residual g, the eliminated trace adds g/lambda and the harmonic residual includes terms of order Wg/lambda, possibly large near glancing. The proper source norm still needs construction.

## 3. Actual collar clock glancing is Airy, not flat square root

Original a=t cosh(n)-B sinh(n), c=B cosh(n)-t sinh(n), B=sqrt(1+t²), N=c/B. Differentiate (N/a)_n=1/(B a²)>0. For fixed t, the original frozen principal normal coefficient is
    z²/N² + k²/a²
with comoving k (now k>=0). At clock grazing z=i k/t, set b=1/a²-1/(t²N²); b(0)=0 and b_n(0)=2/(B t³)>0. Use epsilon=k^(-1/3), n=epsilon² x, z=i k/t+epsilon^-1 sigma. Multiply original second order normal equation by epsilon^4. On bounded x,sigma,t, principal scalar limit is
    P_xx=(A x+zeta)P, A=2/(B t³), zeta=2i sigma/t.
Original connection terms of order k,z become O(epsilon), normal drift O(epsilon²); principal geometric Taylor remainder O(epsilon²) on bounded x. This is local coefficient convergence, not convergence of the selected full finite-collar normal frame/admittance. In this limiting scalar model take the recessive Airy solution f(x)=Ai(A^(1/3)x+zeta/A^(2/3)), with admittance mu=-f'(0)/f(0); lambda_eff=k^(2/3)mu. For Im zeta>0 (Re sigma>0), f(0)!=0 because a zero would be a Dirichlet eigenfunction of the real self-adjoint half-line -d²/dx²+A x at nonreal eigenvalue. Multiplying the ODE by conjugate f, integrating and using decay gives exact
    mu |f(0)|² = int (|f'|²+A x |f|²+zeta |f|²) dx.
Thus Im mu has the same strict positive sign as Im zeta. The actual derivative material wall relation with general scalar admittance, before using any flat dispersion identity, is
    a_u = (z²+(k/t)²+(8K z²+6K (k/t)²)/lambda_eff)u.
Rescale by k^(-4/3); the leading clock row is (zeta-2K/(t² mu))u. Its root requires mu=2K/(t² zeta), of strictly negative imaginary part when Im zeta>0, contradiction. The leading harmonic clock residual, rescaled by k^(-2/3), is -6K zeta u/mu. Opposite frequency is conjugate. This proves exclusion of growing roots of the leading scalar Airy clock wall model for Re sigma>0; it does not prove exclusion for the full variable-coefficient matrix collar or bounded growth detuning Re sigma->0. No claim that every actual root lies in this scaling. The next sharp lemma is actual 15-component W97-selected admittance convergence on bounded sigma subsets Re sigma>=delta>0, with rates, using the elliptic barrier for x beyond fixed L and a uniform outer symbol bound. Then need residual estimates down to Re sigma->0, acoustic and transverse charts, non-glancing region and variable-time frequency-uniform energy. Preserve W96 old-closure certificate separately.

## 4. Directed interval reconstruction of the actual finite represented bulk source

W98 numerical chain rule is retained. W99 uses binary64 captured samples as exact rational inputs to the not-a-knot tensor-product spline (time, normal, then fixed-radius interpolation). It does not enclose the owner's floating-point spline construction rounding. Eliminate endpoint second derivatives using not-a-knot relations and solve the tridiagonal adjoint over exact rationals to produce each value/first/second derivative weight. O(N) rational arithmetic operations per query, not a claim of O(N) bit complexity. Original X=(H,R,L,R_n,L_n) and its independent t,n derivatives come directly from this representation; no on-shell identification of H_t or H_n. At fixed k use interval first-order duals (v,t,n); differentiate all original GN geometry, Wt reconstruction, Poincare six-jet transformation, ordered pair contractions, raw/swap symmetrization and moving-frame conversion. Indexed interval implementation of the pinned ordered Ricci avoids unsupported object einsum. Preserve explicit conformal derivative and all mixed Fourier terms. Bianchi receiver uses original normal-parallel frame divtrace with original connection coefficients, independent Q_t,Q_n. All signed complex lanes are retained as outward-padded endpoint bounds. Source table uses original rounded weights, radii, projectors, coefficients as fixed constants; radius outside spline support fails closed. Conditional on interval primitive and endpoint-conversion correctness. Each actual replay requires original owner pins, full source identity and shared digest, explicit clock/mode/normal index, and retains source/shared SHA256 and midpoint discrepancy from original packet. No native integration, quadrature, original floating-point error or continuum enclosure, no first-order off-shell Bianchi cancellation assumption. Need actual pinned nonzero packet, full row coverage, original float correspondence, source cross-residual and gauge derivative receiver, then interval transport to coupled evolution. Do not call a raw residual physical source admission.

## 5. Executed controls and remaining endpoints

Local literal joint checker blob dc5a53df64f525435c709214fe5561d49c04fa52 (7 grouped exact controls), Airy checker d6176199004471b9548b6606cdbf3bee7f28f7d1 (6 grouped exact controls), interval checker bcc425bf8aac972471e9029df86f2e1ce329ebef (6 grouped local controls: rational cubic value/first/second, tensor history mixed jets, independent diagonal TT Ricci, conformal term, differentiated frame identity, manufactured nonzero pair path/zero Bianchi). Each ran locally OPENBLAS_NUM_THREADS=1 timeout 90 with exit 0; remote Git blobs match local bytes. Original actual source/shared packets absent; full owner replay, full interval coverage, original W96 literal replay, new coupled native evolution, actual matrix Airy admittance convergence, formal kernels and physical admission remain unexecuted. No CI. D1 weak ADM graph, D2/D3 original nonlinear continuation, G3/G4 actual native histories, W69 archive and physical source/response remain in controlling roadmap. No endpoint promotion.
