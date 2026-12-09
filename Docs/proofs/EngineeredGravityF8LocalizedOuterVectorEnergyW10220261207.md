# W102 — Localized outer multiplier, uniform transverse material energy and non-turning normal charts (2026-12-07)

Entry #1547 ff4c514fa7418be332ca0cd376458b7827050c1a. Reopened original material/boundary/divtrace 02de72db39ea27abb598d0f586399f9d1ce3e839, W97 outer/subsidiary proof 3c84f69aaceb2b613ca080abf1986e778c7da835, W101 0982d280d43223e0ee70370bb9fd494b0f32c430. Original normal operator W95/W100 retained. Prior art: Kreiss–Winicour, Problems which are well posed in a generalized sense with applications to the Einstein equations, CQG 23 (2006), doi:10.1088/0264-9381/23/16/S07; Kreiss–Reula–Sarbach–Winicour, Well-posed initial-boundary value problem for the harmonic Einstein equations using energy estimates, CQG 24 (2007), doi:10.1088/0264-9381/24/23/017; same authors, Boundary Conditions for Coupled Quasilinear Wave Equations with Application to Isolated Systems, CMP (2009), doi:10.1007/s00220-009-0788-2; Babiuc–Kreiss–Winicour, Constraint-preserving Sommerfeld conditions for the harmonic Einstein equations, PRD 75 (2007), doi:10.1103/PhysRevD.75.044002. Literature metadata/abstracts inspected, not a claim to import a theorem about this material wall. Localized multiplier, triangular hierarchy, ODE flux correction and exponential dichotomy are classical. New work is explicit F8 coupling/coefficients and boundary signs. Written analysis not formalized.

## 1. Localized outer multiplier controls the full 15-row hierarchy

Write rho=a³/N, b0=N a³, c0=N a. Original packed metric equation has scalar principal operator
 rho P_tt=(b0 P_n)_n-c0 k² P+L(P,P_t,P_n,ikP)+rho S
with all lower matrix coefficients bounded on original compact slab. Choose a smooth positive definite Hermitian weight H(n), Euclidean packed at inner wall, at outer wall equal to the pullback of the weighted Euclidean norm of the trace-reversed null components q=V^T(p-E tr(Ep)/2)V (W97). Transformation is fixed invertible; interpolate positive forms in the collar, retaining bounded derivatives. Choose smooth chi(n), zero in an inner neighborhood, chi(d)=1/2, 0<=chi<=1/2. Use multiplier P_t+chi N P_n in the H inner product. Energy is
 E_b=1/2 int [rho |P_t|_H²+b0 |P_n|_H²+(c0 k²+rho)|P|_H²+2 rho chi N Re<P_t,P_n>_H].
Cross term bounded by chi times sum of derivative energies because b0=rho N². Positive equivalent energy uniformly in k. Integration by parts yields lower coefficient/weight/multiplier derivative volume terms <=C E_b+C||S||² (k-linear terms controlled by tangential energy). The outer flux, divided by N² a³, for each null component is
 Re(T* X)+chi/2 (|T|²+|X|²-|Y|²)
 =3/8 |F|²-1/8 |U|²-1/4 |Y|²
with T=q_t/N, X=q_n, Y=ik q/a, F=T+X, U=T-X. At inner wall chi=0, H=I, hence only standard flux -b0 Re<P_t,P_n> in original packed coordinates. No positive k² trace there from multiplier.

W97 exact hierarchy after separating lower connection terms: ten F_IJ are prescribed (I,J=L,1,2,3); next four F_Umu=-U_Lmu+2Y_3mu+g_mu for mu=L,1,2,3; final F_UU=-U_LU+2Y_3U+g_U. Single rotated Fourier axis; g includes signed prescribed total harmonic source and bounded zero-order connection terms of q. Each U or Y in the preceding group is used at most once in the subsequent group (within its own lane). Use weights w0=4096,w1=64,w2=1 on these groups. Each dependent |F|²<=3(|U|²+4|Y|²+|g|²). In normalized weighted flux preceding U margin >=1/8-9/(8*64)=55/512; Y margin >=1/4-(9/2)/64=23/128. Last group retains full margins. Free F rows are source-only. This bounds flux by -c(sum|U|_w²+sum|Y|_w²)+C(|free|²+|g|²); g lower-order term <=C|P(d)|²<=C E_b by 1D trace inequality (mass shift). The same triangular relation bounds F in terms of U,Y,data; shrink c if also retaining all T,X traces in the dissipation. Thus
 E_b' + c (|P_t(d)|²+|P_n(d)|²+k²|P(d)|²)
 <= C E_b+C||S||²+C|outer_data|² - b0(0) Re<P_t(0),P_n(0)>.
All constants independent of k. In particular, this is the actual all-component outer estimate, not an assertion of dissipativity of the unweighted W97 graph. It does not yet pay arbitrary inner material feedback. Exact scalar flux algebra and hierarchy weights executed; lower-order trace estimate written. Differentiate E_b with smooth coefficients, no frozen-to-variable theorem assumed. S includes original reduced source after projection, not source-admitted data.

## 2. Uniform transverse material energy on the literal vector sectors

For each A=1,2 retain x=p_0A,y=p_3A,h=p_4A,v=m_A, with k along 3. Original operator, wall and W97 split preserve this helicity sector (SO(2), no transverse anisotropy). On inner wall h=0, y_n=0, and original symmetrized Israel gives
 x_n=3(w-K)x-6w(v_t-b v)
where b=1/t, w=b^4/12, K=b²/(3 sqrt(1+b²))-w. The unsymmetrized skew in this component vanishes by 3(w+K)=B-1/B, B=sqrt(1+b²). From original v_tt=x_t+b v_t-b² v+R_A/w, define pi=v_t-x. Then
 v_t=pi+x, pi_t=b(pi+x)-b² v+R_A/w,
 x_n=A0 x+C0 pi+H0 v+g_x,
 A0=-3(w+K), C0=-6w, H0=6wb.
Allow independently specified vector source derivatives g_x,g_y from original Israel data and homogeneous h at inner wall; y_n=g_y. Harmonic normal correction is scalar, not vector. Source skew compatibility remains separate. With J=b0(0)=t³, define wall correction
 E_w=J[A0 |x|²/2+Re x*(C0 pi+H0 v+g_x)+Re y* g_y]+M(|v|²+|pi|²)/2
(all x,y traces at n=0). Its derivative cancels the entire inner work -J Re(x_t* x_n+y_t* y_n); h_t=0. Remaining terms contain bounded coefficients, x,y,v,pi, their allowed ODE derivatives, g,g_t,R, not x_t or y_t traces. For sufficiently small trace epsilon, |x(0)|²+|y(0)|²<=epsilon int |P_n|²+C_epsilon int |P|²; augment E_b by a sufficiently large k-independent L2 mass and E_w by sufficiently large M. For forced g add a positive C|g|² to energy (coercivity via Young and same trace inequality); derivative bounded by C(|g|²+|g_t|²). For homogeneous g=0 resulting energy equivalent to bulk wave energy plus |v|²+|pi|², with constants independent of k. For nonzero g include the source norm in endpoint equivalence. Thus
 E_vec' + c outer_trace <= C E_vec+C(||S_vec||²+|outer_data_vec|²+|R_A|²+|g|²+|g_t|²).
No k-dependent derivative of material enters this estimate: transverse v has no tangential stiffness. With compatible smooth solutions it is a genuine variable-time, all-frequency a priori vector estimate. It does not claim existence/regularity for arbitrary rough data or zero subsidiary forcing; W97 subsidiary/source compatibility remains required for physical solutions. Nonzero mixed Dirichlet data need a separate lift. The two real vector polarizations can be summed. Frozen analog for Re z>=Gamma follows by taking the same quadratic multiplier of the frozen exponential and replacing E' by 2 Re z E (coefficients frozen; g_t=z g); yields a source-weighted resolvent a priori estimate, not arbitrary-source physical solvability. Tensor W101 unchanged.

## 3. Exact obstruction to copying this energy into the scalar/longitudinal sector

Retain original material clock u and longitudinal v3, shift pi=m_t-Dp as W98, D_u p=-(p00+p11+p22+p33)/2, D_v p=p03. Let Bm be coefficient of m_t in wall normal derivative (order-zero stress, not the full wall map). On packed entries (00,11,22,33,44,03),
 Bm_u=(-10K,-2K,-2K,-2K,4K,0)^T,
 Bm_v=(0,0,0,0,0,-6w)^T.
Exact D Bm=diag(8K,-6w). Here w,K>0 on slab. To extend the simple shifted wall correction to nonzero tangential material stiffness, take positive metric weight H and positive material weight L (commuting with stiffness diagonal S=diag(1,1/3)), add boundary cross term J Re p* H Bm pi and material energy half(pi* L pi+q² m* L S m). The dangerous q² terms from pi_t=-q² S m+... and m_t=pi+Dp cancel by this ansatz only if J H Bm = D* L (S invertible). Multiplying the v column by Bm_v* gives J Bm_v* H Bm_v=-6w L_vv<0, impossible. This is a genuine sign obstruction to this PARTICULAR positive local ansatz, not a no-go for nonlocal, constrained, mixed or other scalar energies, nor proof of a physical instability. Need a different symmetrizer or joint gauge reduction, including tangential metric/material terms and source image. Do not turn negative canonical terms into positive by hand. Note scalar stress derivatives of ik m produce further terms; they do not supply a q² m p cancellation in this restricted ansatz, and are not dropped in any claimed estimate. No scalar uniform variable-time result.

## 4. Full non-turning normal chart for the frozen scalar/vector remainder (all 15 components)

Let W=|z|+k, k>=0, gamma=Re z, frozen t in [1,1.05]. Consider any of these regions with fixed separation eta>0:
 (a) gamma>=eta W; or
 (b) |Im z| >= (max_[0,d] N/a+eta) k, including k=0 directly,
with gamma>=Gamma>0, W sufficiently large. Region (b) includes the strictly propagating whole collar and, together with (a), |z|/k sufficiently large and k=0. On these regions
 lambda(n)=sqrt(z²/N²+k²/a²), Re lambda>0,
 c W<=|lambda|<=C W, Re lambda>=c gamma, |lambda'/lambda|<=C.
Proof: for (a) use product (z/N+i k/a)(z/N-i k/a), each factor >=gamma/N; for (b) with k>0 use the positive speed separation in imaginary parts and compare |z|+k; for k=0 lambda=z/N exactly. Re lambda>=gamma/N since adding a nonnegative real number to (z/N)^2 increases the real part of its square root in the right branch (or by the explicit formula); derivative by differentiating lambda². The original normal equation is P_nn=lambda² P+R P+D_n P_n+f with ||R||<=C W, ||D_n||<=C. Set a_+=(P+P_n/lambda)/2, a_-=(P-P_n/lambda)/2. Direct derivative yields
 a_+'=lambda a_++C_+(a_+,a_-)+f/(2lambda),
 a_-'=-lambda a_-+C_-(a_+,a_-)-f/(2lambda),
where coefficients C_± bounded independently of W by the estimates above. This uses literal normal equation, not replace curved transfer by a flat dispersion relation.

W97 outer graph P_n=G P+g gives
 a_+(d)=R_d a_-(d)+g_d,
 R_d=(lambda I-G)^-1(lambda I+G), g_d=(lambda I-G)^-1 g.
For growing-right mode the W97 normalized triangular principal symbol has inverse uniformly bounded, because the divisor z/N+lambda has magnitude comparable to W, and the ratios (z/N-lambda)/(z/N+lambda) and k/(a(z/N+lambda)) bounded by one (right branch). Normal derivative coefficient is constant invertible; all geometric lower-order terms bounded. Hence ||(lambda I-G)^-1||<=C/W, ||R_d||<=C, for large W. Nonzero g retained. At inner prescribe P(0)=p (for constructing normal response, not replacing material condition), a_-(0)=p-a_+(0). Write diagonal propagation integrals with a_- forward, a_+ backward. For zero C_± the endpoint relation has coefficient I+e^(-2 integral lambda)R_d, inverse bounded by two for Gamma large enough. Inhomogeneous C_± terms treated as prescribed volume sources in these integral formulas. The diagonal inverse from bounded forcing to sup amplitudes is <=C/gamma by exponential kernels (also at the coupled endpoints); from L2 forcing to sup amplitudes <=C/sqrt(gamma). For Gamma large, the C_± perturbation is a contraction on sup amplitudes, with uniform constant <=1/2. Thus the full normal solution satisfies
 ||a||_inf<=C(|p|+|g|/W+||f||_2/(W sqrt(gamma))),
 and
 a_+(0)=O(exp(-2c gamma d)+1/gamma)p+O(|g|/W+||f||_2/(W sqrt(gamma))).
Consequently P_n(0)=-lambda(0)p+E p+j with ||E||<=C W(exp(-2c gamma d)+1/gamma), |j|<=C(|g|+||f||_2/sqrt(gamma)). Fix Gamma so E/W is sufficiently small compared to c; this is quantitative in unknown coefficient constants, not an explicit interval threshold. Boundary feedback then admits a stable inverse without any Airy pole.

Inner original mixed rows prescribe p_M=g_M; remaining eleven rows P_n=G0 p+Bm(z,k)m+g_N have ||G0||<=C, ||Bm||<=C W. Principal normal restriction -lambda I has singular values >=cW. Absorb E and G0, keep mixed forcing contribution O(W)|g_M|. This gives
 |p|<=C(|m|+B_src),
 B_src=|g_M|+(|g_N|+|g|+||f||_2/sqrt(gamma))/W.
Material residual D_mat m+lower(m,p)=r_mat. D_mat=diag(z²+k²/t²,z²,z²,z²+k²/(3t²)); each modulus >=c W² in (a) or (b), by factorization and speed separation (max N/a>=1/t). All original lower material terms <=C W(|m|+|p|). Thus for W sufficiently large,
 |m|<=C(W^-2 |r_mat|+W^-1 B_src),
 |p|<=C(B_src+W^-2 |r_mat|).
Together with normal response sup bound these are explicit source-scaled reduced frozen inverses, including nonhomogeneous normal/outer data, in the stated non-turning regions. In particular no homogeneous growing roots for gamma>=Gamma there. All additional harmonic, Gauss, skew equations retained as independent compatibility: after solving reduced data check actual joint rows; equivalently b in image of full joint A. No arbitrary projection or least-squares admission. This is a proof of a source-scaled boundary/normal-amplitude estimate, not the desired unrestricted physical PDE resolvent in an energy norm. No spectral estimate asserted for interior turning, intermediate clock detuning, outer glancing or finite W outside these chart hypotheses.

## 5. Acceptance and scope

scripts/check_engineered_gravity_w102_energy_charts.py local Git blob e13ce937ec1ab0f68848c3ab81c71c6af0a62977; eight grouped exact SymPy controls, OPENBLAS_NUM_THREADS=1 timeout 90 exit 0. Receipt Git blob c40762591ab94daf4950c0bbc8cc1381c12ab02a. Exact flux, margins, transverse original Israel shift/skew and derivative cancellation, scalar sign obstruction and normal change identities tested. This is a symbolic transcription of the pinned formulas; no literal original-owner coupled run, no full matrix normal sample, no interval certification of constants. Next complete interior turning/outer glancing and intermediate detuning or bypass using a scalar constrained energy with actual source-weighted estimates. Source replay, independent gauge and cross-residual, compatible native evolution, W96 literal old-closure replay, D1/D2/D3/G3/G4 and physical endpoints remain open. No CI or formal kernel.
