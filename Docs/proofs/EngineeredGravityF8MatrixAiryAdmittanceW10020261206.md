# W100 — actual matrix Airy admittance, two-end elliptic weld, and pole-safe trace charts (2026-12-06)

Entry #1547 f0f330229c7787502a957ddca3cece7f935fd398; literal W95 normal coefficient factorization 85c3668d2a636bcf6b1ef75d28838ec56173e893, W93 523c29fb0ba9bf61d4d0cce45e1169f76a604e80, original retarded owner 02de72db39ea27abb598d0f586399f9d1ce3e839, W97 outer eb88ecf3cdfff5293ec92c0e32622614c23aebf3, W99 Airy d6176199004471b9548b6606cdbf3bee7f28f7d1. Classical coercive forms, Lax–Milgram, compact resolvent, Airy turning point, Dirichlet-to-Neumann reduction and Schur elimination are prior art. New weld is these estimates on the actual F8 matrix coefficients and the W97 10+5 outer boundary. No Agda kernel, interval-normal replay, actual source or native physical admission.

## 1. Full scaled equation on the whole original collar

Let t in [1,1.05], d=1/8, k>0, e=k^(-1/3), x=n/e², D=d/e², z=i k/t+sigma/e; sigma in an arbitrary fixed compact set. Put B=sqrt(1+t²), a=t cosh(n)-B sinh(n), c=B cosh(n)-t sinh(n), N=c/B. Exact t c-B a=sinh(n) gives
    b(n)=1/a²-1/(t²N²)=sinh(n)(t c+B a)/(t² c² a²).
On the whole fixed original collar all denominators are strictly positive, b(0)=0, b(n) comparable to n, b'(0)=A=2/(B t³). Set zeta=2i sigma/t. The literal W95 packed 15-vector normal operator (no normal conjugation) becomes
    P_xx = (V_e I+R_e)P + d_e P_x,
    V_e=e^-2 b(e²x)+(zeta+e² sigma²)/N²,
where R_e consists of all remaining original scalar and matrix terms, including 3hz/N, L0, L3, U3 and curvature; ||R_e||<=C e, |d_e|<=C e² uniformly on [0,D]. Because z,k=O(e^-3) and each geometric coefficient is bounded, these estimates are immediate from the explicit W95 terms, not an assumption about the spectrum. Also
    Re V_e >= c0 x-C0,
    |V_e-(Ax+zeta)| <= C e²(1+x+x²),
    |V_e'|<=C.
For compact Re sigma>=delta>0 and e sufficiently small Im V_e>=c_delta>0. Constants may depend on the compact parameter region and delta, but not on e. This is global scaled potential control, stronger than coefficient convergence on bounded x.

## 2. Two-end Dirichlet resolvent, uniformly on the growing chart

Use H^1 functions with zero traces at both ends, norm E²=int(|u'|²+(1+x)|u|²). For L_e=-d²/dx²+d_e d/dx+V_e I+R_e, combine Re form with a sufficiently large fixed positive multiple of Im form. This is the real part of a fixed complex rotation/multiple of the form. The lower potential bound and strictly positive Im V_e absorb the negative C0 and supply a positive uniform bound c E²; the O(e),O(e²) matrix/drift terms are absorbed by Young for small e. Thus the Dirichlet problem is invertible by complex Lax–Milgram, with ||u||_E<=C||F||_L2 (indeed E-dual forcing also works for the form estimate). Ordinary finite-interval regularity supplies H² for L2 forcing. All estimates use positive Euclidean packed norm, not indefinite Lorentz metric. No normal transfer through an exponentially ill-conditioned growing basis is needed.

For endpoint derivative estimates of an inhomogeneous correction with homogeneous Dirichlet data, restrict to [0,1] at the inner end: local H² control and the one-dimensional trace inequality give |u'(0)|<=C||F||. At the outer strip [D-e,D], (1+x)~e^-2, hence ||u||_L2(strip)<=C e||u||_E; ||u''||_L2(strip)<=C e^-1||u||_E+||F||, using |V_e|<=Ce^-2. The elementary derivative trace estimate there gives |u'(D)|<=C e^-1/2||F||. These are polynomial estimates, not a claimed exponential dichotomy.

## 3. Recessive left and growing-right lifts

Let f=Ai(A^(1/3)x+zeta/A^(2/3)), normalized f(0)=1 on the compact growing chart. This is legal because a zero is a nonreal eigenvalue of the self-adjoint real Airy Dirichlet operator, impossible. Uniform decay of f and f' on compact t,sigma, with all fixed polynomial moments in L2, follows from the classical Airy asymptotics along the positive real direction. Multiply f by a smooth cutoff equal to one on [0,D/3] and zero on [2D/3,D]. Apply L_e to this lift. The potential difference bound, O(e) matrix, O(e²) drift and exponentially small cutoff remainder yield residual L2 O(e). Correct with the Dirichlet inverse above. Denote by U_L the resulting 15x15 exact left trace solution, U_L(0)=I, U_L(D)=0. Then
    U_L'(0)=-mu I+O(e),
    U_L'(D)=O(e^(1/2)),
where mu=-f'(0).

For right trace U_R(0)=0,U_R(D)=I, put kappa=sqrt(V_e(D)), Re kappa>0. Uniform Re kappa comparable to e^-1 and |kappa| comparable to e^-1 because b(d)>0. Lift exp(kappa(x-D)) times a fixed smooth cutoff supported in [D-1,D], equal to one near D. Its residual L2 is O(e^(3/2)): V_e varies by <=C|D-x|, matrix is O(e), drift applied to the exponential is O(e), and the cutoff region is exponentially small. Correct by the same Dirichlet inverse. The trace estimates yield
    U_R'(D)=kappa I+O(e),
    U_R'(0)=O(e^(3/2)).
These estimates retain all 15 original matrix components and all normal collar geometry. The far-boundary correction is controlled polynomially; exponential smallness of the full off-diagonal Dirichlet-to-Neumann block is not asserted.

## 4. Actual W97 outer graph eliminates the right trace

At n=d, W97 gives P_n=G(t,k,z)P by its exact invertible derivative coefficient, where G is linear in z,k plus bounded geometric connection terms. In scaled coordinates P_x=e² G P. For arbitrary left trace y, write P=U_L y+U_R v. Then
    (U_R'(D)-e²G)v=-U_L'(D)y.
The principal growing-right normalized outer symbol is exactly the W97 triangular system in trace-reversed null coordinates: use positive normal exponent k sqrt(b(d)), temporal frequency i k/(t N_d), tangential frequency k/a_d. The divisor i/(t N_d)+sqrt(b(d)) is nonzero, and the ten free outgoing rows and five harmonic rows solve successively the ten free entries, UL/UA and UU. In the fixed packed coordinates the normal derivative coefficient is invertible. It follows that sqrt(b(d))I-G_lead (G_lead=lim G/k) is invertible, uniformly on compact t, by continuity. More explicitly, e kappa=sqrt(b(d)+O(e²)) and e³G=G_lead+O(e²) uniformly on compact sigma. Therefore e(U_R'(D)-e²G)=sqrt(b(d))I-G_lead+O(e²); Neumann inversion yields ||(U_R'(D)-e²G)^-1||<=Ce. In particular v=O(e^(3/2)) y.

Consequently the actual W97-selected full matrix Dirichlet-to-Neumann map at the inner wall exists and satisfies
    M_e=-P_x(0)/P(0)=-U_L'(0)-U_R'(0)(U_R'(D)-e²G)^-1(-U_L'(D))
         =mu I+O(e).
The correction to the inner Dirichlet map from outer elimination is O(e³). The notation / denotes a matrix graph, not entrywise division. This is a written rate proof on compact Re sigma>=delta, using actual full operator and W97 graph; constants not explicitly numerically enclosed or kernel checked. Neither the W96 old outer spectrum nor the scalar flat admittance is substituted.

## 5. Reduced 19-row wall inverse on the growing clock chart

At the inner wall rescale p=e^-1 hbar, keep material m=(u,v), and scale the four mixed metric Dirichlet rows by e, eleven remaining normal rows by e³, clock acceleration residual by e^4, three fluid acceleration rows by e^6. Since M_e=mu I+O(e), the leading metric rows are exactly the W99 derivative stress/Israel rows with normal admittance mu. mu is bounded away from zero on compact Re sigma>=delta by its positive imaginary part. Leading hbar_an=0, hbar_nn=trace(E4 hbar_tan), and
    hbar00=(6w i v3+10K i u)/(t mu),
    hbar_ii=(2w i v3+2K i u)/(t mu),
    hbar0i=(6w i vi+6K i delta_i3 u)/(t mu).
The actual owner time-independent geometric wall corrections and h contribution to stress are lower order after row scaling; the terms linear in z,k are retained. Substitution in the clock residual cancels v3 exactly, yielding leading clock row (zeta-2K/(t² mu))u. Fluid transverse leading rows are -vi/t², longitudinal -2v3/(3t²). The clock scalar is nonzero by W99 Weyl sign: Im zeta>0 and Im mu>0, so zeta=2K/(t² mu) is impossible. Thus the limiting 19-square scaled reduced wall matrix is invertible with bounded inverse on compact parameters. The full matrix differs O(e) in these coordinates (all metric coefficients bounded, e² corrections to z/k, no division by any reduced determinant). Neumann perturbation supplies uniform inverse in exactly these scaled coordinates for sufficiently small e. Hence the full reduced original frozen collar with new outer closure has no growing clock-glancing mode for sigma in a compact Re sigma>=delta and sufficiently large k; a fortiori the joint harmonic subset has no such mode. This does NOT cover fixed positive Re z when sigma real part tends to zero, arbitrary sigma, other frequency charts or variable-time energy. Nonhomogeneous outer and normal volume data need their own trace-weighted receiver norms.

## 6. Pole-safe continuation towards real Airy parameters

The preceding rate argument can be extended as a chart statement for any fixed compact complex zeta set, including real Dirichlet/Neumann eigenvalues, by choosing either value or derivative as the left normalization. At each (t,zeta), f(0),f'(0) are not simultaneously zero (ODE uniqueness), so take a small compact neighbourhood where the chosen value or derivative is bounded away from zero. The homogeneous Airy half-line operator with that left Dirichlet or Neumann boundary and decay at infinity has no kernel there. To replace the positive-imaginary-part coercivity, use a compactness proof of uniform finite-interval resolvent on this chart. For homogeneous chosen left boundary and right Dirichlet,
    ||u||_E² <= C||u||²+C||L_e u|| ||u||
by real form estimate (small drift and matrix absorbed). If the desired estimate failed along e_j->0, choose ||u_j||_E=1 and ||L_ej u_j||->0. Extend by zero at right endpoint; tight L2 tails follow from the x weight, and local H1 compactness gives strong L2 subsequential convergence to a nonzero half-line function by the displayed inequality. The limit is in the weighted energy space and satisfies the scalar Airy ODE componentwise by local coefficient convergence. The selected homogeneous left boundary passes in the weak formulation (for Neumann use free tests at x=0). Decay selects the recessive solution; chart normalization nonzero contradicts its homogeneous trace. Therefore the uniform estimate holds, for all sufficiently small e. Finite-interval Fredholm alternative gives existence (elliptic second-order matrix ODE with separated Dirichlet/Neumann principal conditions, compact lower-order perturbation of a shifted invertible reference). The left/right lift estimates of sections 3–4 now apply with the selected boundary type, using local H² for both inner value and derivative. Thus the full selected normal space has a pole-safe frame
    (P(0),P_x(0))=(f(0) I,f'(0) I)+O(e)
when f is normalized by the selected nonzero trace. This is not a globally bounded DtN at a Dirichlet pole: it is convergence of the subspace in overlapping trace charts. Finite covering gives uniform chart estimates on compact t,zeta. The proof is qualitative in constants and assumes the stated classical Airy decay; no interval cutoff threshold.

At real scalar clock roots away from Airy poles, the equation zeta mu=C>0 implies zeta!=0, mu!=0 and mu' = int_0^infty f²>0 for real normalized f, by differentiating the ODE, Wronskian integration and decay. Thus d(zeta mu)/d zeta= C/zeta+zeta mu' is nonzero. At f(0)=0, the pole-free scalar determinant -zeta f'(0)-C f(0) is nonzero because zeta!=0 and f'(0)!=0; at f'(0)=0 it is also nonzero. At a regular simple real clock root (both traces nonzero) the limiting 19-row reduced matrix has just the scalar simple zero; the uniformly O(e) comparison gives distance O(e) of actual roots in a small neighbourhood to this root, hence Re z=O(1) in that neighbourhood, not proof of stability or location/sign of the O(1) shift. At real Airy trace zeros the limiting metric block loses rank in the mixed or Neumann rows; must use the full joint harmonic/Gauss/Israel residual and correct scaling, not divide by f or f'. This is the remaining near-real resonance weld. Need acoustic/transverse/non-glancing charts, forced-source image/weighted norms and a variable-time estimate. Do not promote this local spectral chart to all frequencies.

## 7. Executed local matrix diagnostics

Checker scripts/check_engineered_gravity_w100_matrix_airy.py blob 597876a43dce4c449895ef615eab1171f9200e60, commit 72df8fd0. Literal committed bytes ran locally with OPENBLAS_NUM_THREADS=1 timeout 90, three symbolic identity controls, six full 15x15 floating Riccati comparisons, each at two tolerances. Uses transcribed W95 coefficients and W97 graph, not a scalar surrogate. Optional --owner compares original W93/W97 owners (not executed here). Matrix norms at t=1,sigma=1+0.2i: k=512 0.4414487049583258; 4096 0.23308510476816272; 32768 0.11992862759873202. At t=1.05,sigma=0.5-i: 0.34696678799985914, 0.1739771975220657, 0.08741523010225011. Scaled errors bounded on these samples, numerical refinement difference of error norms <6e-10 (not an error bound). No certified numerical root exclusion or explicit uniform threshold. Written proof and executed controls separated. Original owner replay, actual bulk/source/gauge interval replay, native coupled evolution, full physical/ADM/nonlinear endpoints remain open. No CI.
