# W98 — full finite-band coupled characteristic energy and original quadratic source jet

Entry: W97 5f140e4563bad8114fbd774e15c5fdbf88411e86. Literal original retarded owner 02de72db39ea27abb598d0f586399f9d1ce3e839; W97 outer eb88ecf3; full pair 647269cb54d332f8e021eedeb2f5965088e64198; GN-to-Poincare owner 5bb7677bd208281153418c64441cddcd7b04fa66. Classical characteristic transport energy, boundary ODE coupling, trace absorption, Gronwall, and product rule are prior art. New weld is the actual 15+4 original coefficients, not a replacement wall model.

## 1. Exact wall derivative removal

Let p be the original symmetric 5x5 frame metric, h=p[:4,:4], m=(u,v_i). At the original inner wall n=0, define D h=(-(h00+tr h_sp)/2,h_i0), and pi=m_t-D h. The owner.material accelerations are m_tt=D h_t+G(t,k)(m,m_t,h)+r with r=(R0/K,Ri/w). Therefore m_t=pi+D h, pi_t=G(t,k)(m,pi+D h,h)+r. All metric time derivative terms cancel identically; both material mass denominators are bounded away from zero on [1,1.05] (w=t^-4/12>0, K=t^-2/(3 sqrt(1+t^-2))-w>0). The original boundary() normal derivative is affine in h,p_nn,m,pi,C and tangential Fourier k, with quadratic harmonic normal correction -2 V_n. Its skew remains a separate signed receiver; no symmetrization is claimed to satisfy the unsymmetrized Israel equations. Mixed p_an=0 gives mixed p_t=0. No derivatives of p_t occur in the shifted material or remaining Neumann boundary rows.

## 2. Full reduced finite-band energy with the W97 outer closure

Use packed Euclidean 15-vector P and characteristic r=P_t+N P_n, l=P_t-N P_n. The original second order metric equations give

    r_t - N r_n = A_r(t,n,k)(P,r,l)+F,
    l_t + N l_n = A_l(t,n,k)(P,r,l)+F,
    P_t=(r+l)/2,

where F=-2 N² pack(Q_reduced), and A_r,A_l contain the actual original first order coefficient matrices, -N² k²/a² term, normal drift and derivatives of N. On compact t,n and bounded |k|<=Kmax these are bounded operators. Retain both boundary traces P_0,P_d as ODE variables with derivative (r+l)/2 at the respective edge and compatible initial traces. P_n=(r-l)/(2N) propagates by the first-order equations if imposed initially.

At n=0 the incoming l satisfies l=D0 r+f0(P_0,m,pi,C,V), with diagonal D0=-1 on mixed Dirichlet rows and +1 on all Neumann rows. D0 is an isometry. At n=d the incoming r satisfies r=M l+fd(P_d,V,free data). Indeed, in the trace-reversed null coordinates, free r_IJ is prescribed and harmonic constraints solve r_Umu=-l_Lmu plus the actual tangential derivatives and connection terms of P_d and quadratic gauge. The coefficient of r in these rows is a permutation of an identity matrix. Transform back to the original packed frame; exact Frobenius squared ||M||_F²=283/48. Thus |l0|²<=2|r0|²+2|f0|² and |rd|²<=2*(283/48)|ld|²+2|fd|².

Choose positive smooth weights alpha,beta interpolating endpoints (alpha,beta)=(4,1) at n=0, (1,307/24) at n=d. Define

    E_bulk = 1/2 int (alpha |r|²+beta |l|²+|P|²) dn.

Its characteristic flux is [N(alpha |r|²-beta |l|²)/2]_0^d. By the inequalities above this is at most

    -N0 |r0|² - (Nd/2)|ld|² + N0 |f0|² + Nd |fd|².

All variable coefficient terms from integration by parts and volume lower terms are bounded by C_K E_bulk+C_K ||F||², with C_K finite for bounded k. Use E_edge=1/2 (|P0|²+|Pd|²+|m|²+|pi|²). Its derivative is bounded by eps (|r0|²+|ld|²)+C_(K,eps) E_edge + C_(K,eps)|boundary sources|² using the exact shifted ODEs and edge trace ODEs; choose eps smaller than the minimum positive flux coefficient. Consequently the combined energy obeys

    E' + c (|r0|²+|ld|²) <= C_K E + C_K (||F||²+|C,R,V,free|²),

where E=E_bulk+E_edge and c>0 independent of k in the finite band. E is positive and equivalent on the reduction-compatible space to metric H1/velocity L2 plus material position/velocity and edge traces, with constants finite on the slab. This controls ALL 15 reduced metric components and four material degrees together, including the new 10+5 outer condition. No positivity of the original indefinite Lorentzian wall Hamiltonian is assumed. No separate artificial Gauss boundary data imposed.

For smooth compatible initial/source data, the same characteristic form yields a local construction: choose time steps shorter than the minimum collar crossing time; integrate outgoing traces from the initial time slice and current volume forcing along characteristics; use the explicit incoming algebraic maps at boundary crossing, integrate the edge/material ODEs, and iterate. On each such short step differences of outgoing traces and volume integrations are O(step) times the sup norm difference of trial fields; incoming maps are bounded for fixed band, no instantaneous incoming-to-incoming loop, and edge ODE integration is O(step). Thus the characteristic integral map is a contraction for sufficiently small step (depending on K and coefficients). Continue over compact slab and propagate reduction compatibility via the first-order identities. This is a written smooth/compatible finite-band reduced existence/uniqueness route, not a completed functional-analytic maximal regularity construction for arbitrary rough data. W97 subsidiary uniqueness then applies only when the actual total Ward/Israel/Bianchi, inner Gauss/normal gauge and corner compatibility deliver its homogeneous constraint data. A solution of the reduced system alone is not a physical Einstein solution. The estimate is NOT uniform as Kmax grows: tangential k² volume terms and tangential boundary derivatives were treated as finite-band lower terms. A tangentially weighted characteristic/symmetrizer or microlocal boundary estimate remains needed for unrestricted continuum k. W96 reduced root exclusion concerns the previous outer closure, not the new spectrum.

## 3. Actual source derivative without imposing on-shell jets

From retained characteristic spline states define X=(H,R,L,R_n,L_n). The literal bulk_jets constructs W=(R+L)/2,V=(R-L)/2 and

    W_t=N V_n+(N_n-3Nc/a)V-3N W/a-N k² H/a².

Its six-jet tuple is (H,NW,V,N_t W+N W_t,N_n W+N W_n,V_n), not necessarily exact derivatives of the captured H. Keep that distinction. Compose this linear map with the actual transform(t,n,g) to Poincare six-jet A(t,n,k)X. Symbolically differentiate A. On the same tensor-product time/normal spline history the independent derivative of this represented tuple is

    d_j(A X)=A_j X+A X_j, j=t,n.

The X_j are obtained from retained spline coefficients (mixed and second normal derivatives of R,L), not from setting H_t=NW or H_n=V by assumption. Radial cubic interpolation is a fixed linear map and commutes with these derivatives. Original signed pair table, polarization, coefficient and summation order retained. This differentiates the actual reconstructed source even when first-order jets are off shell.

The original ordered Ricci O(P,Q,z) is bilinear in the two full jet triples at fixed conformal coordinate z, with its only explicit z dependence -eta tr(H d_nG)/(2z), where d_nG here means Poincare index 4 derivative. Hence

    d_j O = O(P_j,Q,z)+O(P,Q_j,z)+eta tr(H d_4G) z_j/(2 z²).

Retain original raw/swap symmetrization B=(raw+swap+raw^T+swap^T)/4. Moving frame F has diagonal F00=F44=z sqrt(1+z²), spatial z and off-diagonal F04=F40=-z². The original source Q=F^T B F differentiates as

    Q_j=F_j^T B F+F^T B_j F+F^T B F_j.

Replay computes signed Q,Q_t,Q_n and actual owner.divtrace on the raw Ricci source; retains discrepancy against immutable source sample. No replacement of source Bianchi by an on-shell equality. Independent lower-order off-shell cross residual contractions still needed. This implementation uses numerical spline/geometry evaluation and original complex NumPy ordered pair contractions, NOT a directed interval bound. Next interval port: rational fixed spline weights (W97), interval evaluation of symbolic coefficient/derivative maps with positive denominator bounds, explicit complex interval contractions of the original ordered pair, and all rounded quadrature constants/errors tracked. Still distinct from continuum/native integration error.

## 4. Execution boundary

Local files ran with exit 0: exact characteristic checker four controls (material cancellation, null map, original reflection, weights); bulk source jet six controls (literal-formula transcription of six-jet value, two geometry derivative comparisons, toy conformal bilinear product rule, two synthetic spline derivatives). Bulk controls are numerical comparisons except the symbolic construction of derivatives; not actual pinned pair/packet replay. No actual source/shared history packet available; owner replay, W96 literal replay, new coupled native evolution, continuum error, Agda kernels and physical admission unexecuted. No CI. Both controls preserve refusal flags. Finite-band construction is proof text, not formal-kernel acceptance.
