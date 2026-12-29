# W73 — coercive W54 reduced stationary quadrupole on actual W69 tube family (4 Dec 2026)

Scope: reduced stationary charge-even l=2 equations in the W52/W54 separately prepared two-integral ensemble, on the inherited matched W69 backgrounds. Not the dynamically accessible orbit-projected Hessian, complete free polar metric inverse, nonlinear branch, Casimir-preserving preparation or physical admission. Entry head 91492d7d0323213d865e5b68b5ab08da38333422. Recovered W54 source blob 3590d29cd6bf19e78df223e38d3053bdc3daaede, W53 Jordan/fixed-count, W66 scalar/mass curvature, W62 exterior and W72 conformal/receiver. Prior art and attribution: stationary Einstein–Vlasov constructions cited in W54 (arXiv:1006.1225, arXiv:1212.5028), ordinary integration by parts, symmetric elliptic form and Lax–Milgram. No new general GR/Vlasov originality claim.

## 1. Recover the exact symmetric stationary block
At fixed Ecut and C, f=C(Ecut-Ne)_+, isotropic p and e=sqrt(m_KK²+|p|²). Use p for pressure below and e_q=m_KK m_KK'/e. Integration by parts on occupied momentum, with f=0 at cutoff, gives p_nu=-(rho+p) and p_q=-S: div_p(p_vec e)=3e+|p_vec|²/e and div_p(p_vec e_q)=3e_q-|p_vec|²e_q/e². Also rho_q=S+S_nu, S_nu=-C N m_KK m_KK' vol, rho_nu=-C N int e² dp. W66 particle mass curvature implies e_qq>=0; S_q>=-C N int e_q² dp >=-C N (m_KK')² vol. These are derivatives of the stationary relaxed distribution, NOT the accessible orbit-projected derivative.

In W54 homogeneous equations H=-2u, K'=-2u'-4u nu'-2q'Q and Cg=u'+4u nu'+2q'Q. Substitution cancels mixed first-derivative terms and leaves same radial principal operator (r² A y')'/(r² W) with A=N sqrt(F), W=N/sqrt(F). In z=(sqrt(2)u,Q) the homogeneous system is Lz=0 with
    Lz=-(r² A z')'+W(6 I+r² M)z,
    M=[[a,c/sqrt(2)],[c/sqrt(2),d]],
    a=(rho_nu+3p_nu)/2-(rho+3p-2V)+4F nu'^2,
    c=S_nu-2S-2V'+4F nu'q',
    d=V''+S_q+2F q'^2.
In particular 2 times the u-equation's cross coefficient equals the Q-equation's cross coefficient. Algebraic controls compare both equations to W54. No dropping the nonzero source terms.

## 2. Actual interior interval checks
Use W69 local retained tube artifacts SHA256 7d7133addd9d98a199172db81d60486cb2abbc266f1bf50e51bdef50707c9dc5 (3) and e84bf6a7fe5231e9dda33863eb8696e53e7142420e20e59963395c2eefd0cb44 (4), as recorded in W69 proof. Reconstructed W63/W65 donors exact Git blobs 08b233a5321ce2832710059a7a927ade21081a14 and 4aab6207754c760ae8b36055698c459544adb47e matched locally. No fresh trajectory solve; tube validity inherited, hashes identify content not independent provenance. Evaluate entire cell with original outward integer intervals and positive mass curvature/positive V from W66. For P=pmax, vol=4pi P³/3,
    -r²a <= r²[C N 4pi(m_KK² P³/3+2P⁵/5)/2+rho+3p],
    -r²d <= r² C N (m_KK')² vol,
    r²c=r²[-C N m_KK m_KK' vol-2S-2V'+4F nu'q'].
Both 2400-cell replays pass common exact rational upper bounds .034,4.501,.543 for these two adverse diagonals and absolute cross. Printed maxima (not outward rounded): .033284692990541,4.499953436773201,.5423188553971762 (mode3); .033060358679775664,4.500306641741849,.5404929158760968 (mode4). Strict positivity of (4.54-.034)(4.54-4.501)-.543²/2 gives r²M>=-4.54 I. All 4800 cells evaluated, no sampled eigenvalue.

## 3. Whole-half-line reduced operator
Outside matter a=2V+4F nu'^2>=0, d>=.0357, c=-2V'+4F nu'q'. W62 |rq|<=.0014 exp(-.1(r-1)), r exp(-.1(r-1))<=10, |q'|<=.0013/r² (W72), F>=.9998 and m<=.0001 give 0<nu'<=.000102/r² and |r²c|<.002. Thus retain exterior scalar mass .0357 and bound off-diagonal loss by .002 I. Define norm
    ||z||_E²=int_0^infty [r² A |z'|²+6W|z|²] dr + .0357 int_1^infty W r² |Q|² dr.
Complete smooth compactly supported regular l=2 functions in this norm. Interior form B(z,z)>= (1-4.54/6) times interior norm², exterior >=(1-.002/6) exterior norm². So global floor 73/300=.243333... in precisely this norm. B is continuous: interior r²M bounded by compact interval coefficients and finite cutoff; exterior r²a and r²c bounded, scalar d uniformly bounded and exterior mass included. Lax–Milgram gives unique reduced weak stationary solution for every E* source and ||z||_E<=300/73 ||f||_E*. No finite outer Robin approximation or sampled Dirichlet-to-Neumann inverse required. For regular smooth compatible source standard interior ODE regularity applies away from endpoints; full metric reconstruction/rr and junction identities for actual forced source, gauge and axisymmetric nonlinear inverse remain separate. This is not a positive Hamiltonian energy theorem.

## 4. Actuator and actual W72 receiver interface
For W54 prepared magnetic source denote D=J'/2-J(nu'+1/r)-Bcross (Bcross is W54 radial-angular magnetic term, not form B). Cg=up+4u nu'+2q'Q+D. With H=-2u+J and Hsrc as in W54, the original right-hand forcing in lapse and scalar equations respectively is
    s_u=-(rho+3p)Hsrc/2+UB2+J(rho+3p-2V)/2+F D nu',
    s_Q=-S Hsrc+(log Z)' UB2+J(V'+S)+F D q'.
So weak source f=-r²W(sqrt(2)s_u,s_Q), sign retained. This is the W54 source operator algebra, not yet interval evaluation of actual magnetic profile; W52 magnetic and W54 forced BVP on W69 enclosures still needed. Do not replace source by arbitrary unit forcing.

For any finite-energy response, harmonic radial trace inequality int(r²|v'|²+6|v|²)dr>=5 |v(1)|² follows by minimum regular r² and decaying r^-3 extensions (or completing squares separately). W70 A,W>=.999 implies 2|u(1)|²+|Q(1)|²<=||z||_E²/(5*.999). In W72 pullback U_s=(beta+gamma)(u q'-nu' Q)/(nu'+beta q'), beta=dlog m_KK/dq<-gamma=-1/sqrt(6) from W63 mass law for n>0, q'<0 and nu'>0. Coefficients bounded by 1 and nu'/|q'|<.065 using W72/W64. Hence |U_s|<=|u|+.065|Q|<=.32||z||_E <=1.32||f||_E*. Necessary leading-order source strength for max tangential acceleration g is tau²||f||_E* >=2g R_J/(3*1.32*c_light²). This is a one-sided upper bound on transfer, not a sufficient forcing nor an energy/power bound in joules. Actual forcing and signed transfer may cancel much more. Need physical source normalization, full metric reconstruction and independent neutral receiver. W54 accessibility obstruction remains; W52 is prepared ensemble and W53 count matching changes Casimir.

## 5. Executed acceptance and next P0
Local timeout 90 python check_engineered_gravity_w73_stationary_angular.py . exited 0. Local and independently fetched committed checker Git blob 9ca84a1b9ed375c120d170188cbd39f99b58765a match exactly (commit 342b39f38d34f8d270b81db0add6837236126310). Output SHA256 0519c0fd1c763b023a362a067a781531b1fd4d7d7719c12e87615ae39436addd. Exact SymPy identities, 4800 actual retained-cell bounds, rational exterior/trace and determinant comparisons passed. No new W69 trajectory, no W54 forced interval solve, no CI or formal kernel. Next recover W52 actual magnetic profile with regular center/infinite exterior and certify forced W54 response plus reconstructed rr/junction on W69; separately derive the orbit-projected free polar dynamical Hessian with W70/W72 constraints. Physical actuation, KK spectrum and scale, Casimir preparation, shielding/receiver energy and all twelve programmes/36 obligations retained. No physical promotion.
