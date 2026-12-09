# EP Lemma 30 without BMOR: narrow-width and shifted-height positive mass

Johl Brown / DASHI. Parent c17d9741. Original theorem target:
Anne-Maria Ernvall-Hytönen and Neea Palojärvi, *Explicit bound for
the number of primes in arithmetic progressions assuming the generalized
Riemann hypothesis*, Math. Comp. 91 (2022), DOI 10.1090/MCOM/3691,
arXiv:2003.01925v4, Lemma 30. The original proof uses BMOR
(Bennett–Martin–O'Bryant–Rechnitzer, Math. Comp. 90 (2021),
DOI 10.1090/mcom/3599). This new conditional derivation uses neither
BMOR region. Classical Hadamard canonical product, functional equation,
positive Cauchy/Poisson resolvent, elementary arctangent and finite
Abel layer cake. PNT+, zeta23 (Alpöge–Furman/Anthropic), Mathlib and
existing DASHI owners retained. No claim of a proof of GRH or of the
full BMOR theorem; source-written ordinary proof and scalar replay,
not Lean acceptance.

## 1. Actual two-dimensional observation

Fix primitive nonprincipal chi of conductor q>=3; assume GRH on the
actual original completed-function zero divisor. Let Q=log q,
D=log(2pi), K=Q-D, and rho=1/2+i gamma with multiplicity m(rho).
For w>1/2 and real t set

  M(w,t)=sum_rho m(rho)*2w/(w²+(gamma-t)²).

Use actual canonical paired derivative at 1/2+w+it and
1/2-w+it. Both endpoints lie outside the critical strip and are
regular. The affine Hadamard constant cancels. By literal pointwise
subtraction and the differentiated original functional equation,

  M(w,t)=Re D_chi(1/2+w+it)+Re D_(chi^-1)(1/2+w-it).

No pairing of distinct zeros or symmetry of ordinates within a
character is assumed. Each finite subset mass is at most this
positive summable mass. The old widthMass is t=0. Its earlier
restriction w>=1 was only convenient, not necessary.

Source GRHEPShiftedWidthMassExact.lean 970a9ee7 uses actual
GRHEPActualReflectionExact, GRHEPDivisorFiberExact,
GRHEPCanonicalKernelExact, completed_order_actual, and old
width_kernel_eq via translation r->r-it. Also recovers the explicit
Mangoldt series majorant from original zeta23 FullLineChiProof
(Lean PR #121 at 8d026b2e, blob 9416a673), rather than its
existential constant. Actual GammaSideChi blob 07b64e0a and
VerticalLineChi blob 59b02623 inspected. PNT+ DigammaSeries
at 471f10c8 blob 81685e8d actual series recovered; the source
gives general growth, not the sharp inequalities below.

## 2. Common right-line caps (ordinary proof already recovered)

The original Dirichlet series gives |L'/L(s,chi)|<=
sum Lambda(n)n^(-sigma)=-zeta'(sigma)/zeta(sigma), sigma>1.
Under probability n^(-sigma)/zeta(sigma), block the integers
n>=k into j*k+r, j>=1,0<=r<k. Since (jk+r)^(-sigma)
<=(jk)^(-sigma), P(n>=k)<=k^(1-sigma).
For real v>=1 use ceil(v) to get P(n>v)<=v^(1-sigma);
the nonnegative layer cake gives E log n<=int_1^infty v^(-sigma)dv
=1/(sigma-1). This is the earlier ordinary right-line cap.
No RH is used here. Formal block-prefix to tail/expectation
and actual Euler series derivative transport remain to be
elaborated.

For Re z>0 the actual digamma series and harmonic limit give
psi(z)=lim_N [log N-sum_{j=0}^{N-1}1/(j+z)].
For positive real z the left Riemann sum is at least
int_0^N dt/(t+z), so psi(z)<=log z.
For complex z, on each unit cell the norm of the discrepancy
between the left endpoint and the integral is at most
int_cell |1/(t+z)^2|dt, by the fundamental theorem of calculus
and the triangle inequality; sum these bounds. Hence
|psi(z)-Log z|<=int_0^infty |t+z|^-2 dt<=1/Re z.
At positive real z the sharper one-sided bound above applies.

Write a in {0,1} for parity. The actual arch derivative is
(log(q/pi)+psi((s+a)/2))/2. Each inverse character has the same
parity (or just a<=1 suffices). Thus for w>1/2,

  M(w,0) <= B(Q,w)=K+log(w+1.5)+2/(w-.5),
  M(w,t) <= K+.5 log((w+1.5)^2+t²)+eps(w),
  eps(w)=2/(w-.5)+2/(w+.5).

The real-width bound needs no additional digamma error. The
complex width bound uses Re z >=(w+.5)/2. These are the SAME
actual right-line and digamma producer obligations as prior
Theorem29, not a new zero-count premise.

## 3. Narrow finite spectral kernel (all ordinates)

Set b=13/20, c=.402, f(y)=1/sqrt(1/4+y²), y>=0,
K_w(y)=2w/(w²+y²), I_B(y)=int_b^B dw/(w²+y²), B>=b.

The Stieltjes comparison gives c > [2b*acos(.5/b)+
1-sqrt(b²-.25)/b]/pi (the directed script checks this). But a
shorter **finite** proof avoids that improper substitution:
for y>0 put t=y/b, r=10/13. It suffices to prove

  1/sqrt(r²+t²) <= .804/(1+t²)+(2/pi)*atan(t)/t.     (1)

Indeed division by b gives f(y)<=c K_b(y)+(2/pi)*atan(y/b)/y.
Finite integration of 1-v² <= 1/(1+v²) <= 1-v²+v⁴ gives
t-t³/3 <= atan(t) <= t-t³/3+t⁵/5 for t>=0.
Also 7/11<2/pi<.637.

If 0<t<=1, write u=t². The sufficient squared comparison is

  (r²+u)[.804+(7/11)(1-u/3)(1+u)]²-(1+u)² >=0.

Both quantities compared before squaring are nonnegative.
The power-product coefficients (basis u^j(1-u)^(5-j)) are
2908896/12780625, 7422256147/3834187500,
15626996566/2875640625, 12319977941/1917093750,
2877401522/958546875, 3985737341/11502562500.
All are positive. This proves (1) on this half.

If t>=1, write v=1/t in (0,1], use atan(t)=pi/2-atan(v).
The left of (1) is v/sqrt(1+r²v²)<=v(1-v²/5). The latter
follows by positive squaring and
  (1+r²u)(1-u/5)²-1 >=0, u=v²,
whose power-product coefficients degree3 are
0,162/845,789/4225,79/4225.
The right of (1) is
  v+.804 v²/(1+v²)-(2/pi)v atan(v)
  >=v+v²[.804/(1+v²)-.637(1-v²/3+v⁴/5)]
  >=v(1-v²/5).
For the final comparison the polynomial
 .804-.637(1+v²)(1-v²/3+v⁴/5)+v(1+v²)/5
has power-product coefficients degree6
167/1000,601/500,9241/3000,2881/750,39629/15000,
2683/2500,749/7500, all positive. This proves (1) globally.

The finite arctangent integral is exact:
  I_B(y)=[atan(y/b)-atan(y/B)]/y for y>0,
  I_B(0)=1/b-1/B.
For 0<t<=1,
  (1+t²)*atan(t)/t = int_0^1 (1+t²)/(1+t² v²) dv
                  <= int_0^1 2/(1+v²) dv=pi/2,
since (1-t²)(1-v²)>=0. Consequently for y<=B, y>0,
(2/pi)*atan(y/B)/y <= (1/2) K_B(y).
For y=0 check directly using (.804+2/pi)/b>2 and
(1-2/pi)/B>=0. We obtain

  f(y)<=c K_b(y)+(2/pi)I_B(y)+.5 K_B(y)    (y<=B).   (LOW)

For y<=B, .5 K_B(y)<=1/B. For y>B, f(y)<=1/y and
all other terms are nonnegative. Thus

  f(y)<=c K_b(y)+(2/pi)I_B(y)+1/max(B,y).             (CLIP)

The sharp .5 endpoint (previously 2/3) and b=.65 (previously
1) are essential to covering unbounded conductor at low x.
The exact polynomial route avoids reintroducing the improper
integral eliminated in the previous turn.

GRHEPNarrowKernelExact.lean fef7a986 and GRHEPNarrowCutoffExact.lean
97c90e56 write the finite polynomial, arctan and cutoff bodies.
They are unelaborated. Exact rational certificate script
scripts/check_grh_ep_bmor_free_kernel.py c117a3e0, blob
b2d61e6255d0b8e76701d417cdbcbd737495c0c0:
local PASS 3 polynomials, 17 nonnegative coefficients,
3 exact count constants. All identities and positivity
are symbolic rational, not sampling.

## 4. Shifted height count instead of high-region BMOR

Let N(T) be the original closed multiplicity count |gamma|<=T.
For any w>1/2,d>0,H=T+d, every such zero contributes at least

  int_(-H)^H K_w(gamma-t) dt
   =2[atan((H+gamma)/w)+atan((H-gamma)/w)]
   >=4 atan(d/w).

Only integrate this FINITE subset; its mass is pointwise <=M(w,t).
Therefore
  4 atan(d/w) N(T) <= int_(-H)^H F(t) dt,
where F(t)=K+.5 log((w+1.5)^2+t²)+eps(w) is the explicit
pointwise upper majorant of M(w,t).
No need to assert integrability of the infinite sum itself.

Use the complex cap from Section2. Set C=w+1.5. For C<=H,
the exact antiderivative gives
 int_0^H .5 log(t²+C²) dt
   = H log H-H+(H/2)log(1+(C/H)²)+C atan(H/C)
   <= H log H-H+pi C/2.
Indeed r=C/H<=1, .5 log(1+r²)<=r²/2<=r atan(r),
using atan(r)>=r/(1+r²)>=r/2. The reciprocal arctangent
identity finishes. Thus
  N(T) <= [H*(K+log H-1+eps(w))+pi C/2]/[2 atan(d/w)].

For T>=A=100000 choose x=T^(-1/3)<=e=.022,
w=T^(1/3)=1/x, d=T^(2/3)=T*x, H=T(1+x).
C<=H, eps(w)<=5x, log(1+x)<=x,
2 atan(d/w)=pi-2 atan(x)>=pi-2x>0.
Set R(T)=K+log T-1>0. Then

  N(T)/T <= [(1+x)(R(T)+6x)+(pi/2)(x²+1.5x³)]/(pi-2x)
           <= R(T)/pi+x*(.54 R(T)+2.1).              (COUNT)

For the last inequality subtract R/pi and factor x.
The coefficient of R is (pi+2)/(pi*(pi-2x))<=.54.
The remaining coefficient is
[6(1+x)+(pi/2)x(1+1.5x)]/(pi-2x)<=2.1.
The exact rational controls use 3.14<pi<22/7, x<=.022.
The normalized error E(T)=T^(-1/3)(.54 R(T)+2.1) decays.
This bound is coarser than BMOR as a general zero-count theorem,
but exactly sufficient for the EP spectral consumer. It is
derived under GRH, not an unconditional BMOR replacement.

GRHEPShiftedCountExact.lean a9a47027 writes exact closed carrier
reindex, arctan kernel integral, finite subset counting bound
and rational normalized loss. No new zero enumeration.
Mathlib integral_inv_sq_add_sq and intervalIntegral
integral_comp_sub_left actual API inspected. Source unelaborated;
actual cap, log antiderivative, T^(1/3) transport and
full analytic count composition still need kernel work.

## 5. Exact original Lemma30 constants, all q and x

For real x>=2 set L=log x and U=exp(.577 L)+9.509.
Let
 P(Q,w)=[K log w+(log w)²/2-1.5/w+4 log(2-1/w)]/pi.
For w>=b>.5, log(w+1.5)<=log w+1.5/w, so
(1/pi)int_b^B M(w,0)/w dw<=P(Q,B)-P(Q,b).
This is an actual finite sum upper comparison, not an
infinite integral interchange.

If U<=A, sum LOW with actual multiplicity and finite positive
mass to get
 Hlow=c B(Q,b)+P(Q,U)-P(Q,b)+.5 B(Q,U).

If U>=A, sum CLIP with B=A, then existing clipped inverse
identity on the actual closed set at U:
 sum m/max(A,|gamma|)=N(U)/U+int_A^U N(t)/t² dt.
Use COUNT only at t>=A. Its normalized main primitive and
the decaying error give, with a=log A, u=log U,

 Hhigh=c B(Q,b)+P(Q,A)-P(Q,b)
       +[u²/2+K u+K-1-(a²/2+(K-1)a)]/pi
       +3e*(.54*(K+a+2)+2.1).

Indeed E(U)+int_A^U E(t)/t dt =
3 E(A)+9*.54*A^(-1/3)-2 E(U)-9*.54*U^(-1/3)
<=3e*(.54*(R(A)+3)+2.1).
In particular the high tail adds only a bounded correction
in L, not the previous O(log U) surplus.

Target J=L²/(6pi)+(.184 Q-.337)L+1.693 Q+11.946.
Both H budgets are affine in Q. The slope of J-Hlow is
.184L+1.693-c-log(U/b)/pi-.5; the high slope is
.184L+1.693-c-(log(U/b)+1)/pi-3e*.54.
Both derivatives in L >=.184-.577/pi>0. Check low slope at
L0=.6931471805599453<log 2 and high slope at L=19 (U>=A
implies L>19). Both strictly positive. Thus Q=1 suffices
for every actual Q>=log 3>1.
U<=A implies L<20. Compare low on [L0,20], high on [19,32]
using full directed interval cells. For L>=32,
log U<=.577L+.001, K+log U>0; insert upper log at Q=1
and shift L=32+v. All three resulting target-minus-upper
polynomial coefficients positive.

Therefore for all primitive nonprincipal q>=3 and real x>=2,

 sum_(|gamma|<=U) m(rho)/|rho| < J.

Under GRH multiply by sqrt(x) using the original
critical_line_power_norm and triangle inequality to get
the literal original EP Lemma30 estimate on its actual
complex truncated zero sum. **No BMOR premise at any height.**

Executed scripts/check_grh_ep_bmor_free_height.py 81cdf7b7,
blob f4849f0ed724396e19441f4b1e28f130f755603c:
mpmath.iv 40 dps, timeout90 python, PASS low22 cells depth7
minimum .0310408025, high25 cells depth5 minimum .0238202344.
Conductor slopes at lower endpoints .0181213194991,
.8062439165710. Tail constant >2.26970276235, linear
>.00482336816, quadratic >.00006435164865. Hash matched.
The directed backend is not a formal kernel certificate.
Both executed scripts match committed blobs.

## 6. Reconciled actual proof cut and limitations

Prior Theorem29 signed contour and reflected Laurent routes
already removed BMOR from the other nonprincipal steps.
Together this removes *all BMOR count authority* from the
reconstructed nonprincipal EP3 route, including high-ell
Backlund/Jensen, Rademacher, shifted Stirling and finite census.
Retain those independent proofs but no longer block this route
on their admission. No claim of a new unconditional BMOR theorem.

Remaining common nonprincipal source: actual completed order,
divisor and reflection elaboration; right-line infinite block/
log layer-cake cap; actual digamma series, finite discrepancy
and reflection; generalized finite mass/closed spectral sum
and analytic log antiderivative composition; directed scalar
kernel certificates; original sharp finite Perron, contour
residue and limit identity; original EP3 character assembly.
Principal Schoenfeld analytic theorem remains separately
required; the old finite principal patch is already executed.
Full EP1 Abel/li remains independent.

The five new Lean modules and modified original width-integral owner are source-written and unelaborated.
No Lean/Lake/Agda tools available. The narrow finite mass sum and closed-carrier cumulative identity
are now source-attached in GRHEPNarrowSpectralExact.lean 7022703d,
refined 2b745a65 (blob cbd913068584f972151f7a921ce61ba1ce1e02ed).
The original finite_width_integral_le_from generalized owner is
0b4d61ea; the old width-one theorem remains a specialization.
The final actual complex norm/height scalar and analytic cap
composition still need source attachment and elaboration, not
a new receiver axiom.
No new full native wide/V3 build this tranche. Previous local
fixed-width tree remains hash verified; direct GitHub DNS
unavailable. Native wide EP3 handoff and latest joint V3
acceptance remain distinct. No CI/merge, GPU or security claim.
DASHI arithmetic only.
