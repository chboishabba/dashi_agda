# EP sharp finite spectral and contour mass weld

Johl Brown / DASHI. Original Ernvall-Hytönen–Palojärvi,
arXiv:2003.01925v4, Lemmas 22–25, Theorem 29, Lemma 30,
printed pp21–25,31–35. BMOR arXiv:2005.02989v1 Theorem 1.1
and Corollary 1.2, Mathlib, PNT+ and zeta23 attribution retained.
Ordinary conditional proof and locally executed scalar receipts.

## 1. Actual unshifted BMOR dual count, original Lemma 30

Let a=5/7, L=log x, Q=log q, U=exp(.577 L)+9.509,
K=Q-log(2pi). The existing closed-height carrier and
central_outer_identity give, under GRH, the norm of the actual
finite zero sum divided by sqrt(x) at most
  .6 N(a)+N(U)/U+int_a^U N(t)/t^2 dt.
Both published BMOR Corollary 1.2 envelopes are available:
  A_b,k(t)=t/pi*(log t+K-1)+b*(Q+log t)+k,
(b,k)=(.247,6.894) or (.298,4.358).
Use the actual unshifted logarithm in both. With
  P_b,k(t)=[(log t)^2/2+(K-1)log t]/pi
             -[b*(Q+log t+1)+k]/t,
P'=A/t^2, endpoint cancellation leaves
  H_b,k=.6 A(a)-P(a)+[(log U)^2/2+K log U+K-1]/pi-b/U.
This is the existing finite Abel construction, generalized to
the second envelope, not an alternate zero carrier.
The exact target normalized by sqrt(x) is
  J=L^2/(6pi)+(.184 Q-.337)L+1.693 Q+11.946.

Both J-H are affine in Q. On 0<=Q<=49 use b=.298, test Q=0,49.
For Q>=49 use b=.247, test Q=49 plus nonnegative slope:
  slope=.184 L+1.693-[(.6 a-log a+log U+1)/pi+2b].
Its derivative in L is at least .184-.577/pi>0 because
(log U)'<=.577. Slope at L=log2 is strictly positive for b=.247.
Use interval cells over [0.6931471805599453,32] (lower rational
endpoint is strictly below log2). For L>=32 write
log U=.577 L+delta, 0<=delta<=9.509 exp(-.577 L).
Drop +b/U in the margin. At each fixed Q endpoint, the remaining
margin is a quadratic in L minus an error at most
  9.509 exp(-.577 L)*(.577 L+|K|+9.509 exp(-.577 L)/2)/pi.
The quadratic has positive leading coefficient and positive
derivative at L=32; the error upper bound decreases thereon.
Thus the tail is certified at the one boundary. All three
compact and infinite-ray comparisons pass strictly. No reliance
on EP's shifted count envelope. This retains original Lemma 30
coefficients conditional on actual BMOR count and GRH.

## 2. Selected-height mass, no shifted-neighborhood mismatch

Let T>=10, q>=3, L=log(q(T+1)). Use the actual reflected mass
M(h)=sum_r m(r)*3/(9/4+(gamma-h)^2)=2 Re D(2+ih).
For |h| in [T-1,T+1], the prior right-line bound |F(2+ih)|<=1
and the following real digamma estimate suffice:
  Re psi(z)<=log|z|+1/(2|Im z|), Re z>0, Im z!=0.
Indeed the actual digamma series implies
Re psi(x+iy)=lim_N(log N-sum_{n=0}^{N-1} f(n)),
f(u)=(u+x)/((u+x)^2+y^2).
Its integral on [0,N] is
  .5 log(((N+x)^2+y^2)/(x^2+y^2)).
On each unit interval, int f - f(n) <= integral of positive
part of f' on that interval. Sum over all intervals: total
positive variation <= max f <=1/(2|y|), since f is unimodal
on u>=0. Take the limit to obtain the claimed upper bound.
This uses the existing all-nonpole digamma series and elementary
integration, no new special-function growth assumption.
Then with z=1+a_parity/2+ih/2,
  M(h)<=L+2-log(2pi)+9/(2*121)+1/9 < L+1/2.
For the selection band centered at +T or -T, actual distinct
interior ordinates <= their multiplicity count <= J0=(13/12)(L+.5).
Largest-gap midpoint in each signed band gives clearance
>=1/(J0+1) even from zeros outside the band. Apply the same mass
bound at the selected h, not the old selection-band count:
the near multiplicity count is <= J0. On -1<=sigma<=c<3,
|s-w|<=3, |w-rho|>=3/2, so near contribution <=2 J0(J0+1).
Put A=1.092 L+4 log L-1.250. Since log L>1, A>J0.
Original EP Lemma 23 near polynomial equals
2 A(A+1)+.000072 L^2. Therefore the original near budget holds.
The original Lemma 22 clearance also follows since
log(q(T+1))<=log(qT)+.1 and log log(qT)>1.
This avoids the unshifted versus selected-neighborhood issue.

Outer contribution <=(13/4) M(h) <= (13/4)(L+.5).
Gamma difference from the actual digamma series, as in EP (24):
the n=0 term bounded by 3/(T-1)^2 and n>=1 by
3 sum_{n>=1} 1/[(T-1)^2+(2n-1)^2].
First term plus monotone integral bounds the latter sum by
1/(T-1)^2+pi/(4(T-1)). Thus Gamma difference <=
6/(T-1)^2+3pi/(4(T-1)).
The additional 3/(T-1)^2 over EP's sharper tanh identity,
and the right-line cap 1, are both absorbed by outer slack:
original Lemma 24 outer bound is at least
  3.25 log(T+1)-(13/8)log4+10.868 log q+78.232.
It dominates (13/4)(L+.5)+1+3/(T-1)^2.
Therefore original Lemma 25 horizontal budget holds, without
the sharp .570 input or the original near shifted-count argument.
This is an ordinary conditional proof using the actual completed
log derivative identity, not an admitted Lean contour theorem.

## 3. Symmetric cutoff band still uses BMOR Theorem 1.1

Both T-1 and T+1 are on the nonzero-ell branch:
q(T+1)>=33, log(33/(2pi))>1.567.
Subtract the two full BMOR count envelopes. Parity cancels.
T log((T+1)/(T-1)) decreases for T>1, by derivative or
atanh series; <=10 log(11/9).
(T+3)(T+1)<=1.43 T^2 (even the actual product (T+3)(T+1)
is bounded by this). 1+ell_+<=log(qT) since 1.3e<2pi.
Bound the main logarithm log(q^2(T^2-1))<=2 log(qT).
The constant in the resulting upper bound is
  10/pi log(11/9)+.22737 log(1.43)
   -(2/pi+.45474) log(2pi)-2/pi-1
< -2.9223 < -1.250.
Slope 2(1/pi+.22737)<1.092.
Thus N(T+1)-N(T-1)<1.092 log(qT)+4 log log(qT)-1.250.
Only this band count (not selection or near-neighborhood count)
is needed for original Eq(36), since omitted zeros satisfy
T-1<|gamma|<=T+1. Full BMOR authority remains an explicit
premise, including low-conductor census where needed.

## 4. Receipts, source and next cut

Latest PR #1551 at 7eb47f28 changed-path audit includes original
RH annulus and Mellin owners; no direct EP coefficient donor
identified there. Other newest PR titles checked, prior Fourier
and Paper9 donor selections retained. Actual #1559 parent
8d7ec95f concurrent advance preserved.
Local timeout90 runs:
scripts/check_grh_ep_lemma30_dual.py f591b8c6 PASS 20+22+25=67
compact cells and three analytic tails; minimum compact lower
margins .045603916, .011458580, .003266278; tail lower margins
4.75526599,31.50413993,31.46721976. Local and fetched Git blob
4b2156beee34362acbbf1949765bf3b7a88f1410.
scripts/check_grh_ep_contour_mass.py 66689f8c PASS mass cap,
band count constants, near polynomial and outer+Gamma budget.
Local and fetched blob b2d6813cd72fb2ec1ebd54f181a480289afe230d.
mpmath.iv directed interval backend trusted; SymPy exact
polynomial equality; not kernel verified transcendental enclosures.
GRHEPSharpContourMassExact.lean 895fba57 writes dual evaluated
height receiver and scalar near comparison. Unelaborated.
Remaining: actual formal integration of mass/Abel/digamma/count,
far-left Lemma26 and sharp final Theorem29 rounding, actual
finite census, compatible package and kernel acceptance, original
Theorem3/1 transport. No CI, merge or unconditional GRH claim.
