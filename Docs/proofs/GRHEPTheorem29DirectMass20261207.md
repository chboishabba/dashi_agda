# Direct EP Theorem 29 contour closure by reflected mass

Johl Brown / DASHI. Ernvall-Hytönen and Palojärvi,
arXiv:2003.01925v4 printed pp.26–27,31–35, original Lemmas
26–28 and Theorem 29. Classical Gamma reflection, digamma
series, Hadamard and residue theorem; PNT+, zeta23, Mathlib
attribution retained. Ordinary conditional mathematical proof
and executed scalar certificate, not a kernel receipt.

## 1. Source reconciliation and actual far-left bound

Parent f951bfba, concurrent advancement retained. Latest PRs
#1551 5d9e7192 (RH/Mellin changed-path inventory), #1560
c5d1912b (finite/repeating certificate changed paths), #1582
4bb3209d (actual LoewnerPleccativeResidualExact.agda: admitted
chart and ordered phase transport; no replacement of continuous
analytic producer by finite residual chart). Existing reflected
mass and literal zero carrier retained; Fourier and Paper9
donor audit from previous tranche remains relevant.
PNT+ pin 471f10c8 has actual all-nonpole digamma series.
Use the existing completed reflection derivative owner and the
right-line cap, not a new functional equation.

For Re z>0, from the digamma series and Euler constant definition,
psi(z)=lim_N[log N-sum_{n=0}^{N-1} 1/(n+z)].
For f(t)=1/(t+z), the sum-integral discrepancy on a unit interval
is bounded in norm by int_n^{n+1}|f'(t)|dt (integrate
f(n)-f(u) along the segment). Since int_0^N f(t)dt =
Log(N+z)-Log z, with the principal branch on the right half-plane,
and Log(N+z)-log N tends to zero, obtain
  |psi(z)-Log z|<=int_0^infty dt/|t+z|^2
                  <=pi/(2|Im z|) if Im z!=0.
For positive real part the alternative <=1/Re z holds even
at Im z=0. No asymptotic remainder or pole crossing needed.

Let F=L'/L and s=sigma+ih, sigma<-1, |h|>2, a=0 or 1.
Put z=(1-s+a)/2, w=(s+a)/2. Re z and Re(1-w) positive,
|z|,|w|>1. Gamma reflection gives psi(w)=psi(1-w)-pi cot(pi w).
From exponential form |cot(pi w)|<=coth(pi |h|/2)
<=1+2/(pi |h|), using exp(u)-1>=u.
Also log|1-w|<=log|w|+log(1+1/|w|)<=log|w|+2/|h|.
Apply the preceding bound to z and 1-w, noting
|arg|<=pi/2. Thus the sum of half norms of psi(z),psi(w)
is at most
  .5(log|z|+log|w|)+pi+(pi+2)/|h|.
The functional-equation derivative and |F(1-s,chi inverse)|<=1
from Re(1-s)>2 yield
  |F(s)|<=|log(q/pi)|+.5(log|z|+log|w|)+1+pi+(pi+2)/|h|.
This is strictly less than original Lemma26 RHS:
  |log(q/pi)|+1.5(log|z|+log|w|)+3.570+gamma+8/|h|.
Both log terms positive; gamma>=H_1000-log(1001) and
3.570+that lower bound>1+pi, pi+2<8 (executed interval
certificate). Thus original far-left bound follows using
right-line 1 rather than .570, independently of GRH in this step.
The analytic integral comparison and actual reflection transport
are ordinary proofs, not elaborated Lean theorems.

For the left edge choose U=n+1/2 (n integer), so w=(-U+a+it)/2
has real part a quarter-integer modulo 1, |cot(pi w)|=1
for all real t (cos 2pi Re w=0). The two reflected Gamma arguments
have positive real parts growing with U. The alternative error
bound 1/Re z and the functional equation give O(log(qU))
uniformly on the fixed bounded height segment. No indentation
or unbounded cotangent at a trivial zero. Hence the left edge
vanishes as U tends to infinity through these values.

## 2. Direct signed-band bound; no BMOR count in Theorem 29

Keep the actual positive reflected mass M(h) and earlier ordinary
bound M(h)<=m=log(q(T+1))+.5 on T-1<=|h|<=T+1, T>=10.
This uses both right-line completed derivatives, no conjugation
premise or BMOR count. The signed largest-gap argument uses
J=13m/12 at +T and -T separately, clearance >=1/(J+1).
At each selected line, the shifted near contribution is <=2J(J+1);
far paired contribution <=13m/4. With right-line F(2) cap 1
and the previous Gamma-series comparison, the horizontal bound is
  R=(169/72)m^2+(65/12)m+1+6/(T-1)^2+3pi/[4(T-1)].
This is the sharper direct budget, not the rounded Lemma25
polynomial with log log terms.
For omitted zeros when returning to the symmetric closed
height T+1 cutoff, their ordinates satisfy T-1<=|gamma|<=T+1.
Partition the finite actual multiplicity family by sign; the positive
part is charged to M(T), negative part to M(-T), each by the
existing near_multiplicity_le. Total omitted multiplicity <=2J.
Under GRH the norm of this omitted sum <=sqrt(x)*(2J)/(T-1).
No symmetry of the ordinates, distinct-count confusion or assumed
global count. This bypasses the prior BMOR band bound for Theorem29.
BMOR remains needed for the original sharp Lemma30 spectral estimate.
New GRHEPContourBandMassExact.lean writes the actual signed-band
receiver on the existing Carrier and scalar quadratic ray proof.

## 3. Original Theorem29 direct final comparison

Let L=log x, Q=log q, p=exp(.577 L), T=p+8.509,
H=T+1=p+9.509, h=T-1=p+7.509, f=p/H, g=p/h,
E=exp(-L/2), m=Q+log H+.5. q>=3, x>=2 implies
Q>1, T>10 (the latter verified at x=2).
Use original Lemma28 error budget as previously derived;
the scalar Perron kernel and actual absolute Dirichlet series
are its retained analytic dependencies. Right line tails
<=2 e x L/(pi h) from D(c)<=L, not the original larger cap.
Near horizontals <=e x R/(pi h L).
Far horizontals: Lemma26 and |1-s+a|<=|s|+2, |s+a|<=|s|+2.
log((r+2)/2)/r decreases for r>0 by log(1+u)>=u/(1+u).
Thus with |s|>=h, integrate x^sigma on sigma<=-1, and
use |log(q/pi)|<=Q+log pi, gamma<=1. The contribution is <=
  [3log(H/2)+Q+log pi+4.570+8/h]/(pi h x L).
Left edge vanishes as above. Actual residue signs, origin Laurent,
trivial series and finite nontrivial family are as in preceding
GRHEPPerronContour20261207.md.

Cancel common 2.074 sqrt(x) L and divide all remaining terms by
x^.423/L>0. The resulting normalized upper budget is
  f*(1.363 L^3+12.294 L^2+7.032 L+5.823+
       12.624 E L^2+.893 E L+E^2 L(L+1))
  +2e/pi*g*L^2+e/pi*g*R+g*E*L*(13/6)*m
  +g exp(-2L)/pi*(3log(H/2)+Q+log pi+4.570+8/h).
The normalized original Theorem29 target is
  1.363 L^3+14.712 L^2+18.610 L V
  +(2.382 Q+8.018)L+127.562 V^2+(32.449 Q-1.720)V
  +2.064 Q^2+6.570 Q+79.146
  +E L*(13.962 L+8.4 V+1.255 Q+8.510),
where V=log(Q+L). Since Q>=1 and V>=w=log(1+L)>0,
all combined V-dependent terms increase with V; lower bound
the target by replacing V by w. The target minus upper budget
is now quadratic in Q. Write Q=1+u, u>=0, and verify the three
shifted coefficients by directed intervals for L in
[0.6931471805599453,32]. Lower endpoint is below log2.
No sampled-conductor or sampled-height claim.

For L>=32, log H<=.577L+.001, f,g<=1, e/pi<.866,
and Gamma extra 6/h^2+3pi/(4h)<1. Drop positive leading
Perron slack. Remaining decaying Perron terms together <1,
band contribution <=Q+1, far contribution <=Q+1; these
bounds at L=32 extend by monotonicity of L^k exp(-bL)
past k/b, split into nonnegative terms. For band use
(13/6) E L (Q+.577 L+.501); for far use
exp(-2L)/pi times the positive affine L,Q expression.
Lower target using w>=1, dropping 127.562w^2-1.720w>=0
and positive E terms. Put m0=Q+.577L+.501. The remaining
upper polynomial is
  (12.294+1.732)L^2+7.032L+5.823+1
  +.866[(169/72)m0^2+(65/12)m0+2]+2(Q+1).
The lower polynomial is
  14.712L^2+(18.610+8.018+2.382Q)L
  +32.449Q+2.064Q^2+6.570Q+79.146.
Subtract and shift L=32+v,Q=1+u. Every coefficient is
strictly positive, as certified by exact SymPy arithmetic.
This completes the original scalar budget conditional on
the actual analytic inputs. No Lemmas4–8 numerical optimization
needed on this route.

## 4. Executed local acceptance

timeout 90 python scripts/check_grh_ep_theorem29_mass.py
PASS 1324 compact interval cells, max depth11;
minimum lower margins of three shifted coefficient families:
0.0000143242405493,16.5084902683274,83.9249082589864.
PASS infinite tail: exact shifted polynomial all coefficients positive.
mpmath.iv 1.3.0, 35 decimal digits, trusted directed backend;
SymPy 1.14.0 exact rational polynomial coefficients.
Initial commit 78fd990f, corrected interval literal 6/81 into
directed arithmetic e96f7dc5; corrected script rerun PASS,
local git hash-object b5ea8d489fc2203505a3b0180d2a007c5dcbfce2
matches committed blob. Lean/Lake/Agda absent locally, no CI.
Remaining: elaborate original Perron/residue/actual Hadamard,
digamma reflection and infinite sum integrations, actual BMOR
analytic and finite census admission for Lemma30, connect
Theorem3/1 on the real cutoff with previous consumer and
principal/prime-power inputs, kernel replay. No unconditional
GRH, full formal EP theorem, merge or security claim.
