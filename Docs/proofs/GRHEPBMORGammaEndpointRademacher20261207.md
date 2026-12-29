# Actual Gamma endpoint budgets and Rademacher strip geometry

DASHI ordinary proofs and executed exact scalar certificates. BMOR,
Counting zeros of Dirichlet L-functions (Math. Comp. 90 (2021),
DOI 10.1090/mcom/3599, arXiv:2005.02989v1 pp.4–7,12–13,18)
and Rademacher (Math. Z. 72 (1959), 192–204) attribution retained.
PNT+ (pin 471f10c8), zeta23 and Mathlib (pin fc4f59e5), Apache-2.0.
No kernel acceptance claimed.

## 1. Direct actual reflected Gamma defect

Use existing all-nonpole hasSum_digamma, not a new Stirling envelope.
For x=1/4+a/2, y=T/2, v=d/2, p=n+x, the prior reflected
derivative is a convergent series of nonnegative terms. Integrate
from 0 to v, using monotone convergence (or uniform O(n^-3) on
each compact displacement interval) and the elementary atan
primitive:
 D_n=2 atan(p/y)-atan((p+v)/y)-atan((p-v)/y).
Let A=(y+ip)^2. The ratio A/(A+v^2) has real-positive numerator
after multiplying by conj(A+v^2), with real part
 H=(p^2+y^2)^2+v^2(y^2-p^2)>0
and imaginary part 2ypv^2. Indeed v<=5/16<5/14<=y so
 H >= (1-v^2/(p^2+y^2))(p^2+y^2)^2>0.
The phase difference is continuous from v=0; since the ratio
stays in the open right half-plane it equals atan(2ypv^2/H),
with no branch ambiguity. Use atan(u)<=u.

For A0=(p^2+y^2)^2 and C=y^2-p^2, second derivative of
v^2/(A0+C v^2) is 2A0(A0-3Cv^2)/(A0+Cv^2)^3.
If C<=0, positivity immediate. If C>0,
 A0-8p^2 C=(y^2-3p^2)^2, and 8p^2>=1/2>3(5/16)^2.
So the rational upper envelope is convex in v (also in d).
Finite partial sums and then their limit remain convex; the
affine target needs testing only at d=1/4 and 5/8.

On a height cell [lo,hi], put l=lo/2,h=hi/2. For n<N=128,
bound the numerator by 2hpv^2, denominator by its value at l
(it increases with y^2). For n>=N, denominator >=
p^4(1-v^2/(N+x)^2), and sum p^-3 <=
1/[2(N-1+x)^2] by monotone integral comparison. The script
rounds each of the 128 positive rational bounds and tail
UP at 10^-12. Pi lower bound by Machin alternating series.
The affine target is decreasing in T because its numerator
is positive at both displacement endpoints.

For y>=40, use the unimodal f(p)=p/(p^2+y^2)^2: a shifted
unit-spaced positive lattice sum is bounded by integral_0^inf
plus max f (compare each side of the peak with adjacent unit
interval integrals, leave the largest sampled term uncharged).
Integral =1/(2y^2), max <=1/(2y^3) by 2py<=p^2+y^2.
Since H>=(1-v^2/y^2)(p^2+y^2)^2, the entire sum <=
(v^2/y)(1+1/y)/(1-v^2/y^2). This decreases with y and
increases with v; at y=40,v=5/16 its quotient by pi is
<1/1024. Therefore all T>=80 paid, no sampling.

This establishes the actual D(d/2)/pi <=
((640+216a)d-112-39a)/(1536(3T+3a-1))+1/1024
for 1/4<=d<=5/8, T>=5/7. It is not a bound on the
paper's auxiliary E function. Combined with the prior
monotonicity of actual D, it supplies the required uniform
reflected phase control. Formal integration, arctan identity,
convexity and rational interval replay remain to be elaborated.

## 2. Main-term Gamma replay

BMOR Eq(2.3), Lemma3.1: for x=1/4+a/2, y=T/2,
z=x+2 and h=1/y, write
 A(z,h)=atan(z h)/h, B(z,h)=log(1+z^2 h^2)/h^2.
At h=0 their limits are z,z^2. They decrease with h>=0,
as follows from A=int_0^z (1+h^2 u^2)^-1 du and
B=int_0^(z^2) (1+h^2 u)^-1 du.
The shifted Stirling expression for T*g is
 (4/pi)[-(x+3/2)A(z,h)-1/(12(1+z^2 h^2))
          +B(z,h)/2+A(x,h)+A(x+1,h)].
Its absolute error is <=(4/pi)(4+3pi)/1440 *
 h^2/(1+z^2 h^2)^(3/2) by Lemma3.1.
This ordinary classical Stirling remainder remains a formal
dependency; the previous actual reflected D estimate did NOT
use it. Inspect PNT+ GammaStirlingAux.lean f7ca0575,
Gamma/StripBounds.lean db19bf58 and GammaBounds.lean
9061dbd9: norm/finite-order and recurrence bounds, not the
specific log-Gamma remainder. No duplicate norm owner.

On h in [0,14/5], use monotone endpoint bounds, exact
alternating atan, log atanh plus geometric tail, Machin pi
bounds, and rational sqrt lower bound via integer isqrt.
For the remainder on [l,h], h^2/(1+z^2 h^2) bounded at
h and 1/sqrt(1+z^2 h^2) bounded at l. Round component
enclosures outwards at 10^-14. The initial overly loose
remainder bound replacing the sqrt by 1 failed at T=5/7;
the corrected bound was actually executed and passed.
Obtain |T*g| <= (2-a)/50 for both parities across the
whole compactified height domain. No assertion of a new
formal Stirling theorem.

## 3. Parameter and aggregate transport

Use original large and middle c,r,eta. Exact polynomial
positive certificates show 1/4<delta<2/5 for ell>=27.02,
1/4<delta<5/8 for 5.98<=ell<=28. Replacing delta by 2/5
in the large-range affine bound and adding (2-a)/(50T),
the rational difference to 1/[14(T-1/5)] is positive
for both parities on T>=5/7 (shifted coefficients).
Thus the original Section 6.1 Gamma budget holds with
actual D instead of E, conditional only on the ordinary
phase and main-term derivation. Previous 76/1024 combined
circle aggregate and final arithmetic retained.

## 4. Rademacher base and central strip: ordinary proof

For a=0,1 put R_a(s)=Gamma((a+1-s)/2)/Gamma((a+s)/2).
In -1/2<=sigma<=1/2 the numerator has positive real argument.
Use holomorphic reciprocal Gamma to extend the quotient through
denominator poles. At sigma=1/2, norm is 1 by conjugation.
The exact alternating recurrence is
 R_0(s)=(s/2) R_1(s+1), R_1(s)=-(s/2) R_0(s+1).
Therefore on sigma=-1/2, norm R_a=|s|/2=|s+1|/2.
The quotient has at most exponential growth on the strip:
Euler integral bounds the numerator uniformly by real Gamma on
a compact positive real interval; reflection 1/Gamma(w)=
sin(pi*w) Gamma(1-w)/pi bounds the inverse denominator
by C exp(pi |Im w|), because Re(1-w) is in a compact positive
interval. This avoids any need for Stirling for this strip step.

For a holomorphic F on a strip l<=sigma<=b, l>-1, suppose
|F|<=C0 (K|s+1|)^(lambda*(b-sigma)) on both boundaries,
where lambda>0, C0,K>0, and log^+|F| grows at most polynomially
in |t|. Put
 U(s)=log|F(s)|-log C0-lambda*(b-sigma)log(K|s+1|).
At nonzeros F the log modulus is harmonic, and the elementary
weight Laplacian is -2(1+sigma)/[(1+sigma)^2+t^2].
Hence Delta U is strictly positive. Subtract epsilon times
the harmonic barrier cos(k(sigma-mid))*cosh(kt), choosing
0<k<pi/(b-l). It is positive throughout the closed strip and
dominates polynomial growth on horizontal edges of a sufficiently
large rectangle. On vertical edges U<=0. A positive maximum
cannot occur at a zero (log modulus tends to -infinity there),
nor at a nonzero interior point, where the second derivative
test contradicts Delta U>0. Let rectangle expand and epsilon
decrease to zero. This gives the sharp weighted comparison,
not a looser complex variable-power bound with an argument factor.

For R_a use l=-1/2,b=1/2, lambda=1,K=1/2,C0=1.
Obtain |R_a(s)| <= (|s+1|/2)^(1/2-sigma).
For sigma<0 choose k=-[sigma] (nearest integer ties toward zero).
Iterating the actual recurrence gives
 |R_a(s)| <= 2^(-k) prod_{j=0}^{k-1}|s+j| *
 (|s+k+1|/2)^(1/2-sigma-k).
At real points use continuity, including denominator poles.
The actual Dirichlet functional equation, unit root number,
Gamma factor parity, and Euler-product upper bound at 1-s
then give BMOR Theorem5.7 precisely:
 |L(s,chi)| <= zeta(1-sigma)*(q/(2pi))^(1/2-sigma)
 * |s+k+1|^(1/2-sigma-k) prod_{j=0}^{k-1}|s+j|.
For -eta<=sigma<=1+eta, 0<eta<=1/2, the left
boundary -eta is covered by k=0, the right by the
Dirichlet-series bound. Actual L is entire (chi nonprincipal);
polynomial growth on Re s>=1/4 follows from zeta23 LGrowth,
and for Re s<=1/4 follows from the just obtained base ratio
and right-half-plane growth at 1-s (Re>=3/4).
Apply the same weighted comparison with l=-eta,b=1+eta,
lambda=1/2,K=q/(2pi),C0=zeta(1+eta).
This is exactly BMOR Lemma5.6(5.3), with no GRH input.

GRHEPBMORRademacherExact.lean writes the literal alternating
Gamma ratio recurrence and finite shift product, scalar strip
Laplacian and convexity numerator. The analytic log modulus
harmonicity/maximum argument, boundary evaluation, root-number
and Euler-product transport, and final Rademacher proof are
ordinary math, not complete Lean bodies. Mathlib existing
PhragmenLindelof.vertical_strip is a generic donor; no claim
that it directly proves variable weights. No duplicate Gamma
reflection/recurrence owner.

## 5. Executed receipts

Local timeout 90 Python/SymPy, no CI:
check_grh_bmor_gamma_endpoint.py PASS 40+73+23+76=212
intervals and infinite tail, blob d538a56c595fc61244843a28879d2d661c133900;
check_grh_bmor_main_gamma.py PASS 378+1287=1665 intervals,
blob 5838a2e9d5ac79c7bc934da78017e8af82f042f6;
check_grh_bmor_gamma_aggregate.py PASS six exact inequalities,
blob cc6b80fca4bb7438623db8e1e086c12ce4a2318e.
All exact arithmetic, not kernel proofs. Lean/Lake/Agda
not available on local PATH. Remaining formal obligations:
actual analytic phase lift and integration, shifted Stirling
remainder, finite certificate replay and weighted maximum
argument, actual Jensen pairing and circle growth transport,
individual zeta/circle numerical majorants, corrected middle
assembly, finite census, Perron/progression final assembly.
No merge, no unconditional RH/GRH or security claim.
