# BMOR weighted Backlund geometry and quantitative assembly

DASHI integration, with Bennett–Martin–O'Bryant–Rechnitzer, Counting zeros
of Dirichlet L-functions (Math. Comp. 90 (2021), DOI 10.1090/mcom/3599;
arXiv:2005.02989v1, pp.8–19) original attribution. PNT+ (Stefan Kebekus,
Matteo Cipollina and contributors), Mathlib and zeta23 (Alpöge–Furman /
Anthropic), Apache-2.0. Schoenfeld source Rayn-McLean and contributors,
Apache-2.0. No external code copied.

## Recovered owners

PNT+ pin 471f10c8, Mathlib/Analysis/Complex/ValueDistribution/LogCounting/
Basic.lean blob 84a6f04ab49697e16ccb885d666bb7b9b03d2025:
logCounting_divisor_eq_circleAverage_sub_const_of_differentiable.
Apply to translated actual auxiliary f_m(c+z), nonzero at z=0;
the trailing coefficient then equals f_m(c). Boundary zeros carry
zero logarithmic weight, and multiplicities are retained. Existing
zeta23 rectangle log derivative contour is the actual count owner.
Schoenfeld pin 82172c3d, S1D2 blob e7610db4ac38ae744acfc67abc9c94094a8a4aaf
(card_zeros_gB_le, analyticOnNhd_gB), S1D3 blob
bdb2cb415981ffad360897143903cdd0be52d5f7
(exists_half_odd_mul_pi_mem_Ioo, abs_sub_le_of_finite_cos_zero,
re_eq_norm_mul_cos) have actual proof bodies. They use zeta and a
crude unpaired count, not the conductor-uniform BMOR theorem.

## Actual auxiliary and center normalization

For primitive nonprincipal chi, set f_m(z) =
[L(z+iT,chi)^m+L(z-iT,chi inverse)^m]/2.
Actual differentiability follows from Mathlib differentiable_LFunction
for both nontrivial characters. On real z the terms are conjugates by
Dirichlet-series conjugation and analytic continuation. For c>1 let
L(c+iT,chi)=K exp(i theta), K>0. Then f_m(c)=K^m cos(m theta).
Instead of obtaining an exact rotation subsequence, for each positive
integer n use m=n if |cos(n theta)|>=1/2 and m=2n otherwise:
cos(2n theta)=2cos^2(n theta)-1 <= -1/2. Thus m tends to infinity,
f_m(c) != 0 and
  -(log |f_m(c)|)/m <= -log K + log(2)/m.
The Euler-product lower bound K>=zeta(2c)/zeta(c) gives the same
asymptotic Jensen center budget. This avoids a Diophantine recurrence
lemma. Actual conjugation and Euler-product lower bound remain formal
inputs, not assumed kernel results. The new Lean source defines the
literal auxiliary and its entire proof and cos_or_double.

## Weighted pairing, including endpoint rounding

Write A=c-1/2, q0=A^2/r, delta=A-q0, sigma1=c+q0.
Assume 0<A<r. The whole central paired segment lies in the disk:
r-(A+delta)=(r-A)^2/r>0. For near right d in [0,delta] and a
left partner e in [0,d], their distances to c are A-d and A+e.
Their product <= A^2, so the sum of Jensen log weights is >=
2B, B=log(r/A)>0. An unpaired near right contributes >=B.
For a far right d in [delta,A+q0], its distance |A-d|<=q0;
it contributes >=log(r/q0)=2B by itself. At d=A it is at the
center, which is excluded by f_m(c) != 0.

To make the pairing count robust to arbitrary starting phase, take a
continuous phase theta(sigma) along the zero-free horizontal segment.
Choose the distinct half-odd-pi levels strictly between m theta(1/2)
and m theta(sigma1), ordered along the direction of endpoint motion,
and choose their first right crossings d_k. These are strictly positive
and increasing, and k-th displacement is >=(k-1)pi. There are n
levels with n>=m|theta(sigma1)-theta(1/2)|/pi-1.
Let E be the BMOR bound (in radians before multiplying by m) on the
reflected phase defect for every 0<=d<=delta. The left phase at -d_k
has absolute displacement >=(k-1)pi-mE. Put
K0=ceil(mE/pi)+3. For every near k=j+K0 this displacement is
>= (j+2)pi, hence at least j distinct strict left crossings exist
before d_k. Pair the j-th earliest left crossing with right j+K0.
The pairing is injective and uses only e<=d_k, with left/right
coordinates disjoint; no center zero is reused. At most K0 near
right crossings are unmatched (even if there are fewer than K0).
The disk weights therefore give
  m S_m >= (2n-u)B, u<=mE/pi+4.
Combining with the endpoint rounding bound and dividing by m yields
  |Delta theta| <= pi S_m/(2B)+E/2+3pi/m.
On the nondegenerate m subsequence the remainder vanishes, giving
the same limiting Backlund inequality as Proposition 5.4.
This ordinary proof uses the actual phase lift and uniform reflected
Gamma defect as inputs; formal first-hit injection and phase lift
transport are still required. No bound on total variation is inferred
from a net endpoint displacement. GRHEPBMORBacklundGeometryExact.lean
has the exact scalar disk margin, pair/single/far log weights and
weighted-count receiver. The finite matching proof is ordinary math,
not a Lean body or kernel receipt.

## Quantitative section 6.1–6.2 scalar acceptance

scripts/check_grh_bmor_geometry.py: exact rational sign certificates
for eleven listed large-ray expressions and nine middle-interval
expressions, with duplicate/overlapping inequalities retained as in
the source ledger. The middle angular bound theta_(1+eta)<=1.62
and other trigonometric/integral inequalities are not included.
Positive shifted monomial coefficients certify the infinite ray;
positive Bernstein coefficients certify compact intervals. Both
numerators and denominators checked. Transcribe the displayed pp.18–19
rational majorants and combine them, including 75/1024 T-dependent
budget. Residual log coefficient is 77/512, slope slack
5939/13107200000. At each interval left endpoint, a positive atanh
series provides a rational lower bound on log(1+ell); monotonicity
extends it across the interval. Positive Bernstein coefficients for
17 intervals and shifted coefficients on ell>=1024 prove the final
scalar inequality for every ell>=27.02, CONDITIONAL on individual
majorants. Local timeout 90 execution PASS 11+9 parameter signs,
17 intervals + infinite ray, one symbolic pair denominator identity;
committed script blob and local git hash-object
809fc00b84940718e61cf090e0b6eeaa22c22503.

## Remaining

Original individual Gamma/arch defect bounds; Rademacher and BMOR
left-strip bound (Theorem 5.7), actual phase and Jensen transport,
explicit circle integral piecewise majorants and interval certificates
from pp.18–19 (not proved by the final scalar sum), middle region
complete numerical envelope, finite census acquisition/completeness.
Prior closed-height and Cor1.2 receivers retained. Also retain
Perron integration and original sharp progression consumers separately.
No local Lean/Lake/Agda kernel or CI, no merge; no new RH/GRH or
cryptographic security result.
