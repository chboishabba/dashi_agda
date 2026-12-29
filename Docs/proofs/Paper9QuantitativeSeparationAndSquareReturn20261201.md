# Paper 9 — explicit rational separation and signed square-return occupancy

Source-written mathematical argument, 1 December 2026. Ivan Niven's
classical polynomial-integral proof of pi irrationality (1947) is the
donor for the separation route; the explicit conservative error budget
below is its quantitative adaptation, not a claimed new sharp
irrationality measure. Existing Chudnovsky, Machin, Bishop and GMP
owners retained; DASHI contributes original-window and indexed
observer transport; JMD/meta-introspector architecture separately
attributed. No kernel acceptance or normality claim.

## A. A direct quantitative separation argument

Let r=a/b with integers b>=1, 3<=r<=4. Write n=2(8b)^2, even, and

f(x)=x^n(a-bx)^n/n!, F(x)=sum_{j=0}^n (-1)^j f^(2j)(x).

This is Niven's finite polynomial, with F''+F=f. Its endpoint
F(0) is an integer: each nonzero derivative at zero has order n+k
and is (n+k)!/n! * binom(n,k)*a^(n-k)*(-b)^k.
The symmetry f(r-x)=f(x) gives F(r)=F(0) exactly.

Let I=int_0^pi f(x) sin(x) dx. Integration by parts in the form
(F' sin-F cos)'=f sin gives I=F(pi)+F(0).
Use the elementary bounds 3<pi<4, sin>=0 on [0,pi], and
sin>=1/2 on [1,2]. Because n is even, f>=0, including when
r<pi. For x in [1,2], x(r-x)>=1. For x in [0,pi],
|x(r-x)|<=4: when x<=r use r^2/4<=4, otherwise x(x-r)<=4.
Thus

1/(2 n!) <= b^n/(2 n!) <= I <= 4(4b)^n/n! <= 4*2^(-n)<1/2,

using n! >= (n/2)^(n/2)=(8b)^n. This bound is deliberately
very conservative and includes both signs of r-pi.

On [3,4] a safe derivative bound for F is

M=(n+1)(2n)!(a+b)^n 4^(2n).

Indeed every derivative term of each monomial of degree <=2n is
bounded by (2n)! 4^(2n) times its absolute coefficient, and
the sum of absolute coefficients of f is (a+b)^n/n!.
Dropping the 1/n! and using n+1 derivative terms gives M.
The mean value/integral inequality yields

|I-2F(0)|=|F(pi)-F(r)|<=M |pi-r|.

Since 2F(0) is an integer and 0<I<1/2, the left side is >=I.
Hence |pi-r|>=1/(2 n! M) > epsilon=1/(4 n! M).

This proves an explicit positive rational separation, not a choice
from an existential classical irrationality statement. For p/b
outside [3,4], use the fixed positive rational gaps from an original
source window lying strictly between 3 and 4. The nonnegative
decimal rationals p/10^L are covered, including depth zero.

## B. Constructive signed witness and native boundary

Given a rational interval [L_k,U_k] containing the original real
and with width <= epsilon, the above bound excludes r from it.
Decidable rational comparison produces either r<L_k or U_k<r.
Existing BishopPiDecimalReceiptApartnessTotalityExact.Avoid and
SingleBoundaryTotalityExact.admitCell can use this finite witness.
This avoids needing to decide the sign of an abstract real
inequality. A stage bound can be computed from the existing
literal width <=2^-k: choose k with 2^-k<=epsilon, e.g. the bit
length of the positive integer 4 n! M. Do not materialize such
an astronomical factorial in production; use a symbolic
power-of-two overestimate, or prefer an adaptive search whose
termination is justified by the bound. The existing conditional
Mahler route is much sharper; do not replace it by this bound.

Formal closure still requires the actual original Bishop
trigonometric/integral chain rule, endpoint sin/cos semantics,
sin lower bound on [1,2], the rational polynomial derivative
and integral comparison, and transport from the proved same-real
identity. This document supplies the explicit mathematical proof
and finite rational separation budget; it is not an inhabited
Agda apartness term. No postulate or imported classical existential
is treated as a constructive proof. The existing Lean Mathlib
irrationality companion remains separate.

## C. Square-only source enclosure for fixed-lag return occupancy

The original Chudnovsky adjacent positive sums give ordered
series endpoints Slo=Tlo/Qlo <= S <= Shi=Thi/Qhi.
For integer depth L put F=426880*10^L. Define

Xlo=floor(sqrt(10005*(F Qhi)^2 / Thi^2)),
Xhi=floor(sqrt(10005*(F Qlo)^2 / Tlo^2)).

Each floor is computed by integer sqrt after exact integer
quotient, with witness X^2 T^2 <= 10005(F Q)^2 < (X+1)^2 T^2.
No dyadic root precision needed. The analytic series enclosure
implies Xlo<=floor(10^L pi)<=Xhi. Coarsening by powers of ten
gives the corresponding inclusive integer range at every depth.
This is a separate mathematical observer and diagnostic, not a
replacement for the original strict dyadic receipt authority.

For a word width m, lag h, B=10^m, T=10^h, the return predicate
on integer prefix q at depth j+m+h is periodic with period BT:
floor((q mod BT)/T)=q mod B. Count its hits in [0,x) by full
periods plus a prefix of the B blocks [wT,(w+1)T). In block w
only integers congruent to w mod B are hits. For [a,b) use
first=a+(w-a mod B) mod B, and if first<b there are
1+floor((b-1-first)/B) hits. Total per period is T, including
short-lag compatibility, by the exact reference count owner.

Hence each actual prefix enclosure [l,u] gives a rigorous
three-way return observer: forced if every integer in the
range hits, excluded if none hits, unresolved otherwise.
Sum lower/upper indicators over original starts. This is an
upper occupancy bound from partial source arithmetic, without
assuming a digit value or periodic pi. The integer range may
contain spurious candidates; that is conservative. Same-word
return counts from the exact full admitted digit history are
used only as independent checks. The existing fixed-lag
limsup obligation remains: need a uniform-in-horizon analytic
upper bound, not merely compute more digits or narrow an
enclosure at finite L.

## D. Acceptance boundaries

Exact JS audit uses original source owner plus additive callback
for its adjacent series rational endpoints. All 1,084,894
counted checks and 32 partial/full cutoff rows are in the
receipt. For 4096 digits, actual cutoff 294; lag 1 width 1
forced/possible at n=73 are 100/3161, at n=147 196/2207,
at n=220 281/1257, at n=294 374/374. Partial enclosures
remain weak because the unobserved tail contributes many
unresolved returns; this is a measured obstruction rather
than an asymptotic result. Full square admission gives exact
finite counts but not normality. No CI, native kernel, physical
GMP benchmark or claim of pi-specific asymptotic cancellation.
