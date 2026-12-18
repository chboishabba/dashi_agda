# EP right-line cap and reflected spectral mass: recovery-first weld

Parent a00955f0a90372a1d70941f66273fe1008dc4a20.
Classical Dirichlet series, Euler products, Hadamard, functional equation
and layer-cake attribution retained. EP: Ernvall-Hytönen–Palojärvi,
arXiv:2003.01925v4 Lemmas 16,17,22–26. BMOR: Bennett, Martin, O'Bryant,
Rechnitzer, arXiv:2005.02989 Corollary 1.2. PNT+ Matteo Cipollina and
contributors; zeta23 Alpöge–Furman / Anthropic, Apache-2.0.
DASHI contribution: the following direct composition and scalar comparisons.

## 1. Direct upstream product derivative (no duplicate infinite analysis)

Pinned PNT+ 471f10c8164d59ed782680c5cd5d884e632e43c9:
Order.lean blob 02e0c427228ad182b67f7d66702012af82a6f25b,
DivisorIndex.lean b7291b28e5f1713cc86085c2b560aaa5b5e6eaae,
DivisorConvergence.lean 016774662ba982187f6beda508e665a7b99c9ff4.
Actual logDeriv_divisorCanonicalProduct_one_eq_tsum proves the infinite
derivative, with summability from EntireOfOrderAtMost.summable_norm_inv_pow_divisorZeroIndex₀.
The divisor index is literally a dependent pair (z,Fin(toNat(divisor(z))))
with z != 0. GRHEPActualHadamardExact.lean directly invokes these
theorems on completedLSym chi; origin nonzero, actual zero support and
analytic multiplicity, affine polynomial factor, actual product derivative
and paired divisor sum are source-written, conditional only on the
explicit order hypothesis and compatible imports. No supplied derivative
identity. Lean version compatibility is not yet established.

For regrouping, project each divisor index to its actual nontrivial
zero via completed_index_zero. For a zero r the existing
completed_divisor_mult identifies the fiber Fin(toNat(divisor(r))) with
Fin(zeroMultL chi r), by casting along the equality. Conversely any
(r,i) on the existing LZeros carrier with i < mult(r) maps to
((r,cast(i)),r != 0). Both composites preserve r and the slot i
(definitional inverse after equality elimination). Regroup the absolutely
summable paired series using this dependent equivalence and finite constant
sum over Fin(mult(r)); the resulting coefficient is m(r). This is an
ordinary proof of the exact remaining reindexing, not a Lean receipt.

## 2. A stronger elementary zeta logarithmic-derivative cap

Let sigma>1 and h=sigma-1. Define a probability measure on positive
integers by p(n)=n^(-sigma)/zeta(sigma). For every integer k>=1,
partition the tail n>=k into literal disjoint k-wide blocks
n=jk+r, j>=1, 0<=r<k. Each block satisfies
  sum_r (jk+r)^(-sigma) <= k*(jk)^(-sigma).
By positivity and absolute convergence,
  P(N>=k) <= k^(1-sigma).
For every t>=0, k=floor(exp(t))+1 is the first integer strictly above
exp(t); hence
  P(log N>t) <= k^(-h) <= exp(-h*t).
The layer-cake identity (Tonelli for the nonnegative indicator
1_{0<=t<log n}) gives
  E(log N) = integral_0^infty P(log N>t) dt <= 1/h.
The identity -zeta'(sigma)/zeta(sigma)=E(log N) follows by
termwise differentiation on sigma>1 (uniform domination on compact
subintervals by log(n)n^(-sigma0)). Thus
  0 <= -zeta'(sigma)/zeta(sigma) <= 1/(sigma-1).
Use the actual positive von Mangoldt Dirichlet series and |chi(n)|<=1
to transport this to all Re(s)=sigma>1. With sigma=1+1/log x,
the right-line cap is log x, strictly below EP's log x+gamma+.478/log x
because gamma>=0 and x>1. The original Lemma28 decimal budget survives
without changing its rounding; replacing its far-region donor by log x
can only improve it. Keep the separate .570 cap at sigma>=2 when sharper.
This is ordinary mathematical proof, not a proof of RH. It eliminates
the need for Stieltjes-constant admission for this particular EP consumer.
GRHEPReflectedBudgetExact.lean has pointwise and finite whole-block
proof bodies; infinite reindex, Tonelli/layer-cake and derivative
transport still need kernel proof.

EP Lemma16 cites Broughan 2009 Lemma2.2 (doi:10.4153/CMB-2009-021-3).
The printed proof and author's preprint differentiate u/(u-1)^2
as if the denominator derivative lacked a factor u. The correct
derivative in u is -(u+1)/(u-1)^3, not (u-3)/(u-1)^3.
This is a specific issue in that derivation, not a refutation of the
claimed inequality. The block proof above bypasses it entirely; no
claim about the stronger two-sided Broughan result.

## 3. Reflected mass weld, no BMOR dependency for Laurent or outer contour

Write D(s)=Lambda'_chi(s)/Lambda_chi(s) for the actual completedLSym.
From the functional equation and conjugation of the character series
(first on Re(s)>1, then by analytic continuation), D(1-conj(s))=
-conj(D(s)) at regular points. The constant root number disappears.
Let w=2+ih, v=-1+ih. Both are regular. Under GRH r=1/2+i gamma,
  1/(w-r)-1/(v-r)=3/(9/4+(gamma-h)^2).
The actual paired divisor identity therefore yields
  M(h):=sum_r m(r)*3/(9/4+(gamma-h)^2)=2 Re D(2+ih).
All summands nonnegative and the sum absolutely convergent.
This equality is conditional on completed-function Hadamard admission
and GRH; it does not assume BMOR, nor does it prove GRH.
Conductor/Gamma and positive Dirichlet-series bounds now control M(h)
directly. On the actual original r-carrier:

Outer |gamma-h|>=1:
  3/(gamma-h)^2 <= (13/4)*3/(9/4+(gamma-h)^2).
Thus the EP paired outer contribution on -1<=sigma<=c (c<3) is at
most (13/4)M(h)=(13/2)Re D(2+ih). No separate outer-shell census,
no numerical local count, no extra log-squared growth. This is also
the positive real-part comparison in EP Lemma24, now obtained
without bounding the Hadamard constant by a separate Laurent budget.

Near |gamma-h|<=1:
  3/(9/4+(gamma-h)^2)>=12/13.
Hence the multiplicity count <=(13/12)M(h). For selecting a height
inside [T-1,T+1], use M(T) to bound the count in that closed band;
distinct heights <= multiplicity count. Largest-gap clearance
>=1/(1+(13/12)M(T)), and for the negative band use M(-T).
The near budget is obtained from the shifted M(h) bound, not an
incorrect reuse of the unshifted selection-band count.

Laurent at zero:
  |2/(r(2-r))| <= 2*3/(9/4+gamma^2).
Squaring reduces this to
  4*(9/4+gamma^2) <=36*(1/4+gamma^2),
whose slack is 32 gamma^2. Therefore the entire Laurent spectral norm
<=2 M(0)=4 Re D(2). The existing unified Laurent formula
  b_a=F(2)+a-sum_r m(r)*2/(r(2-r))
gives |b_a|<=|F(2)|+a+4 Re D(2).
Use Re D(2)=Re F(2)+.5 log(q/pi)+.5 psi(1+a/2).
With |F(2)|<.570 and psi(1+a/2)<=psi(2)=1-gamma<=1
(the classical positive trigamma series), and log pi>=0,
  |b_a| < 2 log q + 4.850 + a.
Thus a uniform bound 2 log q+5.850 works for both parities,
conditional on the actual analytic inputs. This is stronger than
the previous 2.751 log q+23.878 even and +24.878 odd bounds and
avoids the BMOR donor for this endpoint. Retain the original bounds
for exact-source comparison. The closed-height sharp spectral sum
(Lemma30) still needs a genuine global count; reflected mass is not
a replacement for its leading log-squared coefficient.

## 4. Remaining source/acceptance

Original BMOR Cor1.2 confirmed on the closed abs-height carrier:
error min(.247 log(qT)+6.894,.298 log(qT)+4.358).
The existing corrected height receiver is retained; no false
identification with the printed EP shifted logarithm.
Actual order-one hypothesis remains to elaborate with compatible
PNT+ and zeta23; exact divisor reindex and actual reflection
(logarithmic derivative conjugation) need kernel proof; infinite zeta
block/layer-cake transport, explicit digamma and .570 cap, sharp
global count, principal branch and final EP numerical assembly remain.
Local exact SymPy and Fraction regression: three symbolic identities
and 3084 scalar controls PASS (not proof of universal inequalities).
No Lean/Lake/Agda on PATH, no CI, no merge. No new unconditional RH,
GRH, prime discovery, production or cryptographic security claim.
