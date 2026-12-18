# EP progression consumer: uniform Laurent replacement and signed partial summation

Johl Brown / DASHI integration. Ernvall-Hytönen and Palojärvi,
Explicit bound for the number of primes in arithmetic progressions
assuming the generalized Riemann hypothesis, arXiv:2003.01925v4,
Theorem 3, pp.40–46, original attribution retained. Mathlib, PNT+
and zeta23 attribution retained. This is a conditional consumer
proof; not a new admission of the primitive contour theorem.

## Recovered latest source owners

Agda #1576 head 723c632e, GeometricFourierCharacterHistoryExact.agda:
actual ordered group fold, recoverIncrement/recoverBoundary and
homomorphism transport. Do not replace complex character orthogonality
by the concrete C3 example. Agda #1546 head a5fd020c,
scripts/check_paper9_factorized_receipt.py: independent expanded
versus factorized replay and refusal pattern. Use independently
replayable scalar coefficient ledger here, not a new arithmetic carrier.
Agda #1551 ec8a59bd, #1567 23f1febc and Lean #131 6cfd2c61,
#126 99fd05fc inspected for changed-path relevance; no direct sharper
EP receiver identified from their changed filenames.
Existing branch GRHDirichletWeightedPrimeExact.lean blob 42b32604
owns character_error_assembly, primitive_difference_le_scalar,
missing_mass_exact and prime-power fibres. GRHEPParityExact.lean
owns primitive_odd_census and primitive_odd_iff. GRHAllCharacterSharpBudgetExact
owns conductor-one reduction and separate principal/nonprincipal
branches. GRHNativePublicCountExact.lean owns natural residue count.
Mathlib pinned fc4f59e5 NumberTheory/AbelSummation.lean blob 3e356a8d
owns sum_mul_eq_sub_sub_integral_mul for real endpoints and
sum_mul_eq_sub_integral_mul₁ for c(0)=c(1)=0. Reuse actual Abel
summation owner for real cutoff through floor, not a rounded real
main term or smoothed prime count.

## 1. Replace only the odd-character Laurent average

The pre-Lemma21 inequality on EP printed p.40 has remainder
3.179 log q+104.563 plus the odd average of |L'(0,chi*)/L(0,chi*)|.
Preserve all its earlier bounds as explicit premises, including
the sharp primitive contour and spectral estimate.
From the preceding reflected-mass ordinary argument (not kernel
admission), with the less sharp right-line cap |F(2)|<=1:
|b_a| <= |F(2)|+a+4 Re D(2)
<= 2 log conductor + 7+a.
Here D is completed logarithmic derivative and Re D(2)<=
1+.5 log(conductor/pi)+.5 psi(1+a/2)<=1.5+.5 log conductor.
The digamma bound follows from its positive real derivative and
psi(2)=1-gamma<=1. For odd a=1, b_a=F(0), giving
|F(0)|<=2 log conductor+8. The |F(2)|<=1 cap is the sigma=2
case of the prior ordinary zeta block/log derivative bound.
No .570 cap needed for this replacement.

Conductor divides level q and oddness survives primitive induction.
Exactly phi(q)/2 original level-q characters are odd, by the actual
existing primitive_odd_census. Do not deduplicate after conductor
projection. Thus the odd average <= log q+4. The uniform replacement
for R1 is
    Rnew(q)=4.179 log q+108.563.
It is less than all three original R1 expressions on their original
domains: for q<400000 use log q<13 and drop the positive sqrt terms;
for q>=400000 use log q>12, and for the final region log log q>0.
The exact rational polynomial comparisons are in the new script.
This removes the need for the separate piecewise odd-Laurent estimate
for this consumer, NOT the independent BMOR small-height zero census,
nor the upstream Hadamard/GRH/reflection assumptions.

## 2. Direct partial summation with the original coefficients

Let L=log x, Q=log q, X=sqrt x, Y=x^(1/4), l=log 2.
For x>=q>=3 use the original pre-odd-average Theorem 3 bound with
Rnew. Let A=1/(8 pi phi(q))+1/(6 pi), B=.184 Q+8.250,
C=5.314 Q+124.318+1.4262, D=5.048 Q^2+109.573 Q+725.316,
E=2.015 Q+.5. The 1.4262 term is the original global proper
prime-power bound from Rosser–Schoenfeld; keep it as a named input.
Thus |theta(t)-t/phi(q)|<=A sqrt(t) log^2 t+B sqrt(t)log t+
C sqrt(t)+D sqrt(t)/log t+E log t+Rnew for every t>=2,
even t<q (Theorem 3 domain is x>=2, not x>=q).

Abel summation on the actual real cutoff gives an error bounded
by endpoint plus weighted integral, and normalization
|2/log2-li(2)|/phi(q). A sufficient bound for the latter is 1.45.
For example use the classical Ei series at u=log2:
li(2)=gamma+log u+sum_{k>=1}u^k/(k*k!).
Since 0<=gamma<=1, log u>-.45, u>.69, and sum<=exp(u)-1=1,
we have 0<li(2)<2<2/u. Since phi(q)>=2 and 1/u<1.45,
the normalization follows. The Ei series and Euler constant bounds
are ordinary classical inputs; not formalized here.

For k=1,2,3 split the integral int_2^x 1/(sqrt(t)log^k t) dt
at sqrt(x). On the first piece compare sqrt(t) to Y in the
representation sqrt(t)/(t log^k t), retaining oriented integrals
when sqrt(x)<2. On the second piece use log t>=L/2. This gives
    I1<=Y(log(L/2)-log l)+4(X-Y)/L,
    I2<=Y(1/l-2/L)+8(X-Y)/L^2,
    I3<=Y(1/(2l^2)-2/L^2)+16(X-Y)/L^3.
The other integral contributions are exactly
2A(X-sqrt2), E(log L-log l), and Rnew(1/l-1/L).
The endpoint Rnew/L cancels the last negative term.
The coefficient of Y log L is B, dropping -B Y log(2l)<=0.
All positive coefficients round upward to the original Theorem 1,
as certified in the exact script: B+2A<=.184Q+8.396,
C+4B<=6.05Q+158.745, D+8C<=5.048Q^2+152.085Q+1731.270,
C/l+D/(2l^2)<=5.254Q^2+121.765Q+939.260,
and 16D is exactly the last coefficient. Negative terms use lower
bounds on their magnitudes. Drop the nonpositive -16D Y/L^3
and -2A sqrt2. The remaining signed residual is at most
    -(11.364Q+284.488)Y/L
    -(10.096Q^2+261.658Q+2456.585)Y/L^2
    +E log L+3Q+3+1.45 Rnew.
Indeed E(1-log l)+normalization<=1.45 E+1.45<=3Q+3.

## 3. Uniform signed residual: no Lemma32 three-region optimization

For every L>0, calculus gives Y/L>=e/4>.67 and
Y/L^2>=e^2/64>.113 (minima at L=4 and L=8).
The elementary log tangent at 4 yields
log L<=L/4+log4-1<=L/4+.4.
Maximize L^2 exp(-L/4) and L exp(-L/4) separately
(at L=8 and L=4): L log L exp(-L/4)<=16/e^2+1.6/e<3.
Consequently log L<=3Y/L. Combine that with the first
negative term before substituting lower bounds for Y/L.
The remaining polynomial upper bound is exactly
    -71303 Q^2/62500 -12035767 Q/500000 -61355943/200000
<= -306.779715 < -237.934.
Thus original Theorem 1 constants survive with Rnew and without
the original piecewise Lemma32 optimization. This proof is conditional
on the original pre-odd-average estimate and the reflected Laurent
cap, prime-power and Abel/li inputs; it is not a claim of full EP
or GRH admission. The earlier conservative uniform estimate remains
a separate path.

## 4. Actual local certificate

Executed timeout 90 python /mnt/data/check_grh_ep_progression_receiver.py:
PASS 7 coefficient comparisons; signed remainder <= -237.934 for Q>=0
signed remainder polynomial: -71303*Q**2/62500 - 12035767*Q/500000 - 61355943/200000
PASS all 3 R1 region comparisons; conditional on prior analytic inputs.
Uses exact Fraction and SymPy rational polynomial coefficients,
atanh log series, Machin pi, positive Taylor e bound.
Commit 1c478132; local git hash-object matches fetched blob
10d1ed81cfa9d107b818deecf09646261b14dc2b.
GRHEPProgressionReceiverExact.lean 939eef2f writes finite original-level
odd average, conductor bound, uniform remainder and scalar coefficient
receivers. No local Lean kernel receipt. Remaining actual pre-odd
sharp estimate (Perron/contour and BMOR count), formal Laurent cap,
actual Abel and log-integral transport, li normalization, global
proper-prime-power bound source, kernel replay. No CI or merge.


## 5. 9 December — source-written final actual-carrier EP1 and EP3

The earlier section 2 explicitly assumed the original sharp
proper-prime-power estimate and a classical Ei series normalization.
Those are no longer necessary for this route. 29714e31 already
composes the stronger raw primitive, original level character
average, real theta and literal Abel identity; retain its excess
coefficient slack through prime powers. New source
GRHEPPublicEP1Exact.lean at bdff45b3 uses the original Theorems
1 and 3 from EP arXiv:2003.01925v4 pp2–3 (rendered original page 2
also inspected). Attribution to EP, Mathlib, PNT+, zeta23 and
conditional Schoenfeld donor retained.

**Classical principal value, no Ei input.** For 0<u<1 let
g(u)=1/log(1+u)+1/log(1-u). From the two log tangents,
u/(1+u)<=log(1+u)<=u and u<=-log(1-u)<=u/(1-u).
Thus 0<=g<=2. Symmetric substitution t=1±u gives, exactly,
PV_epsilon(x)=integral_epsilon^1 g+integral_2^x 1/log t
for x>=2 and 0<epsilon<1. The bounded integrand is measurable
and integrable; the omitted paired interval has absolute integral
<=2epsilon. Define classicalLi by the integrals with epsilon=0
after pairing, and prove classicalLi_is_original_PV via metric
limit. Thus 0<=classicalLi(2)<=2 and, since phi(q)>=2,
|(2/log2-classicalLi(2))/phi(q)|<=1.45.
This is the original symmetric principal value, not Li normalized
to zero at two. No Euler constant or Ei formula assumed.

**Actual weighted residue.** Let L=log x, Q=log q, X=sqrt x,
Y=sqrt X, l=log2. For real x>=q>=3 use actual_public_abel and
the derivative of x/log x to get exactly
 pi(x;q,a)-li(x)/phi =
 (theta(x;q,a)-x/phi)/L +
 integral_2^x (theta(u;q,a)-u/phi)/(u log²u) du +
 (2/l-li(2))/phi.
Actual floor sum integrability uses Mathlib integrableOn_mul_sum_Icc.
Retain the previous safe slightly wider C=5.314Q+125.7442
in the receiver (not an additional sharp prime-power premise).
The other coefficients and Rnew are the prior section 2 values.
The weighted envelope integrates into the three split integrals
I1,I2,I3, 2A(X-sqrt2), E(log L-log l), R(1/l-1/L).
First interval oriented even when sqrt(x)<2; when the orientation
reverses, sqrt(u)>=Y on [sqrt(x),2] reverses the required
comparison. Second interval u>=sqrt(x) has log u>=L/2. All
three previous split inequalities and their actual primitive
integrals are source-written.

**Global signed comparison.** No derivative optimization needed:
exp(z)>=e*z from exp(z-1)>=z. With e>=2.7,
Y/L>=.67, Y/L²>=.113. Log tangent at L/4 gives
log L<=L/4+.4<=2.3Y/L+.6Y/L<=3Y/L.
Retain exact prior coefficient comparisons and signed_remainder.
The exact rational upper polynomial of its remainder is
-71303 Q²/62500-12035767 Q/500000-61355943/200000 < -300
for Q>=0. The source strict comparison also retains the
strictly negative -2A sqrt(2). Therefore the new actual_real_ep1
uses the published strict EP1 coefficients including -237.934.
The real principal-value and original count remain literal.
publicCountIntReal_literal identifies arbitrary signed integer
residue with actual prime sum using ZMod canonical representative.

**Original EP3 remainder** uniformR_lt_epR1 uses e enclosure
2.7<=e<=2.72 to get exp12<400000<exp13. Small Q<13,
remaining Q>=12; drop nonnegative sqrt and log Q contributions,
compare rational polynomials. actual_real_ep3_original strict,
actual_integer_ep3_original on original epError, and
actual_prime_exists_of_ep_margin consumes existing margin receiver.
All progression hypotheses restricted to primitive conductors
d dividing actual level q; principal RH/Schoenfeld statement
PrincipalSource remains explicit (existing isolated donor).

**Receipts.** Local timeout90 replay of check_grh_ep3_raw.py
hash 86aeb15c4cf928c4a4a9d4cddff4b5ec1844c32f passed 2247
raw/scaled numerical cases,384 actual residue Abel identities,
24 exact Taylor premises,11 LCM checkpoints and coefficient checks.
New timeout90 check_grh_ep1_terminal.py, committed 0d8121b5,
hash b5819e8eb899c3bc0fe35fdecd49550b754dfd70, passed
53 directed rational paired-log controls,7 exact coefficient
comparisons,3 R1 region comparisons, exact signed polynomial,
48 numerical PV truncations,192 numerical split-integral
comparisons (15 at x<4),1344 strict numerical EP1 scalar cases.
mpmath 45dps diagnostics are not a proof or directed interval
certificate of all real integrals. Lean/Lake unavailable locally;
all Lean source remains unelaborated. No CI or merge. Remaining
actual proof-graph import/toolchain compatibility, kernel/API/tactic
repair and axiom audit, including isolated principal donor; not a
claim of unconditional RH/GRH or kernel acceptance.
