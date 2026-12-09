# EP terminal reduction: variable-width spectral mass, no low BMOR census, unified progression assembly

Johl Brown / DASHI integration. Original mathematical sources:
Ernvall-Hytönen–Palojärvi, *Explicit bound for the number of primes in
arithmetic progressions assuming the generalized Riemann hypothesis*,
Math. Comp. 91 (2022), DOI 10.1090/MCOM/3691,
https://arxiv.org/pdf/2003.01925v4, printed pp.35–40 (Lemma 30 and
Theorem 3 assembly); Bennett–Martin–O'Bryant–Rechnitzer, *Counting
zeros of Dirichlet L-functions*, Math. Comp. 90 (2021),
DOI 10.1090/mcom/3599, https://arxiv.org/pdf/2005.02989v1,
printed pp.2 and 19 (Cor.1.2, analytical regions 6.1–6.2 and numerical
census 6.3). Classical Hadamard, reflection, Cauchy/Stieltjes
resolvent integral, Abel finite layer cake and Euler product.
Original PNT+ (Cipollina and contributors), zeta23
(Alpöge–Furman/Anthropic), Schoenfeld and Mathlib attribution retained.
The pages above were visually rechecked. Conditional ordinary
mathematical reductions and local scalar receipts; no claim of
unconditional RH/GRH, new global zero count, or kernel acceptance.

## 0. Recovered actual owners

Entry #1559 1aaaca91. #1576 723c632e, #1551 1afe4680,
#1580 9a9004ca, #1582 5d62175d, Lean #121 8d026b2e.
Latest changed-path review also includes #1560 finite/repeating
certificates and #1583 indexed exact cover. Master
ConsumerDescentMinimalObserverExact d0961074 and
PrimeCountingTransforms 97af064d exist; master paths
ModularHyperfabricMemoizedConsumerExact and
ModularHyperfabricCertifiedConsumerCutExact returned 404, so do
not assume these branch owners are merged. No new direct analytic
zero-census proof found by changed-path audit. The E8/Loewner
geometry suggests varying the existing observation rather than
substituting another carrier; no transfer of their finite/analytic
theorems to Dirichlet zeros.

Actual retained analytic owners:
GRHEPActualHadamardExact fe8fef17, GRHEPDivisorFiberExact c3d206bf,
GRHEPActualReflectionExact b85b7e71, GRHEPRealMassExact 2bde38fc,
GRHEPBoundedHeightExact b9c2d627, GRHEPBMORCorollaryExact ac3ecc40;
GRHEPCanonicalKernelExact for absolute canonical summability.
Prior ordinary proofs GRHEPReflectedMassZetaCap dca97cc9,
GRHEPTheorem29DirectMass eea88c0d,
GRHEPSharpContourMass 2b19fdac,
GRHEPBMORDirectCircleEnclosures fe234e03 and
GRHEPProgressionUniformLaurent bbd3b422.
Original finite weighted/character owner 42b32604, all-character
principal transport e0b323d6, literal public count 695a7aa2.
Lean #121 zeta23 FullLineChiProof actual
logDeriv_completedLSym_sub_L / _inv and GammaSideChi actual
logDeriv_archChi inspected. Existing ordinary right-line
zeta block cap remains the analytic proof, not a new premise.

## 1. Actual variable-width observation

Fix primitive nonprincipal chi of conductor q>=3 (no such
primitive character at q=2); assume GRH on its actual divisor.
Write rho=1/2+i gamma, multiplicity m(rho). For w>=1 define

  K_w(y)=2w/(w^2+y^2),
  M_w=sum_rho m(rho) K_w(gamma).

Pair the original completed logarithmic derivatives at
s=1/2+w and v=1/2-w=1-s. Both are regular. Pointwise,

  1/(s-rho)-1/(v-rho)=K_w(gamma).

The original canonical paired derivative identity cancels its
affine Hadamard constant. The differentiated functional equation
replaces D_chi(v) by -D_(chi^-1)(s). Thus exactly

  M_w=Re D_chi(s)+Re D_(chi^-1)(s).

The summability is the existing absolute canonical difference
on the same multiplicity carrier; no pairing of distinct zeros
or symmetry of ordinates is needed. Positivity gives a bound
for every finite subset by M_w. New
GRHEPVariableWidthMassExact.lean 33f9efa0 writes the actual
paired-kernel, summability, actual completed identity, finite
positive mass and finite integral transport proof bodies.
It invokes the existing completed_order_actual source, not a
new order axiom. Unelaborated.

The prior ordinary bound |L'/L(s)|<=1/(Re s-1) applies to both
characters. For positive real z, the actual digamma series
gives psi(z)<=log z: the decreasing function 1/(t+z) has
sum over left endpoints at least its integral; take the limit
log N - sum_{n=0}^{N-1} 1/(n+z), and
log(N+z)-log N -> 0. For parity a in {0,1}, the original arch
derivative is (log(q/pi)+psi((s+a)/2))/2. Hence for all w>=1,

  M_w <= B(Q,w)=Q-log(2pi)+log(w+3/2)+2/(w-1/2),
  Q=log q.

Only finite sums are integrated below. No exchange of a
non-admitted infinite zero sum with an integral is required.

## 2. Exact clipped kernel, reverse-solved from the spectral target

Under GRH the normalized norm of a summand is
f(y)=1/sqrt(1/4+y^2), y=|gamma|.
The Cauchy integral gives

  f(y)=(2/pi) int_0^infty du/(u^2+1/4+y^2)
      =(2/pi) int_(1/2)^infty
           [w/sqrt(w^2-1/4)] dw/(w^2+y^2).

Subtract (2/pi) int_1^infty dw/(w^2+y^2). All remaining
integrands are nonnegative. Multiply by (1+y^2). On [1/2,1]
the ratio (1+y^2)/(w^2+y^2)<=1/w^2; on [1,infty) it is <=1.
The resulting two integrals are respectively
  int_(1/2)^1 dw/(w sqrt(w^2-1/4))=2pi/3,
  int_1^infty (w/sqrt(w^2-1/4)-1) dw=1-sqrt(3)/2.
Consequently, with c=0.71 > 2/3+(1-sqrt(3)/2)/pi,

  f(y) <= c K_1(y)+(2/pi) int_1^infty dw/(w^2+y^2).

This is valid also at y=0 (no special zero exclusion).
For B>=1 the omitted integral from B to infinity is <=1/B.
For y<=B, K_B(y)>=1/B. Since 2/pi<2/3, at a finite
target U>=1 we obtain

  sum_(|gamma|<=U) m f(|gamma|)
    <= c M_1+(1/pi)int_1^U M_w/w dw+(2/3) M_U.       (LOW)

For U>=A>=1 instead cut the kernel at A for y<=A, using
the omitted tail <=1/A. For A<y<=U, use f(y)<=1/y.
The exact clipped finite Abel identity (existing
clipped_inverse_identity) gives

  sum_(|gamma|<=A) m/A + sum_(A<|gamma|<=U) m/|gamma|
     = N(U)/U + int_A^U N(t)/t^2 dt.

The central boundary is paid exactly once. Therefore

  sum_(|gamma|<=U) m f(|gamma|)
    <= c M_1+(1/pi)int_1^A M_w/w dw
       +N(U)/U+int_A^U N(t)/t^2 dt.                 (HYBRID)

No BMOR information at t<A is used in this expression.
This is the decisive improvement over retaining the standalone
real-width tail penalty at U: its excess O(log U) term would
fail the original coefficient at large L (e.g. q=3, L=40
in preliminary numerical comparisons). Do not promote that
standalone all-height bound to EP Lemma 30.

## 3. Original constants, every real x>=2

Let L=log x, U=exp(.577L)+9.509, K=Q-log(2pi).
For w>=1, log(w+3/2)<=log w+3/(2w), so

  (1/pi) int_1^B M_w/w dw <=
  I(Q,B)=[K log B+(log B)^2/2
             +1.5(1-1/B)+4 log(2-1/B)]/pi.

The last two terms are literal primitives of
1.5/w^2 and 2/[w(w-.5)].

Set A=850. For q>=3, t>=850,
q(t+2)>=2556>2pi exp(6), so the original BMOR sections 6.1–6.2
analytic region covers all the needed heights. For q>=1000 and
t>=5/7, q(t+2)>=19000/7>2pi exp(6); the existing dual Abel
bound therefore uses only the analytic region as well. On that
region the actual two BMOR Cor.1.2 envelopes follow from its
analytic Theorem1.1 inequality and the previously recovered log
tangent calculation, without its section 6.3 census. The upper
envelope A_b,k(t)=t/pi*(log t+K-1)+b*(Q+log t)+k.
For 3<=q<1000, use LOW if U<=850 and HYBRID otherwise,
using (b,k)=(.298,4.358) above A. The evaluated hybrid budget is

  H=c B(Q,1)+I(Q,A)
    +[(log U)^2/2+K log U+K-1]/pi-b/U
    -[(log A)^2/2+(K-1)log A]/pi
    +[b(Q+log A+1)+k]/A.

Both budgets and original J are affine in Q; test endpoints
Q=1,7 covering this entire small-conductor interval. U<=850
implies L<12 and U>=850 implies L>11. Cover [log2,12] for LOW
and [11,32] for HYBRID, including overlap. For L>=32 use
log U<=.577L+.001 (monotone exponentially small positive
correction), K+log U>0, and drop -b/U. After shifting L=32+v,
the target minus this upper budget has all three coefficients
strictly positive at each Q endpoint.

For q>=1000 use existing exact central_outer_identity at 5/7
and original dual unshifted BMOR receiver. Use b=.298,k=4.358
on Q in [6,49], endpoints 6,49, and b=.247,k=6.894 on
Q>=49, endpoint49 and a positive slope in Q. Its slope
derivative in L is >=.184-.577/pi>0; slope at log2 positive.
Test compact L through 32 and the same shifted polynomial tail.
No low-ell census or zero-free claim from BMOR 6.3 is invoked.

All regimes give strictly

  sum_(|gamma|<=U) m f(|gamma|) <
  J=L^2/(6pi)+(.184Q-.337)L+1.693Q+11.946.

Multiply by sqrt(x) using original critical_line_power_norm
and triangle inequality. This is the ORIGINAL EP Lemma30 target,
for every real x>=2 and primitive nonprincipal conductor q>=3
under GRH and the original analytically justified high-ell
count. It removes the small BMOR census dependency from this
Lemma30 route. Prior reflected Laurent and signed-band contour
proofs had already removed BMOR from Lemma17 and Theorem29.
Consequently no BMOR section6.3 finite census is on the new
nonprincipal EP3 proof path. This does NOT remove the high-ell
BMOR analytical proof itself, its gamma/Stirling/Backlund/Jensen
welds, the principal Schoenfeld theorem, or any original GRH
hypothesis. Keep the old full BMOR path for independent checks.

Executed final scripts/check_grh_ep_census_free_height.py
84944a66, blob a9b87aaa0afb0e08c948876e8e8b50e8404e8d28:
timeout90 python, mpmath.iv 40 dps, exact SymPy kernel identities,
directed full-cell comparison, not sampling.
PASS hybrid_compact_cells=24 max_depth=4 min_margin=.395345644
tail_coefficients=6; exact reflected kernel and integral identity.
PASS high_conductor_cells=60 max_depth=13 min_margin=.0032662789
tail_coefficients=9 positive_slope=1.
Both Q endpoints of hybrid tail constant margins >7.9 and >11.95;
shifted leading coefficient >.00006435; linear coefficients
>.00482 and >.00683. Full high-conductor scalar replay executed
again here. The trusted interval implementation is not a
kernel-certified transcendental enclosure backend.

## 4. Unified finite all-character assembly (reverse from EP3)

Original EP3 proof pp37–40 charges principal missing factors
separately and uses a q=6 case for nonprincipal characters.
The actual original primitive_difference_le_scalar already
bounds every character, including principal, by

  ||psi(chi*)-psi(chi)|| <= Q L/log2.

Average this uniform correction exactly once over all phi(q)
characters. The principal primitive conductor is one and
primitivePsi_conductor_one identifies the actual Chebyshev psi.
For nonprincipal primitive half-jump use the actual explicit
formula (39), previous Theorem29 direct contour budget H29
and new Lemma30 budget sqrt(x)J. Original reflected Laurent
bound |b_a|<=2log(conductor)+7+a <=2Q+8 covers BOTH parities;
original even/odd trivial tails are <=1. The even origin
log term averages to <=L/2, since at most phi(q)/2 original
characters are even nonprincipal, and primitive induction
preserves parity. Never deduplicate primitive characters.
The half-jump conversion adds <=L/2. The principal error
P= sqrt(x)L^2/(8pi)+2.6; small patch is independently
verified below, principal analytic Schoenfeld still a source
obligation. Thus on the original finite character sum,

  |psi(x;q,a)-x/phi(q)|
    <= P/phi(q)+H29+sqrt(x)J+2Q+9+(Q/log2+1)L.

Using strict bounds upstream gives the original strict EP3
target; the final numerical coefficient comparisons below also
have strict slack. Since phi(q)>=2 and Q>1,

  (Q/log2+1)L <= (2.015 Q+.5)L

because 1/log2+.5<2.015. No separate q6 lemma or extra
principal missing term, and no separate odd Laurent census.
P/phi contributes constant <=1.3, so the pre-decay constant
is <=2Q+10.3, rather than the prior larger pre-odd budget.

The H29/J leading and positive coefficients combine exactly
as in EP pp38–39 and the recovered GRHEPScalarExact. Six
positive coefficient comparisons are independently reverified.
Use original log-power constants, v=2^(-.077)<=.94802697,
z=log(4.778)<=1.56402205, and x>=2. The remaining constant
and log-q term are at most

  [2+(8.4*.077+1.255)*v] Q
     +10.3+13.962*4.778+8.4*.077*4.778+(8.4*z+8.510)*v
  < 3.81 Q+101.

Thus the ordinary reconstructed EP3 proof yields all original
positive coefficients and a stronger uniform R. It is strictly
less than all three published R1 branches: Q<13 when q<400000;
otherwise Q>12, so the quadratic terms of the second and third
branches dominate .131Q and their constants exceed 101.
For the last branch log Q>0. This strengthens the previous
ordinary uniformR=4.179Q+108.563, which already sufficed for
the independent EP1 Abel route. The original native published
EP3 scheduler remains unchanged, so it does not silently
claim the new stronger proof is already formally admitted.

GRHEPUniformCharacterAssemblyExact.lean 80bbafe9 writes the
actual finite all-character composition, even parity charge,
combined log charge and uniform remainder comparison using
the original finite owners. Its primitive half-jump estimate
and principal theorem remain the actual analytic upstream
inputs; no analytic proof is imported by a new axiom.
Source-written and unelaborated.

Principal patch exact: for each integer n=1..74 enumerate
the original prime powers and use the existing rational log
enclosure. Bound sqrt(n) below by integer sqrt of n*2^128
divided by 2^64 and pi above by Machin alternating interval.
Verify |psi(n)-n|<sqrt(n)log(n)^2/(8pi)+1.6. For real 2<=x<=74
use psi(x)=psi(floor x), difference <1 and monotonicity of
sqrt(x)log(x)^2 on x>=1; gives +2.6. For x>73.2 use actual
Schoenfeld theorem under RH. In the overlap there is no gap.
This is finite scalar replay, not a proof of Schoenfeld.

Executed scripts/check_grh_ep_uniform_assembly.py a47e6074,
blob 37f10ee1e18fad944f002301ecd6686d5c73eba6,
timeout90 python with PYTHONPATH=scripts/reference (existing
grh_ep_interval.py exact blob 8785d4fa):
PASS principal_integers=74, minimum margin .00723708304946;
PASS scalar_coefficients=6 missing_mass_budget=1
uniform_R=3.81Q+101 original_R1_regions=3.
Exact R coefficients 1901478845773/500000000000 and
503117653146636917/5000000000000000. Only Fraction/integer
arithmetic, Machin pi and positive Taylor exp with proven
remainder bounds from original owner. Both new executed
source blob hashes match committed Git blobs.

## 5. Exact surviving cut

A. Original nonprincipal analytical source: actual completed
order/divisor/paired reflection, right-line zeta cap infinite
transport, digamma real/complex series and reflection, finite
Perron kernel and rectangle residue theorem; all ordinary
arguments recovered, source integration/elaboration still open.
Variable-width kernel and finite integral newly written; exact
Stieltjes kernel integration and cutoff composite need formal
transport of the ordinary proof above. This is narrower than
admitting a new global count.

B. High-ell BMOR only: original phase lift/first hits, actual
Jensen identity with multiplicities, Backlund reflected
crossings, weighted Rademacher strip and Gamma ratio,
shifted Stirling remainder, parameter domains and directed
scalar enclosures. Existing middle/large scalar certificates
retained. REMOVE original section6.3 finite zero census from
this EP proof route; do not claim full BMOR theorem including
small ell. Principal Schoenfeld analytic theorem source still
needed separately; exact finite patch now paid numerically.

C. Actual EP3 finite assembly: above source proof, original
character projection, primitive induction and half-jump
already present; attach actual Theorem29/Lemma30 to original
explicit formula and all-character theorem, then formal scalar
transport. Integer endpoints suffice for direct native
weighted interval acquisition; real cutoffs and Abel/li
normalization for full published EP1 remain separate.

D. Native P0: previous deterministic u64 and wide Pocklington,
DPR1/DPJ1, selected graph, convolution, joint root, CRT and
portfolio cores executed. Latest full modified C/GMP/V3 adapter
still unbuilt, not covered by old earlier CT-only or scalar
convolution receipts. Scope-specific compile/legacy regressions
and fresh direct EP3-to-native/wide replay, stable semantic
wire/field/kernel provenance, actual journal shared factor
dedup/compaction/repair, bounded cost including compilation
and retained resources, matched benchmark/GPU as applicable.
No new native acceptance in this analytical tranche.

E. Toolchain: actual compatible Mathlib/PNT+/zeta23 package and
Lean/Agda kernel runs, native refinement and rational enclosures
remain. Connector exact source accessible; direct raw URL and
local git DNS fail. No Lean/Lake/Agda executables on PATH.
No CI, merge, external deployment or unconditional GRH claim.
DASHI arithmetic only.
