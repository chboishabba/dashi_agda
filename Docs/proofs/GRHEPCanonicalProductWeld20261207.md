# Canonical product differentiation and the original EP contour weld

Parent 7296e0abcfaa3aa92258b0480ca06a635807d105. Reuse, not a replacement zero or prime carrier.
Attribution: classical Hadamard; Alpöge–Furman / Anthropic zeta23 (Apache-2.0),
Mathlib and PNT+ contributors; EP (Ernvall-Hytönen–Palojärvi, arXiv:2003.01925);
BMOR (Bennett–Martin–O'Bryant–Rechnitzer, arXiv:2005.02989).
DASHI owns the following composition, not the imported theorems.

## Actual existing convergence owners

Lean main Imported/reference/zeta23/Zeta23/WeilEF/ZeroSummability.lean
blob 7b5e1595f7828376f08754258199dc4ab042d175: zero_sum_inv_sq_gen,
summable_weight, key, key_lt, le_key_add_one. FullLineChi.lean blob
b7bb191530c723adbf736cc86475dfc886f394ad supplies the exact primitive
localCountChi -> LZeros_N -> general summability specialization pattern.
ThmE/Statement.lean blob 1aaec6accad36bad8fb204a4b974a58524d3bc98:
IsNontrivialZeroL, zeroMultL, zerosInL, NcountL. The window is (a,b],
not a closed interval. The existing GRHSharpCutoffInfiniteExact and
GRHSharpCutoffRadixShellExact also supply finite-to-infinite norm and
arbitrary-radix scalar series budgets; no new shell engine is needed.

## 1. Same-carrier canonical product

Let Z=LZeros(LSeam_of hq hp) for a primitive nonprincipal character.
The existing general theorem supplies
  sum_Z m(r)/(1+|gammaOf(r)|^2) < infinity
using the ordinary local count (no GRH, no BMOR). For any fixed disk
|s|,|w|<=R, outside the finite ordinate window (-2R-2,2R+2],
put y=|Im r|>=2R+2. Both |s-r| and |w-r| are >=y/2,
and |w-s|<=2R. Since 0<Re r<1,
  1+|gammaOf(r)|^2 <= 1+y^2+1/4 <= 2y^2.
Thus
  |1/(s-r)-1/(w-r)| <= 16R/(1+|gammaOf(r)|^2).
Use w=0 to bound K(s,r)=1/(s-r)+1/r, retaining multiplicity.
The finite omitted window contributes only finitely many meromorphic
terms; at regular points of the completed function all are analytic.
The infinite tail converges normally on every compact disk, including
uniform absolute convergence of the paired kernel. GRHEPCanonicalKernelExact
provides source-written direct donor specialization, compact comparison,
canonical summability and cancellation of two tsum values. Lean's totalized
inverse at zeros is a series convention only, not a claim of regularity there.

For the genus-one product, E1(z)=(1-z)exp(z).
On |s/r|<=1/2 use the analytic branch
  log E1(s/r)=-sum_{k>=2}(s/r)^k/k,
  |log E1(s/r)| <= |s/r|^2,
  d/ds log E1(s/r)=1/(s-r)+1/r.
The first estimate follows from 1/k<=1/2 and the geometric series.
For sufficiently large |Im r|, |r|>=|Im r| and
1+|gammaOf(r)|^2<=2|Im r|^2, so the log tail is dominated by
2R^2*m(r)/(1+|gammaOf(r)|^2). Both the log tail and its derivative
converge uniformly on the disk. Finite initial products are retained,
including analytic multiplicity; on a zero-free neighborhood their
logarithmic derivative is the finite sum of the same K terms.
Consequently, from the *actual* genus-one product identity,
  Lambda'/Lambda(s)=B+sum_Z m(r) K(s,r).
If the upstream factorization enumerates repeated zeros, use its
divisor multiplicity equality (analytic order); absolute convergence
permits regrouping by fibers, and each fiber is finite of size m(r).
The nonzero exponential factor has linear exponent by order<=1 and
there is no monomial at zero because completedLSym(0) != 0.
At two regular points B cancels and the existing primitive_paired_tsum
gives exactly the paired identity needed by the Laurent and contour owners.
No GRH enters this identity. GRH is used only for subsequent critical-line
norm estimates. This is an ordinary proof of the differentiation and
regrouping step, conditional on the actual order-one product identity.
The version-matched product theorem application, divisor-equivalence
proof and normally convergent holomorphic differentiation in Lean remain.

## 2. Literal finite-height series interchange

Use neg_logDeriv_LFunction_eq from VerticalLineChi on c>1.
On s=c+it for |t|<=H, each n>=1 term of the original twisted von
Mangoldt series times x^s/s has absolute value bounded by
  (x^c/c) Lambda(n)/n^c <= (x^c/c) log(n)/n^c.
The majorant converges by e.g. log(n)<=C_epsilon n^epsilon,
epsilon=(c-1)/2, and the p-series exponent (c+1)/2>1.
The n=0 term is zero under the original LSeries convention.
The Weierstrass M-test therefore permits integration term by term on
the bounded segment with its complex line element i dt. This is the
literal EP kernel y^s/s, with y=x/n, not integrated Perron or smoothing.
Use the existing scalar Lemma27 ordinary proof and exact arithmetic
budget in GRHEPPerronContour20261207.md. The uniform bound on the
right vertical line is -zeta'/zeta(c) via the positive series, and
the EP numerical cap log x+gamma+.478/log x is still a distinct
quantitative donor (do not confuse it with the .570 cap at 2).

## 3. Avoid unnecessary global factorization for the conservative contour

The existing good_heights_chi already yields simultaneous +/-R in [j,j+1]
and a bound on 1/2<=Re s<=2. On 2<=Re s<=c use termwise domination by
the series at 2. For -1<=Re s<1/2 reflect to 1-s using the actual
completedLSym_one_sub with chi inverse. The same heights must be
selected for chi and chi inverse: use conjugation
L(s,chi inverse)=conj(L(conj(s),chi)), so simultaneous signed heights
for chi suffice. A direct Gamma reflection/recurrence bound on
the chosen strip supplies the archimedean remainder. For the far-left
horizontal and half-integer vertical edges the reflected right-line
series is bounded by its value at 2; digamma reflection
psi(z)=psi(1-z)-pi*cot(pi*z) shifts into the positive half-plane,
where the usual log growth applies. On fixed nonzero imaginary
height the cotangent is uniformly bounded; on the half-integer
left-edge sequence the real part of the Gamma argument is separated
from the integers by at least 1/4 for both parities. Thus there is no
pole avoidance assumption at the actual left edge. This gives the
ordinary conservative O(log(q(1+|s|))) far-left growth once the
standard right-half-plane digamma estimate is applied. The exact
numeric constants and formal reflection/arch transport are still
unpaid. The existing Laurent endpoint still needs the actual
canonical product or a separately proved equivalent identity.

## 4. Exact frontier, acceptance and nonclaims

- Generic product and reciprocal-square convergence: recovered owners.
- Same-carrier compact comparison/canonical summability/cancellation:
  source-written Lean; ordinary proof of normal product differentiation.
- Finite-height scalar kernel and interchange: ordinary proofs;
  actual Lean rectangle and integration specialization pending.
- Exact BMOR global count: no matching admitted theorem recovered by
  targeted default code searches. Existing BMORCorollarySource,
  bmorCorollary_to_count and primitive_bmorHeightBudget already perform
  the corrected closed-count transfer; preserve the 0.247 log(2*pi)
  allowance and 2-times allowance in the integrated budget.
- Sharp EP zeta cap, quantitative Gamma/reflection, original constants
  and final arithmetic assembly: not replaced by conservative bounds.
- Conductor one/principal case, imprimitive correction and native
  consumers remain separate. Conditional GRH consequences are not
  a proof of RH or GRH.
No Lean, Lake or Agda on local PATH, no CI, no merge. No kernel
receipt. Targeted search does not establish absence across all PRs.
