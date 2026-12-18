# EP3 terminal interval coverage and finite cutoff weld

Johl Brown / DASHI. Parent 025f9e1e. Classical Euclidean division,
Mathlib Nat.ModEq, finite prime-power fibres, finite arctangent
integrals. Ernvall-Hytönen–Palojärvi original Theorem 3
(arXiv:2003.01925v4), BMOR, Mathlib, PNT+, zeta23, and original
DASHI arithmetic owners retained. No new RH/GRH assertion.

## 1. Source-level defect and exact arithmetic closure

The old journal source imports both the weighted EP3 and unweighted
EP1 error functions in open namespaces. Explicitly qualify the
original EP1 error in GRHJournalReceiptExact (e629229d), and the
actual weighted EP3 error in GRHEPWeightedIntervalExact (6ca68f53).
The two errors are not interchangeable. The original publicCount
owner is GRHNativePublicCountExact in namespace
Dashi.GRHDirichletWeightedPrimeExact, unchanged.

Recover exact first/next from actual first64 and next64 in
grh_progression_u64.c, blob 7b0a9e8d. Same candidate geometry
for wide restart scope. For q>0, s=max(2,lo+1), r=s mod q,
a0=a mod q, choose delta=a0-r if a0>=r else q-(r-a0).
Then 0<=delta<q and f=s+delta has residue a0. If p<f is
another candidate, p>=s (primality gives p>=2), p and f
have equal residue. By Nat.ModEq.dvd' q divides f-p and
f-p>0, so q<=f-p<q, contradiction. Likewise consecutive
same-residue candidates cur and cur+q have no intervening
selected integer. A terminal hi<next has no selected prime
after the verified prefix. This also covers an empty interval
before f. For fixed-width arithmetic, original first64 checks
lo==hi before lo+1, checks s<=hi, then delta<=hi-s before
addition; next64 checks q<=hi-n before addition. Thus no wrap
is needed for the natural correspondence. Byte/ABI refinement
and finite-range primality theorem still separate.

GRHJournalEuclideanExact.lean caf0ca31 writes the actual
NoHit discharge, first and next prefix construction and empty/
nonempty exhaustion using the original Prefix and count
theorems. No supplied gap hypothesis on these paths. Source
unelaborated.

## 2. Exact local prime-power budget

Use the original properSupport a x and residual a x. For l<=h
the former is nested. Subtract the sums by Finset.sum_sdiff,
giving the actual proper power support in (l,h]. For each
member n recover original minFac p and unique k=Nat.log p n
from proper_owner, n=p^k, k>=2, p prime. Since 2^k<=p^k<=h,
k<=Nat.log 2 h. At a fixed k, the minFac map is injective:
equal p implies equal p^k. For exact integer root brackets

  r_l^k<=l<(r_l+1)^k, r_h^k<=h<(r_h+1)^k,

monotone integer powers give
  l<p^k<=h iff r_l<p<=r_h.

Thus the exponent fibre has cardinality <=r_h-r_l. Its
actual von Mangoldt weight is log p<=log h/k. Sum over the
original finite exponent partition:

  residual(a,h)-residual(a,l)
    <= log h * sum_{k=2..Nat.log 2 h} (r_h(k)-r_l(k))/k.

This discharges the old hR residual premise in the EP3
weighted interval receiver from finite checked root brackets.
The proof does not need primality testing of every integer
base in the bound. It retains nonunit residues as well;
the conditional EP3 estimate itself is restricted to units.
GRHEPLocalPowerBudgetExact.lean 79fc599e, fixed literal minFac
rewrite 65b21954, writes exact original support, exponent
fibres and endpoint count proof. Formal root bracket
implementation/cast and directed rational transport and
Lean elaboration still outstanding.

## 3. Native exact-checkout handoff

Reconstructed all seven original sources from connector text
in a local directory and compared with git hash-object:
grh_modsqrt_u64.c df21ab7a0080ba69c5c8485dd4526acca2597eff
grh_miller_u64.c 4752151d65b236ee8799af983dc1a35f79093ecc
grh_progression_u64.c 7b0a9e8da1913da7fac3428994a85b6c84283748
grh_ep_native_handoff.c acd6ffe18281dee00f8938017f0115526fc9885f
grh_ep_interval.py 8785d4fade6c7038c3af224a4783b88edb41a78a
grh_ep_weighted_interval.py 25d4da4a63c40fbde2b99c0acb3185afad46f8f7
check_grh_ep_native_handoff.py b334ff3904005e11aaf4edaf1e73321847c55789.

Commands in that directory:
gcc -std=c11 -O2 -Wall -Wextra -Werror -DDASHI_PROGRESSION_TEST grh_progression_u64.c -lgmp -o progression
gcc -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all -DDASHI_PROGRESSION_TEST grh_progression_u64.c -lgmp -o progression-ubsan
timeout 90 ./progression
timeout 90 ./progression-ubsan
Both PASS sieve=200001 primes=17984 products=4678910 wide=12 intervals=8320 pages=4608 decisions=13248 baseline=430560 rejected_mutations=23040 edge_controls=8.

gcc -std=c11 -O2 -Wall -Wextra -Werror grh_ep_native_handoff.c -lgmp -o handoff
gcc -std=c11 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all grh_ep_native_handoff.c -lgmp -o handoff-ubsan
timeout 90 python check_grh_ep_weighted_handoff.py ./handoff
timeout 90 python check_grh_ep_weighted_handoff.py ./handoff-ubsan
Both PASS EP3_handoffs=7 native_primes=21 native_decisions=149 root_brackets=448 residue_power_fibres=23232 controls=47.
New exact executed test 228a4aa8, blob
477a04fa65646407d082c9dc693870714bfac2bd, hash matched.
The original independent process verifier uses SymPy isprime
on all returned prime and covered candidate labels, compares
checked candidate prefix with the independently calculated
first and step. The fixed-width positive authority remains
the original seven-base finite-range theorem and GMP replay,
not EP. The test exercises zero/one candidate budgets,
receipt mutations, exact endpoint root brackets, local powers
in all residue classes q<=32, and UINT64_MAX exhaustion.
Seven schedules find three primes each; not full interval
enumeration, not time-performance evidence.
Wide EP3-to-DPR1/DPJ1 handoff and latest full joint V3 build
not executed in this tranche.

## 4. Finite analytic cutoff rather than improper substitution

Recover Mathlib integral_inv_sq_add_sq, integral_one_div_one_add_sq,
Real.arctan_inv_of_pos and pi bounds. These were inspected in
Mathlib API docs; compatibility with the repository's pinned
version still requires actual elaboration. Original prior
ordinary Stieltjes proof remains valid, but no improper
substitution is necessary for this consumer.

For y>=0 define f(y)=1/sqrt(1/4+y²), K_w(y)=2w/(w²+y²),
I_B(y)=int_1^B dw/(w²+y²), B>=1. The finite antiderivative
and arctan reciprocal identity give for y>0:

 I_B(y) = [atan(y)-atan(y/B)]/y.
 atan(y)/y <= I_B(y)+1/B.

The latter uses atan(t)<=t for t>=0, obtained by integrating
1/(1+t²)<=1 from 0 to t. The same integrand gives the lower
bound atan(t)>=t/(1+t²). For y=0, I_B(0)=1-1/B.

For 0<=y<=1, f(y)<=2/(1+y²) by squaring
(1+y²)^2<=4(1/4+y²); and 2/pi>=.58, so
 f(y)<=.71 K_1(y)+(2/pi)*(I_B(y)+1/B).
For y>=1, f(y)<=1/y and atan y>=pi/2-1/y by reciprocal
identity. Since 2/pi<=.71 and 1+y²<=2y²,
 (2/pi)/y² <= .71 K_1(y).
Hence the same pointwise finite bound holds. This includes
y=0 directly with no limit at zero. The original constant
.71 is unchanged, so all earlier scalar height certificates
remain valid; they are not newly rerun in this tranche.

At low cutoff B with y<=B, K_B(y)>=1/B and 2/pi<=2/3:
 f(y)<=.71 K_1(y)+(2/pi)I_B(y)+(2/3)K_B(y).
For B<=U and y arbitrary, if y<=B charge tail <=1/B;
if y>B use f(y)<=1/y and positivity of the other terms.
Thus
 f(y)<=.71 K_1(y)+(2/pi)I_B(y)+1/max(B,y).
Multiply by actual multiplicity and sum over a finite subset
of original actual carrier. Integral of finite sum commutes;
K_w/w=2/(w²+y²). The positive sum over any subset is at most
the actual widthMass. The last clipped term is exactly
N_S(U)/U+int_B^U N_S(t)/t² by existing clipped_inverse_identity.
For full closed-height subset this recovers precisely the
prior census-free low/hybrid budgets (the count above cutoff
still requires high-region BMOR). No infinite integral of
an infinite zero series is required.

GRHEPFiniteCutoffKernelExact.lean c8cd1a2c, refined 13571edc,
writes finite arctan bounds, pointwise finite kernel.
GRHEPFiniteWidthSpectralExact.lean 01264865 writes actual
finite Carrier sum, mass integral and clipped Abel composition.
Both are source-written, unelaborated; remaining actual
closed carrier reindex, right-line/digamma mass cap,
primitive spectral norm transport, high-ell BMOR analytical
source, finite Perron/contour, principal analytical
Schoenfeld and final scalar formal transport unchanged.
No kernel tools locally, no CI or merge. DASHI only.
