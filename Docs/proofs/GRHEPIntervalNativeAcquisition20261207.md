# EP interval scheduling and original native receipt handoff

Johl Brown / DASHI integration. Original mathematical authority:
Anne-Maria Ernvall-Hytönen and Neea Palojärvi, Explicit bound for
the number of primes in arithmetic progressions assuming the
generalized Riemann hypothesis, Math. Comp. 91 (2022), 1317–1365,
DOI 10.1090/MCOM/3691, arXiv:2003.01925v4, p.2 Theorem 1.
Rechecked actual original v4 page 2, including signed constant,
logarithmic integral normalization and domains:
https://arxiv.org/pdf/2003.01925
Classical logarithmic series, Machin identity, Riemann sums,
integer root bounds and Miller–Rabin/Sinclair/GMP authorities
retained. No new primality or GRH theorem.

## 1. Endpoint difference and exact count margin

Let q>=3, gcd(a,q)=1, q<=lo<hi, integer endpoints. Let
P(x)=the literal native publicCount q a x, and E(q,x) be the
seven positive terms and signed constant of published EP Theorem 1.
Conditional on its full GRH hypothesis, |P(x)-li(x)/phi(q)|<E(q,x).
Thus

  P(hi)-P(lo) >
  (li(hi)-li(lo))/phi(q)-E(q,lo)-E(q,hi).

This uses strict endpoint errors with opposite signs. The
logarithmic integral constant cancels; the increment is the
ordinary integral of 1/log(t) from lo to hi. For an integer
partition lo=t_0<=...<=t_s=hi, with duplicate points omitted,
1/log(t) decreases throughout, so a lower bound is
  M=sum_j (t_j-t_(j-1))/(phi(q)*log(t_j)).
Given directed upper log enclosures and phiUpper>=phi(q),
each denominator may be replaced by its upper bound to
produce a rational lower main term. Let Ulo,Uhi bound
the two endpoint errors above. Then
  m=Mlower-Ulo-Uhi < P(hi)-P(lo).
Since the latter is a nonnegative integer, the conditional
lower count is max(0,floor(m)+1), not the nearest integer.
A nonnegative m already implies a positive count. The original
publicCount_interval_iff converts positive difference to actual
prime existence in (lo,hi]. The proof is conditional on the
published theorem; not a new admission of its proof or GRH.

For exact endpoint upper error, normalize natural logarithms
as x=2^k y, 1<=y<2 and z=(y-1)/(y+1)<=1/3. With N=32,
  log y=2 sum_(j>=0) z^(2j+1)/(2j+1).
The finite sum is a lower bound; its positive remainder is
at most 2*z^(2N+1)/((2N+1)*(1-z^2)). Use the same formula
at z=1/3 for log 2; add k times the appropriate endpoint.
Round only outward to dyadic denominator 2^64. For log log x
use log of the upper log enclosure; domain x>=3 implies
positive log-log. Exact upper square/fourth roots are the
ceiling integer roots of x*S^2 or x*S^4 divided by S=2^64.
Machin pi=16 atan(1/5)-4 atan(1/239) and the alternating
series prove pi>3141592653589793/10^15 with 16 terms.
All terms of E have nonnegative coefficients and factors
on the admitted domain except the final exact -237.934;
positive log factors, roots and Q=log q use upper endpoints,
denominator log powers and pi use lower endpoints.
For q<=4096 the actual totient is computed by finite gcd
count, otherwise use 2<=phi(q)<=q (distinct units +/-1).
The main term uses phiUpper, reciprocal error coefficient
uses phiLower. Exact rational arithmetic retains all signs.

The bounded endpoint scheduler doubles span from q subject
to cap and attempt count, without assuming numerical margin
monotonicity or that it selects the minimal adequate endpoint.
Inputs capped at 4096 bits and at most 32 partition pieces,
64 attempts. These are logical limits, not a general elapsed
time bound. Replay compares independently supplied q, a
normalized modulo q, lo, hi and recomputes exact bound/count.
The source identifier is a provenance tag, not an analytic
proof token. The Python dataclass interface expects typed
local inputs; not an untrusted byte parser.

## 2. Native existence / multiplicity consumer

A replayed conditional schedule passes only original strict
query q,a,lo,hi, actual consumer target and finite candidate
budget to grh_ep_native_handoff.c. That receiver directly
includes original grh_progression_u64.c and begins a fresh
verified prefix. It never accepts a claimed analytic count,
prior cursor, or certificate flag. Each page is produced
and independently replayed through original GMP arithmetic;
each emitted prime is also checked with the original
dashi_progression_exists. Page size bounded by 64, remaining
target and remaining candidate budget. Stop at actual target,
exhaustion or budget. FOUND denotes actual verified primes,
INCOMPLETE denotes live unclosed search, EXHAUSTED denotes
complete verified coverage with insufficient target. Exact
total count is available only when complete; the output count
for a live prefix is not a total interval count. CLI emits
verified values, not a serialized prime proof transcript.
The native consumer is unconditional with respect to GRH,
using the established seven-base finite-range primality theorem
for uint64 (not kernel-certified here). The handoff does not
yet support endpoints outside uint64; it refuses them, and
wide Pocklington/DPR1 remains a separate existing lane.

## 3. Actual execution and proof source

Parent b91e27ca. New Python scheduler
scripts/reference/grh_ep_interval.py 2a7de805,
blob 8785d4fade6c7038c3af224a4783b88edb41a78a,
local timeout90 PASS log=8 endpoint=18 schedules=5
receipt_mutations=25 domain_refusals=4 exhausted=1.
The 18 endpoint and eight log tests compare with independent
mpmath high-precision evaluation (diagnostic, not the rational
proof premise). Square/fourth roots checked by integer powers.
Exact prime count independently enumerated for the q=3 fixture
only; other schedules check existence, not full conditional
count bounds by enumeration. Five actual scope-bound schedules
including q=4097 conservative totient; wrong residue scope
with valid alternate certificate rejected.

Native dependencies reconstructed in full from exact connector
source and git hash-object matched:
grh_modsqrt_u64.c df21ab7a0080ba69c5c8485dd4526acca2597eff,
grh_miller_u64.c 4752151d65b236ee8799af983dc1a35f79093ecc,
grh_progression_u64.c 7b0a9e8da1913da7fac3428994a85b6c84283748.
New scripts/reference/grh_ep_native_handoff.c 79e39570,
blob acd6ffe18281dee00f8938017f0115526fc9885f;
scripts/reference/check_grh_ep_native_handoff.py 7283edb9,
blob b334ff3904005e11aaf4edaf1e73321847c55789.
Both exact local and Git readback matched.
From repository root:
    cc -std=c11 -O2 -Wall -Wextra -Werror scripts/reference/grh_ep_native_handoff.c -lgmp -o /tmp/ep-handoff
    timeout 90 python scripts/reference/check_grh_ep_native_handoff.py /tmp/ep-handoff
Repeat with -O1 -g -fsanitize=undefined -fno-sanitize-recover=all.
Both runs PASS handoffs=5 native_primes=15 native_decisions=94 controls=11.
All 15 native prime values and every checked prefix candidate
compared against independent SymPy isprime. Five zero-budget
runs remain incomplete, exact prime-power-only interval
(q=8,a=1,(0,9]) is exhausted with zero primes, invalid modulus,
reversed interval, zero target, excessive candidate budget and
uint64 overflow refused. Conditional lower counts do not
become exact results or justify skipping candidates.

Actual original publicCount owner recovered from
GRHNativePublicCountExact.lean 695a7aa2; original
GRHEPProgressionReceiverExact.lean bf5f9fe6 and previous
uniform Laurent proof bbd3b422 inspected. New
GRHEPIntervalAcquisitionExact.lean 979f3b0e writes literal
EP formula, integer-endpoint source proposition, explicit
li-increment source proposition, endpoint lower, strict
real-to-natural lower and original interval witness
transport. Source-written, not elaborated. Numerical
enclosure-to-Lean and full analytic source admission open.

## 4. Actual centered-receipt integration acceptance

Standalone demand-first core rerun from hash-matched sources:
PASS coefficients=1858 sparse_compiled=6583 full_compiled=32747
incremental_paid=32747 separate_paid=39330 refusals=52,
optimized and UBSan.

Full original C++ wire and refactored operations files
reconstructed from connector text (direct raw download
unavailable), git hash-object exact:
modular_hyperfabric_wire.cpp 0405ce5aef8b52ac76137a5d1a156cced7dc231a,
modular_hyperfabric_operations.cpp 822a6f75d265e7aa4bdcf8f9df14a1eae172e3bd.
G++ -std=c++20 -O2 -Wall -Wextra -Werror and independently
-O1 -g -Wall -Wextra -Werror -fsanitize=undefined
-fno-sanitize-recover=all, timeout90 both:
PASS 85882 checks; 720 polynomial fixtures, 180 rectangular
module fixtures; v2 cache and refusal controls.
New fracdash-impl/native/check_hyperfabric_paid_receipts.cpp
659a970a, blob ebe78157db7fbee89121e6957d01c4a4ed8faf78,
actual local/readback match. Includes complete original
operations.cpp and demand header (a14d1805). Same two
G++ flag sets, timeout90 each:
PASS signed_receipts=14600 new_cells=13200 repeat_batches=800 refusals=400.
Five moduli 5/7/9/257/461168601842738790401, 40 graphs per
modulus, append-only graph growth, duplicate/overlapping roots,
actual centered residue AND carry parity against full evaluator,
fresh atom then staged late retained-bit budget refusal,
unchanged paid size/bit charges, retry, invalid root and final
full table bit parity. The test uses the original arithmetic
owner and actual paid core, but not the entire dynamic
V3/Pocklington/C ABI adapter. Full dynamic integration build
still outstanding. No new wall-clock or GPU claims.

Remaining P0: admit actual EP analytical theorem source and
Li/transcendental enclosure formal correspondence; full native
dynamic V3/GMP integration acceptance; Rader/Bluestein root
admission and lowering; durable incremental replay, wide EP
handoff, matched benchmark and full kernel acceptance. No
Lean/Agda executable on PATH, no CI, merge or deployment.
