# Paper 9: base-10 normality geometry (2026-11-30)

Independent research lane N; do not promote P0 exact pi or P1 CM acceptance.
Parent audited: PR #1546 eda9628d749baf0e00223445f3dc1ffa2eb0e3fc.
Master search: normality, digit frequency, WeylSum, equidistribution, discrepancy, Pickover; existing owners located but no pi decimal equidistribution theorem found. PR search found #1260 phase donors; not exhaustive across unindexed branches.

## Terminal and reverse solution

Let P_j=floor(10^j pi), x_n={10^n pi}, T(x)=10x mod 1, B=10^m.
The width-m observation is W_m(n)=P_(n+m) mod B=floor(B x_n).
C_m(w,N)=sum_{0<=n<N} [W_m(n)=w]. Keep leading zeros via m.
D_m(w,N)=B*C_m(w,N)-N (signed integer, not Nat truncated subtraction).
Normal iff D_m(w,N)/N -> 0 for every m,w. Equivalently empirical
measures converge to Haar, equivalently Weyl sums S_h(N)/N -> 0 for
all nonzero integer h, S_h(N)=sum exp(2*pi*i*h*10^n*pi).

N0 source: reuse BishopChudnovskyAdaptiveDyadicWindowExact,
CM163BishopHecke41AdaptiveGMPAcceptanceExact and RawWindowFloorTransportExact.
Native CertifiedPrefixes requires actual original sameReal-bound Bucket
at every n; no assumed inhabitant. New module consumes this type,
computes width-indexed observations and discrepancy using existing
FiniteProjectedKernelDiscrepancyExact.natAbsDiff, proves countEnd and
windowFlow universally, and gives reciprocal-integer epsilon endpoint.
Remaining: total bucket production (irrationality/non-boundary plus
cofinal enclosures), native proof of floor uniqueness, window formula and
adjacent decimal consistency. Finite receipts must not become an oracle axiom.

N1 finite geometry: for child count A(w,d)=C_(m+1)(wd,N),
sum_d A(w,d)=C_m(w,N); sum_d A(d,w)=C_m(w,N) shifted one time.
Outgoing minus incoming is the signed boundary
[W_m(0)=w]-[W_m(N)=w]. Retain both endpoints and all edge counts.
D_(m+1)(wd,N)=D_m(w,N)+B*(10*A(w,d)-C_m(w,N)).
This identity gives a two-way all-level equivalence: normality iff each
local child residual (10*A-C_parent)/N -> 0 for every fixed depth and
child (base m=0 has D=0). Fixed-depth induction, not uniformity in m.
Finite Python diagnostic checks these identities, Machin rational
interval buckets, leading zeros, and periodic de Bruijn controls.
Native marginal and signed refinement proof bodies still to be written;
do not equate finite diagnostics with their kernel acceptance.

N2 spectral weld: Fourier character on cylinder w approximates the
actual character with uniform error <= 2*pi*abs(h)/10^m. Discrepancy
and Fourier cancellation equivalent by Weyl criterion / trigonometric
approximation of intervals, with boundary bands retained. Existing
phase donors: PR #1260 and Paper9 signed phase/Hecke charts;
CoarseFineRelativeFibreExact, ConsumerIndexedResidualRefinementExact,
FRACDASHCompilerCorrectionExact. Need actual decimal circle action,
not a dimension or cardinality match. S_(10h)-S_h=e(h*10^N*pi)-e(h*pi);
thus it suffices to control h not divisible by 10 (NOT just gcd(h,10)=1).
Van der Corput correlations are S_(h*(10^r-1)) times endpoint corrections:
a candidate reduction, not independent cancellation.

N3 true missing endpoint: prove pi-specific signed cancellation (N1
child residual or N2 primitive mode), or show all subsequential orbit
measures are Haar by a pi-specific theorem. Invariance alone insufficient:
periodic de Bruijn cycles satisfy exact lower-depth uniformity and
stationary flow, fail next-depth normality. Irrationality, transcendence,
finite exact computation, CM right inverse and generic almost-everywhere
normality do not select pi. CM incidence saturation only reconstructs a
finite lattice, no map to decimal iterates or Haar selector established.
No implication from BBP base 16 to base 10 (multiplicatively independent).

N4 reverse acceptance: attach native N0/N1 to existing P0 receipt emitter,
prove N1/N2 equivalences, then accept N3 with explicit asymptotic bounds.
Check native kernel locally, no CI. Keep P0/P1 independent; no claim of
normality, proof of simple normality, or performance improvement.

Attribution: classical Borel normality, Weyl criterion, de Bruijn graph,
Machin identity/alternating series, Bailey-Crandall conditional BBP
dynamics (https://mathworld.wolfram.com/NormalNumber.html);
DASHI original native prefix and discrepancy owners, existing JMD/DASHI
coarse/fine and phase donors. No novelty claim for classical identities.


## Executed finite acceptance and native marginal continuation

At 8a3c1d2575e424cb7d004a6eddd52bf9a557fddd, fetched diagnostic
Git blob 2b332f926d124ae2f6a9692dd05897fff712014d was reconstructed locally,
verified with git hash-object, and executed under timeout 90 seconds.
7741 finite cases PASS (exhaustive binary-alphabet strings of lengths
2..8 embedded in decimal, exact 120-digit Machin interval, three
decimal de Bruijn periodic controls of depths 1..3).
No external decimal oracle, no floating-point arithmetic, no CI.
Agda and Lean executables absent.

Native follow-on: sumZero/sumCong/sumPlus/sumSwap; general finite marginal
exchange; outgoing/incoming cylinder marginals from explicit pointwise
partition witnesses; signed edgeFlow; group-completion refinementBalance
and its actual decimal-count instantiation. Source-written, kernel
pending. Remaining N1 algebra weld is precisely OutPartition and
InPartition from strict adjacent floor consistency, plus the all-depth
asymptotic induction in a native limit owner. Neither partition witness
is an assumption about pi's digit frequencies. Native signed refinement
identity is unconditional for counts. The diagnostic is not the native
proof or proof of N3. PR #1546 still mergeable on refreshed metadata.
