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


## 30 November — positional valuation / de Bruijn max-cut re-audit

Actual existing donors at parent 2ce7fdaad59ca60f60d53222e4296546a951f76f:
- DecimalResidueTowerExact: actual low-first address/residue inverse and
  reduction compatibility; TenAdicInverseLimitBridge: tower transport.
- DecimalCRTResolutionExact: tenPowerFactor, canonicalCRTForward,
  CRTStage and CoherentCRTSystem. No canonical coherent arithmetic
  CRT inhabitant found by exact symbol search; do not confuse cardinal codec.
- NatRadialTreeCodecExact / RadixValuationStageBridge; GodelArithmeticBase12StreamStepExact
  uses the actual stdlib quotient/remainder recovery; adapted to decimal.
- TekumPadicOrientationBoundaryExact: opposing projections, not equality.
- TriadicPAdicCylinderExact / CantorCylinderMassExact: compatible
  cylinder and reference mass, not empirical orbit mass.
- DNAProductionDeBruijn / DNADeBruijnWalks / DNADeBruijnCapacity:
  constraint-specific walks/concatenation; the capacity receipts are sockets.
- CollatzSyracuseAlignedBlockUniformityExact / FiniteUniformBijectionTransportExact:
  actual aligned residue uniformity, not a pi time-orbit sampling theorem.
- BishopRadixCellQuantisationExact: strict real cell certificate -> existing
  radial address. VpTrue still contains a postulated fuel adequacy; avoid
  importing it into this proof cone.

New BishopPiDecimalValuationDeBruijnExact: decimal quotient and remainder
recovery; actual Fin outSplit/inSplit and both inverse laws using existing
Decimal.Residue10 and stdlib remQuot/combine/cast; source/target readback;
transport reference unit mass through both charts; canonical arithmetic
2/5 residue readout and inverse consumer of the existing CRTStage;
joint signed mass identity and concrete counterexample with exact
2- and 5-marginals but biased joint distribution. Source-written only.
The same edge has outgoing chart (floor(e/10), e mod 10) and incoming
chart (floor(e/10^m), e mod 10^m). These are different projections.
Remaining native attachment: reflect actual adjacent certified floors
into bounded Fin edge and prove the numeric-to-Fin readback and pointwise
OutPartition/InPartition; instantiate all-depth arithmetic CRT inverse
with proof-bearing coprimality, inverse and projection coherence if useful.
No new p-adic valuation axioms or stochastic independence.

### Exact fixed-depth inverse of the uniform append defect

Let c be the empirical count vector on m-digit words, sum(c)=N. Let M
be the transpose of the ten-regular de Bruijn adjacency matrix: each
word contributes one to each of its ten possible successor words.
For every c, M^m c=N*1, because appending m digits forgets the initial word
and every terminal word has exactly one length-m append sequence.
Define r=10c-Mc, D=10^m c-N*1. Exact telescoping gives
D = sum_{j=0}^{m-1} 10^(m-1-j) M^j r.
Hence ||D||_1 <= m*10^(m-1)||r||_1 and conversely
||r||_1 <= (20/10^m)||D||_1 (M*1=10*1).
No mixing assumption: this is an exact finite nilpotence/reset identity.
It replaces an arbitrary spectral gap estimate by an explicit inverse on
the zero-mass subspace. For each fixed m, normality iff ||r||_1=o(N).
The defect is actual time-occupancy imbalance against the uniform append
operator, NOT the assertion that the actual pi walk takes uniform edges.
A native proof of M^m reset and telescoping remains to be attached.
The CRT joint defect has exact split
AB C(a,b)-N=(A C(a)-N)+A(B C(a,b)-C(a)).
Both separate prime marginal laws are insufficient (2x2 signed rectangle).

### Strongest arithmetic source route (not yet solved)

For fixed N,m, one certified prefix P_L=floor(10^L*pi) with L>=N+m-1
determines every earlier prefix by quotient by 10^(L-j); thus all
windows can be obtained from the same source integer and its positional
valuations. A rational lower/upper enclosure with matching final
floor gives exact finite shadow orbit; alternatively rational a/q gives
x_n=(a*10^n mod q)/q. Exact CRT and aligned-block uniformity transport
only applies if the ACTUAL orbit residues cover an adequate sample,
not all a priori residues. A fixed q with gcd(q,10)=1 gives a periodic
multiplicative orbit, not necessarily all residues. Taking q=q(N)
requires estimates uniform in q and N, not fixed-q limiting averages.
Next reverse-solve using Chudnovsky/Machin prefix denominator and signed
carry remainders; seek sublinear actual append defect, or a disjoint
near-complete residue-block decomposition with o(N) uncovered samples.
Both are pi-specific. No known theorem of that strength was recovered.
Modular symmetry, irrationality and p-adic expansion alone cannot imply
normality; any finite prefix extends to an irrational non-normal real
by appending a sparse nonperiodic tail. In particular, the real prefix
P_j is not a coherent 10-adic sequence under remainder reductions;
a digit reversal or separate positional quotient chart is required.

Diagnostic scripts/check_paper9_decimal_valuation_debruijn.js executed
as exact ECMAScript source in the connector runtime (BigInt, no CI):
{"crt":11110,"splits":11100,"coupling":4,"inverseChecks":48,"normalityProved":false}.
No Agda/Lean kernel execution claimed. N0/N1/N2/N3 boundaries preserved.
Classical attribution: positional arithmetic, CRT, de Bruijn graph,
finite Markov averaging/telescoping; reuse original DASHI and JMD
geometry as identified above. No claimed new classical theorem.


### Native de Bruijn reset continuation

BishopPiDecimalDeBruijnResetExact gives actual nested digit-vector
enumeration, incoming prepend sum, positional dropLast, append adjacency
transpose, pointwise step congruence, step/lift commutation, iteration
transport and the universal reset proof:
  iterate m c w = total m c
for every depth, word and Nat-valued mass. Proof is by depth induction,
not a bounded matrix fixture. Also source-written: scaled telescope
using existing Normal.flowBalance and reset (no subtraction of Nat mass).
Remaining native analytic/algebraic weld: establish linearity and
rewrite scaled telescope as the signed inverse applied to 10c-Mc;
transport Vec digit enumeration to existing Fin decimal edge codes
and actual certified-prefix counts; L1 estimate and fixed-depth
asymptotic equivalence. The independent exact JS inverse verifies
the formula but is not a kernel proof. N3 actual pi defect bound
is still open. No CI or kernel execution.


### 30 November — zero-retaining hyperfabric re-audit (supersedes any implied architecture defect)

No evidence that DASHI conflates quotient and remainder or discards zero.
Both are different projections of the same retained object. The earlier
warning is a consumer typing requirement, not a defect in the original
architecture. Master and parent 8f44adcfe4406a56008473f377e6327bee71b601
contain RHGRHIndexedZeroZetaPhaseResidualWeldExact,
RHGRHIndexedZeroZetaTransitionSquareExact, and
CoarseFineRelativeFibreExact (actual bodies inspected); master also owns
RHGRHIndexedZeroZetaResidualFluxExact and
Monster3BZeroZetaSquaredC3SeparationExact, ZeroValueFibreNontrivialityExact.
The original mode tag separates scalar zero, phase exponent zero=unity,
zeta and zetaSquared; observedZero, signed residual and index are independent.
PR #1291 head c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04 roadmap reports
H07FrameCarryingCubeExact all 12 arrows and 6 exact product-lift faces,
H07IntegerWindingExact signed reconstruction, and literal boundary nerve.
Use those owners, not a replacement hyperfabric. #1217/#1548/#1260/#1533
heads inspected; code search covers default branch only, PR file lists
and selected roadmaps are not exhaustive branch theorem scans.
Pickover base10/factorial prior art explicitly refutes descent of real
sine sign through a zero 10-adic quotient; its retained phase/fibre is
a donor, not the actual phase e^(2*pi*i*10^n*pi) or its Weyl cancellation.
TwinPrimeSignedFourierHistoryConsumerBidiExact transports any specified
shell readout through a lossless historical period code, but does not
establish signed analytic cancellation.

New BishopPiDecimalRetainedEdgeFrameExact instantiates existing
CoarseFineReopening on BOTH de Bruijn endpoint charts; lifts each with
the existing IndexedZeroPhaseFrame, reopens the actual same edge,
transports the entire frame through chart change, and consumes existing
SourceIndexedPhaseStep for the reflection square. No phase is assigned
to arbitrary decimal words; no inferred physical or analytic equivariance.
Exact independent JS product-chart checks: 44440 cases (depth 0..3,
all edge labels and four scalar/phase tags), reflection and nonzero flux
commute and retain frame. This is a finite independent check of the
product formulas, not execution of the Agda source or of the pi orbit.

Revised frontier: no new generic residual, zero, positional or graph
ontology; actual decimal floor family/adjacent floor coherence and
numeric-to-Fin/Vec equality still need native source attachment.
Existing reset proof is source-written; linear signed inverse and
L1 transport are mathematical identities with finite diagnostics,
not yet kernel accepted. Existing CRTStage can be consumed as-is;
coherent all-depth CRT inverse is OPTIONAL for the main de Bruijn route.
The actual asymptotic source defect remains unpaid: neither finite
C3 cancellation, retained history, nor a commuting chart proves that
the empirical decimal frequencies of pi satisfy sublinear deviation.
A disjoint near-uniform-block decomposition with o(N) leftover is a
sufficient construction, not asserted necessary without a precise
definition of admissible blocks. Main next step is the actual
Chudnovsky/Machin denominator/carry trajectory estimate, not another
reference mass or finite phase geometry. No CI, no kernel claim.


### 30 November — actual Chudnovsky numerator / denominator carry

Re-audit of the exact branch (parent 01cf45426641bd6a0ddd0ced0e909d52ec8b593d):
- BishopChudnovskyIndexedEdgeAlgebraExact.prefixPStep/QStep/TStep,
  sourceAdjacentCrossIdentity and sourceDeltaStep already identify literal
  signed P,Q,T edges. BishopChudnovskyPrefixSemanticsExact.rawSumStep and
  prefixSemantics attach actual rational source. No replacement series.
- BishopChudnovskyFactorialSourceExact.qFactorial, pFactorial,
  productFactorial and sumFactorial already identify actual factorial
  products, signs and denominator. BishopChudnovskyPositiveGapExact has
  weightedContraction (2^41) and positive denominator proofs.
- BishopChudnovskyAdaptiveDyadicWindowExact.FromPrefixes.bucket consumes
  sameReal, exact root sandwich and same-prefix cross ratios; upper strict.
  Existing GMP quotient residual and selective valuation scripts own
  cross-cancellation and exact floor production. Do not duplicate P0.

New BishopPiDecimalSourceCarryExact: native Euclidean decomposition,
quotient/remainder readback, digit bound, actual numerator-step identity,
decimal prefix recurrence, residual recurrence, adjacent parent and
digit recovery; instantiate directly on lower rational endpoint
426880*r*den(high)/(2^b*num(high)). receiptBucket invokes existing
FromPrefixes.bucket with the computed quotient, still consuming actual
finite cross/strict-upper receipts. It is not a new asserted digit source.
Native proofs written, no kernel receipt. Need native coarsening of
strict endpoint inequalities and uniqueness of all-depth real floor;
the finite same-window carry is now explicit. The all-depth family
still requires a proof of total certified bucket production (classical
irrationality plus cofinal windows, or constructive apartness witness).

For a single exact bracket at L, actual prefix P_L certifies every earlier
floor by P_j=floor(P_L/10^(L-j)); upper strict is essential. For a reduced
lower endpoint a/d, the entire finite shadow is the literal modular
orbit r_j=10^j a mod d, d_j=floor(10*r_(j-1)/d). The signed defect is now
a source-indexed finite sum on this orbit, not an assumed stochastic
process. Write d=2^u 5^v q, gcd(q,10)=1; after max(u,v) steps residues
are divisible by 2^u5^v, and the remaining phase evolves on q by
multiplication by 10. A coprime denominator does not imply orbit
coverage (1/11 is the exact periodic 09 control); a full residue
enumeration is not the actual time sampling. As L changes, q changes.
Need uniform-in-L incomplete orbit/character discrepancy bounds or
direct signed carry cancellation on the actual source; no such estimate
is inferred from the 2^41 approximation convergence or valuation
factorization. This separates denominator precision convergence from
empirical occupancy convergence.

Committed independent finite exact JS check
scripts/check_paper9_decimal_source_carry.js (BigInt, no CI).
Receipt: {"carries":8160,"coarsen":8160,"cross":8,"windows":24456,"rows":[{"L":32,"n":4,"bits":160,"v2":84,"v5":0,"unitBits":235,"defect":[{"m":1,"N":32,"l1":104},{"m":2,"N":31,"l1":422},{"m":3,"N":30,"l1":526}]},{"L":64,"n":6,"bits":288,"v2":179,"v5":0,"unitBits":347,"defect":[{"m":1,"N":64,"l1":180},{"m":2,"N":63,"l1":612},{"m":3,"N":62,"l1":1060}]},{"L":128,"n":11,"bits":544,"v2":363,"v5":0,"unitBits":576,"defect":[{"m":1,"N":128,"l1":224},{"m":2,"N":127,"l1":854},{"m":3,"N":126,"l1":2002}]},{"L":256,"n":20,"bits":1056,"v2":694,"v5":0,"unitBits":1138,"defect":[{"m":1,"N":256,"l1":328},{"m":2,"N":255,"l1":1294},{"m":3,"N":254,"l1":3514}]},{"L":512,"n":38,"bits":2080,"v2":1393,"v5":0,"unitBits":2177,"defect":[{"m":1,"N":512,"l1":456},{"m":2,"N":511,"l1":1830},{"m":3,"N":510,"l1":5432}]},{"L":1024,"n":75,"bits":4128,"v2":2790,"v5":0,"unitBits":4237,"defect":[{"m":1,"N":1024,"l1":560},{"m":2,"N":1023,"l1":2512},{"m":3,"N":1022,"l1":7508}]},{"L":2048,"n":148,"bits":8224,"v2":5562,"v5":0,"unitBits":8536,"defect":[{"m":1,"N":2048,"l1":864},{"m":2,"N":2047,"l1":3308},{"m":3,"N":2046,"l1":10628}]},{"L":4096,"n":294,"bits":16416,"v2":11129,"v5":0,"unitBits":16971,"defect":[{"m":1,"N":4096,"l1":1928},{"m":2,"N":4095,"l1":4754},{"m":3,"N":4094,"l1":14820}]}],"normalityProved":false}.
All shallow bucket checks use the actual paired Chudnovsky rational
corners with root sandwich, and compare raw versus cross-cancelled
endpoint fractions; no independent analytical identity is proved by
the script. Source attribution: Chudnovsky brothers, classical Euclidean
division / long division / CRT; DASHI original exact source attachments
and residual representation. No normality promotion.


### Dyadic valuation tightening: preserve the moving denominator

Exact source re-audit: SyracuseParityCylinderEvenBranchExact.doubleModuloPow2
already proves the doubling residue law on pure binary cylinders. Extend
the same decomposition and strict remainder bound to arbitrary positive
retained denominator; consume original Paper 9 endpoint, not a generic
new phase model.

For raw lower endpoint a/(2^b t), for 0<=j<=b:
  floor(10^j a/(2^b t)) = floor(5^j a/(2^(b-j) t)),
  (10^j a) mod (2^b t) = 2^j [(5^j a) mod (2^(b-j) t)].
Both readouts are source-written at arbitrary depth in
BishopPiDecimalDyadicCarryExact: doubleQuotient, doubleRemainder,
peelQuotient, peelRemainder, sourceDyadicDepth, receiptPeelQuotient and
receiptPeelRemainder. sourceDyadicDepth consumes the actual root
scale equality and the literal lower endpoint denominator. No need
to assume reduced numerator odd or coprime t. The integer quotient
and remainder are retained, including exact zeros. No new C3 phase
identification.

All eight tested lower endpoints after gcd reduction had v2(d)>L:
at L=32, v2=84; L=4096, v2=11129. Hence the sampled source windows
in these tests lie entirely BEFORE the coprime periodic regime.
This refutes using eventual coprime periodicity as a justification
for uniformity on these actual finite horizons. It is not a universal
bound on v2 for every certified endpoint or a lower bound on
discrepancy. The new exact moving-denominator formulation is the
source-specific target: for 0<=j<L, use 5^j a mod (2^(b-j)t)
with the full joint residual (the odd factor t may itself contain
5). Prove a uniform-in-L discrepancy estimate for these actual
nested residues, or an equivalent signed append bound. Approximation
convergence alone gives no such cancellation.

Updated independent exact JS diagnostic: 8160 dyadic
quotient + residual pairs verified, alongside 8160 carry,
8160 shallow strict buckets, 8 raw/cross endpoint
pairs and 24456 windows. No Agda kernel or CI execution.


### Native finite-window coarsening continuation

Extended BishopPiDecimalSourceCarryExact in place (no new carrier):
dropPrefix/receiptDropPrefix show arbitrary-depth quotient coarsening;
scaleNumeratorPower identifies the recursive carry scale with the actual
10^j scale; nextBucketBound/upperCoarsen preserve strict upper bounds
under a decimal quotient; lowerCross is automatic; upperAllShallow
and receiptUpperAllShallow transfer a single deep cross certificate
to every shallower literal paired-corner source. All source-written,
kernel pending. Corrected doubleDen's predecessor spelling in the
dyadic module so that the built-in multiplication's successor shape
is definitional even before right-identity simplification.
Remaining native glue is the rational-order cross reflection into
receiptBucket, the all-depth real bucket existence/uniqueness witness,
and the actual signed asymptotic estimate. The finite upper cross
coarsening is no longer a separate unimplemented algorithm.


### Actual rational endpoint cylinder and bucket attachment

Source-written BishopPiDecimalSourceCylinderExact: scaleShift,
scaleDecompose, cylinderBound, scaleQuotient and windowReadback prove
the numeric cylinder identity for the existing Normal.window on
the actual source prefix (all a, positive D, j and m). No leading zero
loss. lowerOrder/upperOrder reflect natural cross inequalities into
the literal CH.endpoint; shallowBucket consumes the existing
sameReal and adjacent backend ratio certificate plus a single deep
strict upper cross. bucketUnique uses the existing Bishop natural
embedding and real strict order; all-depth existence remains open.
Native kernel acceptance pending, including elaboration of stdlib
order/implicit proofs. Do not treat source-written as accepted.


### Signed inverse and finite source receipt composition

Extended the actual existing BishopPiDecimalDeBruijnResetExact, not a
duplicate adjacency: sumFinScale, stepScale, inverseSum, inverseCong,
inverseBalance and inverseAtDepth. The last identity is literal
group-completion equality I_m(10c)+total(c)=10^m c+I_m(Mc),
where I_m is the weighted finite sum of iterates of the existing step.
This pays the algebraic signed inverse source term, not the L1 norm
estimate or the actual empirical cancellation premise. Kernel pending.

DeepReceipt in BishopPiDecimalSourceCylinderExact packages the actual
adaptive backend ratio/root/cross witnesses, certifies shallow
observations and constructs CertifiedPrefixes from a total receipt
family (still an open producer). shadowAgreement binds any accepted
finite shadow to the same certified real via bucket uniqueness.
No source-independent assumption of digits or normality.


### Single-horizon normality BIDI and actual-count inverse acceptance

Source-written shadowAtBound, sumBoundedCong, shadowCount and
shadowDiscrepancy identify all actual finite cylinder counts from
one sufficiently deep receipt with the original CertifiedPrefixes,
without comparing arbitrary rational tails. SourceNormal is an
explicit all-horizon arithmetic bound on the actual backend shadows.
sourceNormalForward/sourceNormalBackward transport it in BOTH
directions to PiDecimalNormal (conditional on a total DeepReceipt
family). Thus no generic probabilistic/circle equivalence is
necessary for this route. No inhabitant of SourceNormal is claimed.
Kernel pending.

Independent exact diagnostic updated: 24456 actual source
cylinder checks compare raw and reduced rational remainders, moving
dyadic denominator and literal digit windows; 8880 actual
count-vector cells verify the group-completion inverse; L1 bounds
tested at all 24 source horizon/depth pairs. 8 deep dyadic
strict-bucket negative controls: a=3*D+1, D=2^(4L+32) and upper
(a+1)/D give identical all-zero decimal words through L despite
odd numerator, high reduced valuation, strict bracket and retained
carry. This is NOT a pi receipt; it refutes any inference of
uniformity from these generic arithmetic properties alone.
The remaining estimate must use the literal Chudnovsky numerator
(and denominator), not just its size, root depth or valuation.
For the fixed-frequency Weyl lane, on the same shadow,
exp(2*pi*i*h*(x_(j+r)-x_j)) =
exp(2*pi*i*h*(10^r-1)*x_j), so a van der Corput rewrite is not
an independent cancellation theorem. Seek actual incomplete
exponential-sum bounds on the moving residuals, or a direct
cylinder count estimate; do not add a new generic geometry API.


### 30 November — literal numerator / signed factorial increment max-cut

Re-audit parent 1a67b067f36a8fdfe4d2805d25c7430ee3d76a01: CM163BishopHecke41ActualSeriesEvaluationExact
owns the 41 normalized analytic factors; OriginalGlobalAcceptanceExact
owns sameReal via the actual period, diagonal/slice zeros and
two-point symmetry. BishopChudnovskyNativePeriodProductExact
owns cornerCancels and lowerError; NativeFactorialLimitExact
owns edgeDifference and edgeBound. WidthReflectionExact.crossSigned
already proves the signed adjacent series cross. None of these inspected
bodies bounds the decimal time-average of the actual real. Default
branch indexed searches for lacunary, Weyl, exponential sum and
factorial residue did not recover such a theorem (not exhaustive
across branches). Keep the classical distinction from Bailey--Crandall
BBP equidistribution in base 2/16; that is not decimal normality.
Reference: https://www.davidhbailey.com/dhbpapers/normality-digits-pi.pdf

New BishopPiDecimalSourceSignedIncrementExact: rootBit/rootRead consume
the actual binary floor-root step, rawN/rawD consume original signed
P,Q,T, rawCrossIncrement derives a native ring equality for the
simultaneous root/prefix increment:
  a=K*r*Q, D=s*T, a'=K*(2r+bit)*Q*q, D'=2s*(T*q+delta),
  a'D-aD'=K*s*Q*(bit*q*T-2*r*delta).
Both fluxes and the zero root bit retained; no modulus projection
erases the signed delta. rawNumView/rawDenView attach to the
original nonempty positive view prior to the existing sorting.
These are unordered source corners, not necessarily lower brackets.
For each decimal scale 10^j, exact quotient/remainder reconstruction
gives (p'-p)*D*D'+R'*D-R*D'=10^j*(a'D-aD').
The latter identity is independently checked here, native carry
cross bridge next. Source-specific increments can be very small
after normalization, but small approximation changes do not alone
imply temporal equidistribution.

Committed scripts/check_paper9_decimal_source_signed_increment.js
exact independent BigInt diagnostics: {"crosses":12384,"bits0":52,"bits1":77,"positive":9863,"negative":2521,"zeros":0,"carry":61920,"normalityProved":false}.
No CI or kernel acceptance. Next cut: signed carry cross native
attachment, norm-bound transport, total receipt producer via actual
irrationality/apartness plus cofinality, and quantitative joint
cancellation of the actual source-indexed trajectory; no replacement
generic phase carrier, no normality promotion.


### Signed carry cross continuation

Extended the same SourceSignedIncrement owner: carryMassRead uses
actual Euclidean decomposition and scaleNumeratorPower; scaledCross
and carryCross transport the root/series flux equality through the
same decimal scaling; Actual.sourceCross and Actual.actualCarryCross
consume original sourceView and two literal dyadic scale equalities.
The full signed quotient/remainder cross is now source-written, not
merely an independently tested arithmetic identity. The proof works
on unsorted consecutive source corners; use the existing sorting and
strict bucket receipt for digit admission. Native typecheck pending.

For asymptotics, the pointwise change identity cannot be summed as
if the approximation indices n,b were the digit time j. A valid
estimate must retain all three indices and the normalization D*D′.
The 61,920 independent signed carry checks do not establish such a
bound. Candidate analytical cut: compare admissible source schedules
using actual carry increments and control joint empirical residual,
not simply the approximation-error magnitude.


### Native finite inverse error transport

Extended BishopPiDecimalDeBruijnResetExact in place. New sumFinError
and stepError preserve a directed uniform error, inverseError
propagates it through the existing weighted inverse, balanceDirected/
balanceReverse cancel the common retained mass, absDiffBound consumes
the original natAbsDiff, inversePointwiseBound gives the fixed-depth
sup-norm discrepancy bound, and budgetHomogeneous makes the constant
independent of sample horizon. Recurrence E_0(e)=0,
E_(n+1)(e)=10^n e+E_n(10e); hence E_m(e)=m*10^(m-1)e for m>0.
The closed form follows algebraically; only recurrence/homogeneity
are source-written here. This is a sufficient norm transport for
fixed-depth pointwise convergence. It is not the native aggregate
L1 proof or the Vec/Fin actual-count attachment. Kernel pending.
The already-executed exact L1 controls remain independent checks.
No new asymptotic premise discharged.


Independent exact diagnostic updated and executed: 8880
actual empirical word cells satisfy the new pointwise inverse bound;
24 horizon/depth pairs also satisfy the recursive budget closed form
and homogeneity. Prior exact carry/cylinder/inverse/negative controls
rerun in the same committed script. No kernel execution.

### Current gate register (supersedes earlier outstanding labels)

- Source-written: raw signed root/factorial increment; actual carry
  cross; finite shallow bucket reflection and uniqueness; receipt
  family-to-source normality BIDI; finite signed inverse and
  homogeneous pointwise inverse error transport.
- Remaining finite proof wiring: numeric/Fin/Vec count attachment,
  actual incoming/outgoing pointwise partitions, native aggregate
  L1 (optional if pointwise route is used); kernel verification of
  all newly written bodies. Not an additional asymptotic theorem.
- Total receipt family: use actual irrationality/apartness of the
  Bishop Machin real and shrinking original windows, not a bounded
  successful search or a supplied unproved infinite oracle.
- Sole substantive normality estimate: prove o(N) discrepancy (or
  fixed-depth uniform append defect) for actual source shadows,
  with normalized signed increments and independent digit time.
  No audited CM/Hecke or source contraction result pays this.
- Classical references: Chudnovsky series; standard Euclidean/ring
  algebra; classical finite de Bruijn operator; Bailey--Crandall
  base-2/16 perturbative equidistribution reduction (not base 10).
  Existing DASHI owners retain attribution. No proof of normality
  or independent new classical result is claimed.


### 30 November — Meta-Introspector 8080 / CRT / Mathieu donor audit

Source attribution and exact boundaries:
- Meta-Introspector Research Group, monster b82b09439139155dd031b5b8e0f8fa777b917a52:
  experiments/bott_periodicity/monster_walk.tex, simple.md,
  MonsterLean/MonsterWalk.lean, LogarithmicAnalysis.lean, MonsterSong.lean.
  https://github.com/meta-introspector/monster/tree/b82b09439139155dd031b5b8e0f8fa777b917a52
- Existing MONSTER10WALK_INTAKE.md and FRACDASH/MONSTER10WALK_CANONICAL.md
  distinguish original source from FRACDASH transition-derived path lock.
  No new upstream theorem attributed to DASHI. The extracted Lean
  MonsterWalk file contains axioms for maximality, not proved maxima;
  group1_max_is_4 as stated even includes the empty removal list.
  Existing outputs/lean_aristotle_intake/lean_aristotle_intake.md covers
  a separate archived 19-module project; build and no-sorry rerun not
  established. The supplied 12-module report is not independently verified.
- Existing CRTPeriod.agda owns the arithmetic period; existing
  MathieuStabilizerTowerExact owns order arithmetic, while
  TernaryGolay/MathieuPresentationAction and check_explicit_ternary_golay.py
  own the actual transported S,T, design and signed lifts.
  John Leech, DOI 10.4153/CMB-1969-005-8; Conway, Elkies, Martin,
  DOI 10.1080/10586458.2006.10128958. No replacement action.
- OEIS A394826 (Keith J. Bauer, 2026-05-29) is the tetrahemihexahedral
  number sequence a(n)=(n+2)(4n^2-5n+3)/6, not the 8080 sequence.
  https://oeis.org/A394826. No proven arithmetic connection.

Exact independently executed script
scripts/check_paper9_monster8080_mathieu_residual.js:
{"counts":[2,11,32,27,7,2,3,20,7,2],"total":113,"properTotal":112,"identityMasks":[0,11992],"extensions":[[],[],[],[28255,31581],[],[],[],[30703],[],[]],"targets":["80801","17424","4794","4512","28758","88645","59904","4961","17107","75700"],"base71":[1,42,57],"strictPathVertices":4,"subsequenceVertices":5,"arbitraryStrictVertices":7,"crtPeriod":196883,"freq":[19688,19688,19688,19688,19688,19688,19689,19689,19689,19688],"pairSupport":60,"pairSteps":[2,3,4,5,6,7],"m12":95040,"fiveTupleImages":95040,"orderedTwoStabilizer":720,"distinctTripleImages":720,"patterns":{"aaa":10,"aab":90,"aba":90,"abb":90,"abc":720},"rational355Over113Period":112,"normalityProved":false}

The 113 count is sum of occupancies over the supplied ten prefix
cylinders under whole-prime-power mask selection, including identity.
All ten occupancies independently reproduced. Proper nonempty removals
give 112. Also 8080=71*113+57, with normalized base-71 digits (1,42,57),
and 355=5*71. Thus 355/113=5*71^2/(8080-57). These exact equalities
do not explain closeness to pi; the rational has a finite period and
cannot establish normality. A literal greedy-maximal-prefix interpretation
of the supplied labels fails at 4512 and 4961, under the audited mask
policy, so keep the original ten-label intake frozen and do not promote
its claimed maximality. The canonical sequence-only strict descent has
4 vertices (479,451,2875,8864); skipping indices allows 5, arbitrary
reordering allows 7 distinct stability levels. The cited 479,451,496,1742
chain is not a path in that canonical directed graph. No inference of
topological nontriviality without the actual geometric carrier/edge law.

New finite donor result: ordered two-point stabilizer H of actual M12
action on remaining ten coordinates is sharply 3-transitive; exact
closure 95040, all fixed-five-tuple images distinct, H order 720, all
distinct ordered triple images covered. This yields exact uniform
reference mass on distinct triples, NOT all 1000 words. Equality
strata aaa,aab,aba,abb,abc have sizes 10,90,90,90,720; the residual
between their empirical masses and those ratios must be retained.
Simultaneous relabelling preserves equality strata even at depths
above 3; actual orbit sampling is not uniform by group existence.
Potential useful fixed-depth donor: compare source empirical counts to
H orbit average, retain orbit-mass discrepancy AND within-orbit defect.
This is an exact finite disintegration; to promote normality must
construct actual time-indexed lifts/coverage with o(N) residual for
all fixed depths, not a uniform reference action on synthetic data.
CRTPeriod exact diagnostic is the decisive negative control: all
196883 time indices give nearly uniform digit marginal but only
60 of 100 ordered pairs occur (40 forbidden). Additive CRT walk,
multiplicative decimal time orbit and prime-mask logarithmic chart
are distinct source actions. Preserve their joint residuals.

Next weld: implement finite orbit residual disintegration using
existing FiniteUniformBijectionTransportExact and indexed zero-aware
carrier, then test actual certified pi word masses and equality-stratum
residuals; no claimed cancellation without source theorem. The source
receipt producer, finite native count attachment and actual asymptotic
bound remain unchanged. No CI or kernel acceptance. Script is
independent exact arithmetic, not a new proof of normality.


### 30 November — 720/729 and 355/356 original geometry re-audit

Recovered actual prior owners from Paper 9 parent 5b94450ccf7dcce73cd345c7fa64a23343dd2257:
Base369PointedAppraisalFibreExact, Base369Pointed729NestedNinetyBidiExact,
Base369Pointed729CornerCubeBidiExact, Monster3BPointed720729AffineProjectorCutExact,
MathieuPresentationAction, MathieuStabilizerChain, MathieuJTransportIntegrationExact,
MathieuDivisorPathInterferenceExact, and IITJFineD4S3MixedCharacterExact.
Prior #1250 / #1098 D4 source quotient and mixed eight-sheet twist remain
distinct (see Monster3B720729MixedD4EightTenBMW24MaxCut20261027.md).
No new generic carrier. Original attributions: John Leech 1969,
doi:10.4153/CMB-1969-005-8; Barraclough/Wilson 2007,
doi:10.1112/S1461157000001352; Meta-Introspector 8080 as previous entry.

New MathieuDecimalPointed729BidiExact source-writes explicit two-sided
ordered distinct decimal triple <-> existing NoncentralFineAddress
using Fin punchIn/punchOut twice. First digit is original Fine10,
relative second original SecondarySheet9, relative third original
Noncentral8. Decode/encode proof bodies written, kernel pending.
The original central nine-sheet is retained and not equated with the
280 repeated decimal triples. Existing corner codec can be consumed
unchanged. This is set-level, no equivariance inferred.

Actual transported Mathieu generator closure yields 95040 -> 720 -> 72 -> 8.
The final stabilizer has order census 1 identity, 1 involution, 6
order-four elements: Q8, NOT D4 (which has five involutions).
In the 72 group fixing three of the 12 points, the identity and eight
order-three elements form a normal abelian regular translation subgroup
V of order 9. Using two actual independent translation generators,
the nine remaining points form an explicit F3^2 chart; all 72 actions
are affine in this chart (648 checked incidences). This gives a genuine
Mathieu nine-sheet and eight stabilizer, but not an unchanged natural
D4 corner action or a full Monster/Heisenberg intertwiner.
Transported stabilizer action can be lifted to a chosen set codec;
matching an existing action requires a separate intertwiner.

355/356 owner recovered literally: IITJFineD4S3MixedCharacterExact
fineMultiplicity A1 trivial=355, sign=356, standard=711. Independent
cycle-character computation on its actual 3x3 sheet gives A1 identity
trace 2133, C3 trace 0 (centre fixed, no global value-cycle fixed
sheet), reflection trace -1. Character inner products give
(2133-3)/6=355, (2133+3)/6=356, 2*2133/6=711.
Hence 711=720-9, 729=720+9, 711+729=2*720,
355+356=711 and 356-355=1. These are structural multiplicities
of the specified finite model, not yet a shared representation with
Mathieu. Native arithmetic consumes original table; original
character-to-kernel authority remains unpromoted. No derivation
of 113 or pi proximity from these facts. Keep 355/113 as exact
rational negative control. New diagnostic scripts/check_paper9_mathieu729_355_geometry.js:
{"closure":95040,"stabilizers":[720,72,8],"KOrders":{"1":1,"2":1,"4":6},"V":9,"chart":[3,11,7,9,8,4,5,6,10],"normal":true,"affineChecks":648,"codec":720,"distinctAddresses":720,"A1IdentityTrace":2133,"A1ReflectionTrace":-1,"multiplicities":[355,356,711],"rows":[{"k":0,"t":0,"cycles":[1,1,1,1,1,1,1,1,1],"ci":19683,"ct":1},{"k":1,"t":0,"cycles":[4,4,1],"ci":27,"ct":9},{"k":2,"t":0,"cycles":[2,2,2,2,1],"ci":243,"ct":81},{"k":3,"t":0,"cycles":[4,4,1],"ci":27,"ct":9},{"k":0,"t":1,"cycles":[2,1,2,1,2,1],"ci":-729,"ct":-27},{"k":1,"t":1,"cycles":[1,2,2,1,2,1],"ci":-729,"ct":-27},{"k":2,"t":1,"cycles":[2,2,2,1,1,1],"ci":-729,"ct":-27},{"k":3,"t":1,"cycles":[2,2,1,2,1,1],"ci":-729,"ct":-27}],"normalityProved":false}.
No CI or kernel execution. Next: actual affine Q8 stabilizer witnesses
as native source words; typed orbit-mass disintegration and joint
empirical discrepancy transport; distinguish Q8 from D4 and preserve
all zero/repeat residuals. Total receipt family and source-specific
asymptotic cancellation remain unpaid.

Codec proof hardening: encodeDecode now reconstructs the two relative indices by punchIn-injectivity from decodeSecond/decodeThird, avoiding dependence on the particular inequality proof used by punchOut. Still source-written, kernel pending.


### 30 November — common-action max-cut, signed reflection and actual orbit residual

Audited master and original active donors: #1250 ea91ece642f7970ca6ae1430091213219e9e71c1
(actual signed 90/729, source character boundaries); #1098
5ba7d10adcc03a3368a5eca8e07f729975732823 (ATLAS D4 E⊕E and mixed
eight twist); #1148 c432cff923d9e7f38cb437d551ecac348f04cb66 (actual
centre gauge and D4×valueS3 character); #1291
c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04 (indexed retained sign/zero).
#1217 head 09166d57a3cb13b6e298d53bc56b55bbb4601402 recorded, not
exhaustively audited. Existing FiniteQuaternionDoubleCover, actual
HeisenbergCentralExtension.negX6 and chosenNinePlane reused.
No duplicate ambient character or carrier. Classical signed orbit
projection and elementary C2 linear algebra; original authorship
and Leech/Barraclough-Wilson sources as previous entries.

Constructive common C2-action: take the ORIGINAL A1 isotypic,
value-C3 invariant sector, i.e. 355 trivial plus 356 sign, not the
711 copies of the two-dimensional standard representation. Gauge
centre to zero using original relativeGauge. On F3^8, project
spatial D4 by rotations +1, mirrors -1. Admit an orbit iff its
stabilizer lies in the character kernel. Signed orbit vectors
give a basis, since different supports are disjoint and omitted
orbits force zero. The exact census is 711 admitted, 243 rejected;
negation acts as 348 signed pairs, 7 positive fixed, 8 negative
fixed. Original X6 additive negation fixes precisely zero; its
original central nine-plane has 4 pairs + 1 fixed positive,
outer720 has 360 free pairs. Thus (711+central9) has 352 paired
orbits plus 8 positive and 8 negative fixed basis vectors. Pair
these fixed signs via (a,b)->(a+b,a-b), twice inverse same; invert
over Q. This gives 360 regular C2 blocks, and outer720 another
360. Actual Mathieu left action of the unique Q8 central
involution on H (order720) is free, so match the 360 target pairs
in each copy. Explicit sparse integer F,B with BF=FB=2I and
both equivariances checked on every 1440 basis vector. This is
a genuine chosen C2 linear intertwiner, not a signed set bijection
on fixed points, not the full original D4, S3 or Monster module.
Native block inverse and plane preservation source-written in
MathieuSignedReflectionNineDefectExact. Native full basis census
and indexed matching still need proof-producing enumeration.
A strict stronger-action obstruction: any extension preserving
the literal 711 C3-fixed sector has >=711 fixed dimensions,
but two regular H modules restricted to a nonidentity order-3
subgroup have 480 fixed dimensions. Thus no such C3-equivariant
extension, even before D4/Q8 compatibility. A changed phase
carrier would need explicit new action; do not erase this obstruction.

Actual decimal orbit residual: full H simultaneous relabeling
partitions depths 1..5 into 1,2,5,21,153 orbits.
At each orbit size k and total C, k(Bc-N)=B(kc-C)+(BC-kN).
Native group-completion identity in BishopPiDecimalOrbitResidualExact;
independent diagnostic consumes actual Chudnovsky carry producer via
optional observation callback, no duplicated pi arithmetic.
Both within-orbit and between-orbit error need o(N); either alone
fails (explicit controls). All fixed depths, not merely distinct
triples, remain required. For m>=4 equality pattern alone is
insufficient; full action orbit retained. Actual source horizon
diagnostics are finite, not quantitative convergence.
Executed receipt: {"basis":711,"discardedOrbits":243,"finePairs":348,"finePlus":7,"fineMinus":8,"orbitChecks":50868,"planePairs":4,"outerPairs":360,"pairedFixed":8,"inverseChecks":2880,"intertwineChecks":2880,"c3FixedSourceLower":711,"c3FixedTarget":480,"orbitCounts":[1,2,5,21,153],"orbitCells":888880,"controls":8,"sourceCarry":8160,"orbitRows":[{"L":4096,"m":1,"N":4096,"maxWithin":376,"maxBetween":0,"maxD":376},{"L":4096,"m":2,"N":4095,"maxWithin":1589,"maxBetween":3550,"maxD":1805},{"L":4096,"m":3,"N":4094,"maxWithin":5630,"maxBetween":62320,"maxD":7906},{"L":4096,"m":4,"N":4093,"maxWithin":2608,"maxBetween":363040,"maxD":35907},{"L":4096,"m":5,"N":4092,"maxWithin":2134,"maxBetween":1653760,"maxD":295908}],"normalityProved":false}.
Full per-horizon output reproduced by committed script scripts/check_paper9_mathieu_signed_reflection_weld.js.
No CI or Agda kernel execution.

Gate register: paid finite C2 linear weld (executed exact sparse
map; native block source); stronger unchanged C3 extension refuted.
Open native proof of source signed orbit basis and enumerator
matching, native full H orbit partition/count transport, native
norm estimate if needed, total original Bishop receipt producer
(irrationality/apartness), and the substantive pi-specific joint
orbit asymptotic estimate. 355/113 remains a research lead, not
derived from common C2 action. Full Monster source family selection
and same-action Heisenberg intertwiner remain their own #1250/#1098
gates, not prerequisites for finite decimal normality route.


### Native orbit-discrepancy endpoint transport

Extended BishopPiDecimalOrbitResidualExact with gapDirected, scaleLe,
addLe, unscaleLe, orbitPointwiseBound and orbitNormalForward. The
native source derives the weaker (division-free) inequality
|Bc-N| <= B|kc-C|+|BC-kN| for k>=1 using the existing signed inverse
balance and natAbsDiff owners, sufficient at every FIXED m. The
stronger scaled k|Bc-N| bound remains in the exact diagnostics.
orbitNormalForward consumes a size and mass function and its
all-horizon scaled error proof, then inhabits the existing DecimalNormal
endpoint. The mass function is intended to be the actual finite orbit
total; the implication is sound even for arbitrary mass because the
pointwise inequality is algebraic. No mass producer or analytic
estimate is smuggled into the construction. This removes a separate
native norm transport obligation for the orbit route, conditional
on kernel acceptance; full native Mathieu orbit enumeration and
reverse finite-uniform-cutoff argument still outstanding.


### Native original-action enumeration continuation

New MathieuQuaternionAffineNineExact consumes actual S,T words from
MathieuPresentationAction and the existing FiniteQuaternionDoubleCover
Q8 multiplication; 64 product proof cases on all 12 coordinates,
explicit four fixed points, inverse from the free eight-point orbit,
two commuting order-three translation words, actual F3^2 readback
and quaternion matrix covariances, and central-sign negation.
Source-generated literal proof terms, not kernel accepted.
Words for Q8 (1,-1,i,-i,j,-j,k,-k): empty, tstsssstsssssstsstssssssstsss, sssssstsssstsstss, tstsssstsstsstssssss, tsssstsstsssstsssstsst, ssssstsstsssstsssstsstst, sstsstsstsssstsstssssstssst, ssstsstsssssstssstsstssstsstss.
Translation words: stssstssssstssstss, ssssstsssstsssssstsstssssss;
nine chart: 3,11,7,9,8,4,5,6,10. Independent JS source word arithmetic
checked all 64 products and 72 affine covariances before commit.

New IITJFineA1SignedOrbitBasisExact consumes original Fine.TritDigits
codec and Gauge quarter/mirror/value-reflection on the actual
6561 centre-fixed sheets; computational proof bodies for admitted
711, rejected 243, positive fixed7, negative fixed8, paired348,
and character eigencounts. Original source enumeration rather than
a second hardcoded multiplicity table. No Agda run; expensive
definitional reductions may require chunking for 90s local budget.
The signed orbit spanning/linear independence proof and complete
native sparse-map assembly remain separate from these computational
checks. Preserve source-derived vs chosen chart vs full Monster action.


### Source-word BIDI / execution hardening

Native actual Q8 and nine-sheet reverse readbacks restricted to the
admitted complements, and all 81 F3^2 translation addition cases now
written. The existing executed signed-reflection consumer independently
checks the literal native generator words (not just group order):
768 products on actual coordinates,
81 translation readbacks and
72 quaternion matrix incidences.
The signed fine-sheet enumerator now traverses the existing recursive
TritDigits carrier directly and ranks by a short native Nat radix fold,
with proof rankMatchesOriginal using stdlib toℕ-combine. This avoids
rebuilding the unary Fin6561 carrier at every orbit comparison;
kernel reduction performance remains unmeasured. No CI.

Consolidated next gates: (i) kernel-check all current native sources
including expensive census; (ii) connect admitted signed orbit basis
spanning/independence and chosen block assembly to native linear
space, (iii) full native H word-orbit enumeration and mass producer
with reverse uniform-cutoff transport, (iv) constructive irrationality/
apartness and total deep receipt, (v) actual normalized joint π orbit
error o(N) at each fixed depth. The C2 common-action proof is executed
at full dimension; unchanged C3 extension is refuted. Do not
reopen generic 729, Mathieu or CRT representation architecture.


### Actual native orbit mass producer (next cut)

MathieuDecimalOrbitMassExact: factor the existing H action into
ten literal S,T coset words, nine actual translation chart elements,
and eight quaternion words. Exact independent closure comparison:
720 distinct products, identical as permutations to the original
ordered two-point stabilizer. Fixed-width decimal image uses
simultaneous relabeling (not independent digits). Orbit enumerator
selects each bounded numeric word once; explicitly retains the head
and excludes it from the tail. Actual mass sums Normal.count, with
the bound for every selected word carried by its Sigma type.
Native actionCount and definitions written; full native closure/
coverage and uniqueness theorems pending. Current enumeration scans
10^m words, intentionally simple proof reference; deduplicate 720
images directly for later performance, not a semantic change.
Coset words (c2 image c2..c11): empty, sstsssssstssstsssst, stsssstsstsssss, tsssstssts, tssstsstssts, sstsstsssstssst, stsstsstssssstss, ssstsssstsst, sstssstsstsstsss, tstsssssstssssst.
No normality or total receipt claim.


### Native orbit normality BIDI and finite cutoff

BishopPiDecimalMathieuNormalityBidiExact uses the actual bounded
orbit producer. Reverse proof: take e=max of the original cell
discrepancies over the finite orbit. Sum directed count inequalities
to obtain |BC-kN|<=k e, and compare Bkc and BC through kN to obtain
B|kc-C|<=2k e. Thus combined orbit error <=3k e. finiteCutoff
constructs a single cutoff by summing individual cutoffs on the
bounded list, using the scaled maximum lemma. backward chooses
the original normality precision sufficiently fine for the fixed
factor 3k, then transports to the actual orbit endpoint; forward
uses the previous native orbitNormalForward. Source-written, not
kernel-accepted. This is a pointwise-in-depth equivalence, not a
uniform-depth claim; no estimate supplied. Group enumeration native
coverage still separate; even a bounded list containing the word
is enough for this quantitative equivalence, while exact H orbit
meaning requires the original action checks.


### Exact executed reverse-transport acceptance

The committed signed-reflection diagnostic now checks the literal
ten transversal words against the original full H closure, then
uses their 720 products (rather than the closure list) to form all
word orbit partitions. All 720 products are
distinct and exactly equal to the original stabilizer. On actual
Chudnovsky source prefixes, 888880 reverse bound checks
passed (both separate directed residual magnitudes and combined
3k max bound). All previous 888880 forward cells and eight
negative controls rerun. No CI or kernel execution.

Receipt-producer re-audit: master indexed searches for piIrrational,
Niven, irrationality pi and Bishop apartness floor locate the
BaseTwelveCircleRepresentationBoundaryExact explicitly negative
irrationality status, Pickover rational sine decision diagnostic
and classical termination commentary, and the original
BishopChudnovskyNativeRealExact nativeConverges/lowerMember/upperMember
with literalWidthBound. None of these inspected owners supplies a
native pi apartness proof. Do not confuse rational enclosure
convergence with strict separation from every decimal boundary.
Next finite receipt cut: constructive decimal-boundary separation
from the actual Machin real, or import a proven same-real irrationality
theorem with an explicit constructive apartness translation.
No claim of exhaustive cross-branch absence. Source normality
remains an open joint orbit estimate; BIDI does not pay that estimate.


### Canonical receipt producer and existing classical irrationality donor

Found original Lean main Integration/BishopVendoredMachinPiSemantics.lean
(blob 6fcdd7e964c96ee74fb2f2e2f5623df0c81b1ded),
eval_machinPi_eq_real_pi. Agda provenance owner
BishopMachinPiLeanSemanticReceiptExact records no serialized
cross-prover witness or observed kernel receipt. Mathlib v4.28.0
Mathlib/Analysis/Real/Pi/Irrational.lean (blob
3ce4808cca74a208bf88ae3f66e0dfb78e243db4) supplies actual
irrational_pi, Bhavik Mehta's formalization of Cartwright's proof.
https://github.com/leanprover-community/mathlib4/blob/v4.28.0/Mathlib/Analysis/Real/Pi/Irrational.lean
New proofs/paper9/BishopMachinPiIrrationality.lean companion consumes
the existing mirror, proves irrationality and positive rational
boundary separation/gap in Lean. Kept in this PR rather than altering
closed Lean PRs #104/#112/#24 or unrelated open Clay branches.
Needs matching Lean Integration environment and local kernel acceptance;
not wired into an independent Lake project, no cross-prover receipt.
Classical positive gap existence is not yet an Agda computable
apartness witness.

New BishopPiDecimalCanonicalReceiptProducerExact constructs literal
reference candidate from original W.v adjacent sums, adaptive root
and original positive scale witness, decidable natural cross check,
tryStage and fail-closed finite diagonal search. totalFromTermination
constructs the actual DeepReceipt family from successful-stage
witnesses; no unbounded search termination asserted. Next: attach
quantitative separation (with actual source evaluation/provenance)
to original cofinal shrinking windows and construct CanonicalTermination.
This removes need to invent new irrationality argument in Lean,
not the remaining constructive cross-prover bridge.
Native count and orbit error BIDI already source-written; actual
pi-specific joint asymptotic estimate remains open.


### Constructive totality max-cut: signed Bishop witness → actual receipt

Re-audited literal native real, original root/window nesting, width
reflection, adaptive source and vendored Bishop pinned provenance
240e38c7f6938f20f865b1f956c5f084da48bd54. Real.Positive.pos* exposes
the actual rational gap at n=suc i; original subtraction samples
at 2*n. BishopPiDecimalReceiptApartnessTotalityExact consumes that
witness: widthSmall uses the existing original width <= 2^-k and
Native.dyadicBelowInv; lowerEscape/upperEscape reject a boundary
inside the wrong side by comparison of the signed midpoint gap
with the entire literal width. No new convergence theorem.
avoidLater consumes original native nesting. allAvoid constructs a
common stage by finite addition of the signed boundary cutoffs.
The native original stage k is exactly the adaptive rectangle at
n=idx k, b=rootBits k. Euclidean lower/strict upper bracket selects
the actual quotient. Coarse upper bound 4 comes from first original
rational window (closed decidable proof body, kernel pending).
All candidate boundaries p<=4*10^L are cleared; the actual
successor quotient cannot be below the lower corner, hence lies
strictly above upper. upperToGood reflects back into actual
stageGood. terminationFromApartness and receiptsFromApartness
provide the whole conditional total receipt family. No unbounded
search, no classical choice in Agda.

Remaining input is only signed constructive apartness of the
actual native real from p/10^L; no need for a new all-depth floor
existence or termination premise. Existing Lean irrationality
mirror must still supply that signed constructive witness via
actual same-object provenance or a native quantitative proof.
The finite cutoff is a reference proof, exponentially large in
L, not the production GMP schedule. No claimed runtime.
Also corrected a duplicated open import in SourceCylinder and
qualified original PositiveSum.numeratorPred projection.
Native proof bodies uncompiled; no CI. Main normality estimate
remains open, not implied by constructive receipt totality.


### Literal moving-denominator orbit endpoint, full source BIDI

PaddedReceipt and paddedFromApartness ensure root depth b>=L by
monotonically moving the original clearing stage to k+L. This is
independent of observation time, not a new precision assumption.
Qualified PositiveSum projection in original dyadic source owner.

BishopPiDecimalMovingOrbitEndpointExact now directly consumes
receiptPeelQuotient: movingPrefix(t,j)=floor(5^j*a/(2^(b-j)*T))
with actual raw lower numerator a and actual positive source sum
numerator T. movingReadback holds for j<=b. movingCountReadback
uses the original bounded sum congruence; countSameReal and
massSameReal attach each count and entire actual Mathieu orbit
mass to the certified Bishop real through the existing shadowCount.
errorSameReal then identifies the full signed orbit residual,
including zero and repeated words. MovingOrbitNormal is precisely
the all-fixed-depth arithmetic estimate on these source receipts,
and forward/backward transport in both directions. actualEndpoint
composes constructive decimal apartness -> padded total source
receipt -> actual moving orbit estimate -> PiDecimalNormal.
Source-written, no kernel acceptance. This makes the remaining
analytic target source-specific (not abstract orbit statistics).
Only the constructive apartness witness and actual moving-orbit
sublinear estimate remain as mathematical inputs to this endpoint,
in addition to proof validation. Neither supplied here.


### Executed actual source witness / moving orbit acceptance

Replaced finite cutoff addition with maximum in allAvoid; same
nesting proof, avoids artificially summing witness indices.
The reference still enumerates 4*10^L+1 boundaries (not production).
Refactored existing carry diagnostic to expose its literal
sourceWindow(n,bits,cancel) internally; original stage callback
uses n=1+floor((k+4)/41), b=k+2. No duplicated source formula.
New check_paper9_constructive_receipt_totality.js consumes that
callback. For L=0..3 exact common midpoint pos* gaps at n (stage
2*n) are verified for EVERY candidate p/10^L, then strict window
avoidance and padded later avoidance independently checked.
The bounded diagnostic doubles n until a finite common gap succeeds;
does not claim all-depth termination. Receipt: {"boundaryWitnesses":4448,"avoidances":4448,"paddedAvoidances":4448,"windows":38,"rows":[{"L":0,"n":8,"stage":16,"late":16,"failed":3,"prefix":"3","rootBits":18},{"L":1,"n":32,"stage":64,"late":65,"failed":5,"prefix":"31","rootBits":67},{"L":2,"n":1024,"stage":2048,"late":2050,"failed":10,"prefix":"314","rootBits":2052},{"L":3,"n":4096,"stage":8192,"late":8195,"failed":12,"prefix":"3141","rootBits":8197}],"sourceCarry":8160,"normalityProved":false,"allDepthApartnessProved":false}.
The actual signed-reflection orbit diagnostic now compares the
whole moving-quotient digit chart to original digits and all
888880 actual count cells on the same source horizons.
Previous 888880 forward and 888880 reverse cells
rerun. No normality inference. No CI or native kernel execution.


### 1 December — single-boundary constructive totality (P0 shared)

New BishopPiDecimalSingleBoundaryTotalityExact supersedes exponential
allAvoid as actualFamily producer, retaining the older proof as a
reference. At original stage k=4L+L, 2^k>=10^L so width<=one decimal
cell. With p=floor(10^L lower), the upper is STRICTLY below (p+2)/10^L.
Direct exact upper comparison admits p if possible. Otherwise only
boundary (p+1)/10^L can be ambiguous. Query constructive apartness
at that ONE actual rational, transport to a common nested stage,
and admit p or p+1 via exact rational cell uniqueness. No enumeration
of 4*10^L boundaries. Original stage/root padding is preserved.
Source-written, kernel pending. This is a bound on number of
apartness queries, not a bound on the cost of constructing the
one witness or an assertion of an efficient irrationality measure.
Actual pi normality still needs the original moving-orbit estimate.

Single-boundary exact diagnostic {"direct":65,"widthChecks":65,"forced":42,"lower":22,"upper":20,"allDepthApartnessProved":false,"normalityProved":false}; forced narrow
source windows resolve on both sides, using the original exact
arithmetic source callback. No proof of universal apartness.
P0 retry-only comparator consumes the same cell geometry; see P0
roadmap and Docs/support/reference/Paper9RetainedCellRetry20261201.json for executed GMP acceptance.


## 1 December — quantitative totality and deepest-receipt reuse

Re-audited master indexed owners, #1529 d8956bb9ba274e40734bb5ff136c014dd9b38dda
and #1291 c68b44f37c89b54d9ba0b5ef18ab4753c7dd5f04 as relevant
donor heads; no exhaustive claim about all PR branches. Original global
acceptance already provides sameReal, allRaw and allExpanded at source
level; do not construct another pi. The exact external quantitative
donor is Kurt Mahler, On the approximation of pi (1953),
https://ems.press/books/dms/252/4986 : |pi-p/q|>q^(-42) for positive
integers p,q>=2. At decimal d>=1 the gap is >10^(-42*d);
p=0,1 are trivial using pi>3. Not a claim about digit frequencies.

BishopPiDecimalEffectiveReceiptExact: coarsen retains all original
DeepReceipt fields, uses existing strict upper coarsening and exact
dropDecimal readback. QuantitativeGap explicitly asks for the signed
Mahler gap on the original native real (including p=0,1). excludes
uses original lowerMember/upperMember and vendored Bishop additive
order/embedding to rule out any boundary in a window of width<=gap.
Choose original stage cap(d)=baseStage(42*d)=210*d, reuse cellWidth
without a new real convergence proof. The lower quotient's successor
cannot lie in the interval, so direct rational strict comparison
admits at that stage. Depth zero reuses depth one. boundedFamily and
effectiveEndpoint attach to the existing normality BIDI. This is
a conditional explicit stage bound, not a proof of Mahler in Agda.
The remaining analytical transport is the actual quantitative signed
gap from the classical theorem to this precise carrier, or native
proof of it. Native kernel not run. Production uses adaptive stages,
not this deliberately oversized cap. No normality or speed claim.

Deepest-receipt coarsening now has a literal production consumer:
paper9_gmp_native_certificate --batch receipt-path|- depth...
uses one deepest original admitted window, one decimal conversion
and non-owning string views for shallower floor hashes. Optional
deepest receipt preserves the existing schema and is byte-identical
to a single-depth receipt at 100 digits; no trace in batch mode.
33,153 exact quotient/readback controls and three refusals passed.
Native proof coarsening remains uncompiled. See P0 receipt
Docs/support/reference/Paper9CertifiedPrefixBatch20261201.json for matched actual GMP timings.


## Remaining mathematical min-cut (1 December)

Do not reopen finite carrier, moving carry, or orbit-discrepancy
BIDI unless kernel replay exposes an actual defect. Original global
sameReal is source-written. Two totality routes now exist:
single-boundary signed apartness, or explicit effective Mahler gap
transport (with conservative 210*d stage). Pay either, not both.
Native validation, including actual orbit group closure, remains
separate. The pi-specific normalized joint residual remains the
genuine open normality problem. Neither irrationality, a finite
irrationality measure, finite group transitivity, nor exact finite
digit readback implies that asymptotic cancellation. Do not promise
a proof of it from existing finite geometry. Fastest certified pi
and full Monster action identification remain independent goals.


### Native-coordinate proof-input weld (1 December)

The original production batch adapter emits native-coordinate-v1,
whereas existing check_paper9_gmp_certificate_receipt.py consumes
window-v1. New paper9_native_receipt_to_agda.py strictly parses the
native schema, preserves the exact adjacent P check, converts the
literal fields to the existing replay owner, checks coarsened strict
lower/upper inequalities and every requested quotient, then emits
one original DeepReceipt and per-depth floor proof bodies using
receiptDropPrefix and certifyShadow. No new pi source or hash-based
proof admission. This offline adapter is not in the computation
hot path. The deepest literal is shared; duplicate depth requests
do not duplicate generated proofs.

Executed locally with the existing compiled GMP adapter and
byte-verified original Python replay owner: 7 native receipts at
depths 0,1,16,100,1024,4096,10000; 35 direct standalone/batch/hash
and coarsened exact floor checks; 9 generated floor bodies (bounded
small receipts); 24 malformed/tampered coordinate/status/digest/
out-of-range controls refused. Receipt Docs/support/reference/Paper9NativeReceiptBatchReplay20261201.json.
No kernel acceptance; direct source checkout from this execution
container unavailable (DNS failure). The 414-run matched campaign
is not executed here. Remaining primary gate is actual native
proof replay, not another receipt schema or arithmetic algorithm.


### Concrete original-carrier batch acceptance target

Committed literal GMP native 16-digit receipt
Docs/support/reference/Paper9NativeBatch16.receipt (blob
6a34d216c058dc39a4ffa7fd9ab898c3642fcc74) and the actual generated
DASHI/Foundations/BishopPiDecimalNativeBatchAcceptanceExact.agda
(blob afa16349b1b768eabe79baed296a2e242bd9a398). This is a real
finite original receipt, not an abstract family argument. The
locally compiled adapter admitted on its first attempt (cutoff 3,
root bits 118). Independent replay checked floors at 0,1,8,16
and generated proof bodies; kernel not run. The native module is
the next finite entry point after the existing OriginalGlobal
acceptance cone, sharing all original analytic identity imports.
If proof replay fails, repair the earliest real dependency rather
than declaring receipt acceptance. No extra normality theorem or
new analytic premise used here. P0 and normality gates unchanged
beyond completing this concrete proof-input weld.


### 1 December — literal-cross P0 proof lane (division-free coarsening)

The computed-carry native batch fixture imports the normality-side
carry and cylinder cone and asks the kernel to recompute large decimal
quotients. This is unnecessary for P0. New
BishopChudnovskyLiteralBatchCrossExact consumes the literal original
GMP quotient and the two natural cross inequalities. For big =
tail + p*10^k, tail<10^k, lowerCross/upperCross multiply and cancel
the positive scale, preserving the strict upper boundary. coarsen
uses the existing stdlib exponent product identity. bucket reflects
these comparisons through the original adaptive sameReal acceptance;
no new analytic premise and no digit division in this coarsening
route. Original computed-carry proof remains an independent route.
The new concrete BishopPiDecimalNativeLiteralBatchAcceptanceExact
uses exactly the previous committed 16-digit receipt coordinates
and gives four original Bishop bucket bodies, with literal
quotient/remainder witnesses for depths 0,1,8,16. Native source
written, not kernel-checked. This removes an avoidable dependency
of P0 on normality infrastructure, not the original analytic cone
or its acceptance. Local independent exact arithmetic diagnostic:
8,133 admitted scaled rational intervals checked; 105,243 deep
non-admissions retained; actual native 16-digit receipt independently
replayed (literal prefix ratio, adjacent source, square-root sandwich,
corners, digest and all 17 shallower depths). No Agda execution or
measured kernel speedup. No CI. Candidate campaign still unexecuted;
do not promote a performance result from source construction.

The offline native receipt emitter now supports --literal-cross with
--emit-agda: shared scale/root/prefix proofs and one deepest literal
cross, explicit quotient tails for every distinct requested depth.
Existing computed-carry mode remains unchanged. Acceptance test now
also checks the direct generated source shape. These emitter changes
are source-written; the older recorded bridge/test byte receipts
remain tied to their original blobs. No new executable test or
kernel result claimed for the modified emitter in this entry.


### 1 December — original projective trace replay / verification max-cut

Reused existing paper9_gmp_trace_to_lean.py postorder owner, not a
new source series or trace schema. Arithmetic-only read_trace
(emit=False) retains the exact leaf/contiguous join/positive gcd/
signed common-factor checks and final append, but avoids assembling
Lean expression strings. Bounds and malformed-stack rejection are
explicit. check_paper9_gmp_certificate_receipt.py now dispatches
between independently reconstructed full split and authenticated
postorder source coordinates; both consume identical strict root,
window, residual and digest checks. paper9_native_receipt_to_agda.py
--trace accepts the original optional GMP postorder file, avoids
unreduced source recomputation and repeated Python replay during
proof-input rendering. Rendered native decisions still carry the
proof obligation; external replay is not kernel authority.
New check_paper9_native_trace_replay.py compares both lanes and
both emitted proof bodies, verifies no full split call on trace
lane, and tests coordinate tampering on the committed 16-digit
receipt with a reference-generated exact trace. Optional actual
GMP binary path exercises its own native trace. Source-written;
execution receipt separate. Trace serialization and checking costs
must be measured separately from fastest digit computation; do
not assume this beats full-split replay for all precisions.


### Executed original trace / full-split agreement

All four Python scripts, original GMP C++ source, native adapter,
header and committed small receipt were reconstructed locally and
git hash-object matched the pinned remote blobs. The original
adapter compiled with g++ -O3 -std=c++17 -lgmpxx -lgmp -lcrypto;
warning only in unused renamed main. Executed the committed test
under 90s timeout, first fixture alone and then with actual native
binary depths 100,1000,10000,100000. All 5 cases / 29 requested
depths agree between full split and postorder, both proof emission
routes produce identical source text regardless of replay path.
Explicit monkeypatch refuses any full split invocation on trace
lane; passed. 42 coordinate and malformed trace mutations refused.
At 100k the trace is 7,214,876 bytes, full split 0.7003s vs trace
replay 0.8256s, one observation, excludes trace emission and receipt
serialization. At 100,1k,10k also slower in single measurements.
Keep full split default; trace provenance optional. No production
speed or kernel replay claim. 16-digit trace reference-generated
against actual committed GMP receipt; four larger traces emitted
by original binary. Receipt Docs/support/reference/Paper9NativeTraceReplayBidi20261201.json.
No CI. Direct GitHub DNS unavailable in container; Agda/Lean absent.
Full 414-run candidate campaign remains unexecuted; candidate
contract audit attempted but tool-call limit prevented completion.


### COMP6h — deterministic midpoint / retained-factor proof witness

Original GMP adapter now optionally accepts digits receipt trace
--compact-trace. Existing midpoint source tree and original leaf
formula determine topology, signs and all unreduced coordinates.
Retain only positive cancellation factors, in deterministic
postorder: P9GCD1 magic, big-endian u32 cutoff, per merge u32 byte
count (zero denotes unit, not zero factor), canonical unsigned
big-endian factor. No separate proof authority, no stochastic check.
Existing read_trace auto-detects; exact divmod of signed left P
and positive right Q, positivity, bounded factor lengths, no
trailing data, original final adjacent step and exact coordinate
binding through existing receipt checker. The local common-factor
identity follows algebraically from the divisions; no duplicate
raw products required in this replay lane. Same Lean tree text
and both Agda emitters. Legacy textual trace and ordinary no-trace
computation remain unchanged semantically. Compact trace still
requires a second source traversal to emit; no single-precision
hot-path speed claim. Native proof replay remains unexecuted.

Executed original GMP adapter locally (g++ -O3 -std=c++17 -Wall
-Wextra, GMP/OpenSSL), three rotated independent-process samples
per mode at 16,1000,10000,100000 digits. 36 emission runs, 36
source replays; all receipt bytes equal within precision; 26
distinct requested depth slots agree across all three routes;
both Agda generators and Lean trace expressions identical. 27
truncation, malformed factor and coordinate-binding controls
refused; guard against full-split calls passes in compact mode.
At 100k trace size 7,214,876 -> 62,461 bytes (99.13% reduction);
replay medians full/text/compact 753.674/886.902/631.897 ms.
Emission medians 130.809/244.828/162.132 ms. Sum of separate
medians 884.483/1131.730/794.029 ms (not median combined runs).
No promotion to default based on four depths / three samples.
Keep full split for no-trace workflow; compact is preferred
candidate when explicit projective provenance is requested.
Raw measured values and local source hashes in Docs/support/reference/Paper9CompactTrace20261201.json.
No CI or native kernel. Existing 414-run candidate campaign still
pending; this cut is proof-witness throughput, not fastest claim.


### COMP6i — fused admitted compact trace, executed

The existing compact P9GCD1 codec now has an optional
--compact-trace-fused producer in paper9_gmp_native_certificate.cpp.
One private optional stream per attempt, same existing traceSplit
midpoint and signed exact merge, original adjacent step and original
strict root/window/floor checks unchanged. On admission publish
that exact buffer; no second source tree. On refusal discard the
buffer before retry, no destination file touched. No trace stream
constructed on the ordinary path; the old post-admission compact
mode remains a matched comparator. Buffer and publication copy
are extra memory, not yet RSS-measured. This is not atomic two-file
publication on I/O failure; the invariant tested is no publication
before arithmetic admission. Test-only compile guard/cap do not
change ordinary production schedule. Traversal counters exclude
the constant adjacent leaf.

Compiled local GMP and checked 10 matched pairs (3 each at
1k/10k/100k, 1 forced retry at 10k); receipts and compact traces
byte-identical within every pair, independent full split and
compact replay agree at all four cases. One-attempt traversal
counts 2 -> 1. Forced guard -32 produced two attempts, counts
3 -> 2 with one rejected buffer discarded. One-attempt-capped
binary returned failure without changing either preexisting
destination. Legacy no-trace stdout/receipt exact equality at
0,16,10000 and batch hashes/receipt equal for 0,16,1000 against
prior compact binary. At 100k median independent process wall
155.394 -> 134.869 ms; 10k 10.004 -> 9.982 ms, 1k 4.503 ->
5.254 ms. Not universal dominance; keep both modes. No single
precision no-trace speed or kernel speed claim. All raw samples
and executed blob fingerprints: Docs/support/reference/Paper9FusedTrace20261201.json. Local compiler
warns only about unused renamed original benchmark main.
No CI; native kernel and full 414-run candidate campaign pending.
Next first-attempt geometry: use the same original split algebra
for a compact producer with no redundant common-factor products
(checked by independent replay), and compare end-to-end time,
memory, and explicit publication safety; do not promote without
matched physical receipts.


### 1 December — normality completion boundary re-audit (COMP6j)

Recovered existing finite acceptance, signed source carry, de Bruijn
marginals, Mathieu orbit count/mass BIDI, moving-prefix readback,
single-boundary totality and conditional effective 210*d cap. The
original normality diagnostic receipts explicitly set normalityProved
false. MovingOrbitNormal remains a premise of actualEndpoint and
effectiveEndpoint; finite orbit transitivity and exact source
retention do not supply an asymptotic bound. No missing replacement
carrier. Original sameReal is source-written; native kernel pending.
Next mathematical cut: prove signed boundary gap transport on the
original real, then a pi-specific joint signed residual estimate for
all fixed m,w (or an equivalent Haar selector). Preserve k/time,
zero, sign, repeated observations and path in any reduction. Do not
infer cancellation from finite de Bruijn or Mathieu cardinality.
Fastest certified pi independent; COMP6j optimizes the exact source
producer for both consumers. No normality proof or new execution.


### COMP6k — shared exact source path for normality observations

The new optional midpoint DAG reuses only canonical indexed source
subtrees across cutoff repair. This is a cost/path reuse donor for
original moving source observations, not an asymptotic estimator.
Neither cache hits nor signed source identity establish cancellation.
The existing actualEndpoint/effectiveEndpoint premises remain
unchanged. Retain actual signed word refinement residual and zero
modes; P0 and normality remain separate acceptance lanes.


### Network decision weld — COMP6l (SOURCE ONLY)

Donor PR #1560 8ef965c8227dd6b425661d61c258e3b5a981756b.
BishopPiDecimalNetworkBoundaryExact exposes proof-bearing signs,
retains both unresolved negative tests, proves mutual exclusion,
absorbing sign and eventual resolution from existing apartness.
Single-boundary receipt producer reused. No new real or oracle.
BishopPiDecimalNetworkNormalityExact reuses actual countEnd,
gapDirected, absDiffBound, and moving-orbit BIDI. Conservative
B+1 one-step bound covers depth zero. Block bound and two-half-
budget checkpoint cover give intended native transport to normality.
The cover supplies each sufficiently late N=M+t, with
2(q+1)|D(M)|<=M and 2(q+1)(B+1)t<=M. No checkpoint estimate
for pi asserted. TailRegion is an invariant proof on the literal
horizon successor; fromRegions transports its all-horizon safety
to original DecimalNormal. Both routes use Moving.backward on the
original certified family. No cross-branch imports, no kernel run.
Remaining: actual constructive apartness and pi-specific invariant
acquisition or checkpoint cancellation. Native source only.
COMP6l adaptive GMP repair now shares the network-directed
principle, retaining complete root for radical-only repair.


### Actual signed source-block coface and cancellation audit (1 December)

Reused exact fetched check_paper9_decimal_source_carry.js blob
7f2ca06b52dd6ee1719a9d4e988cb6f2e049b2a4 and its existing moving
quotient callback. No new digit source. New block audit composes
adjacent disjoint intervals of word STARTS (words may cross a block
boundary), retains exact counts and both signed channels B*C, N.
D(I+J)=D(I)+D(J); kappa=(|D(I)|+|D(J)|-|D(I+J)|)/2 is nonnegative
integer cancellation. Absent words retained via their negative mass.
Exact JS tool execution: 324492 counted diagnostic checks, original
8 cross, 8160 carry, 24456 source-window observations; 24 actual
rows at depths 32..4096 and three negative controls. At deepest
prefix widths 1,2,3 root L1 respectively 1928,51110,1566680 and
max word gap 376,1805,7906; paired canceled units 35900,379850,3306566.
Receipt records each scale and total. Periodic decimal de Bruijn
order 2 control at N=4000 has root L1=0 at m=2 but 7200000 at m=3;
all-zero control m=1 root L1=72000. Thus exact finite cancellation
or lower-depth full saturation is not all-depth asymptotic cancellation.
This is a pathwise mass balance, not a probabilistic fit.

New BishopPiDecimalSignedBlockExact source bodies use original
countEnd, Network.gapAdd and existing checkpoint cover; contiguous
block count, append, merge, partition budget and transport through
original Moving.backward. No kernel execution. The exact remaining
analytic obligation: for each fixed m,w,q, produce cofinal disjoint
source block covers with 2(q+1)*sum |D(I)| <= total length at the
checkpoint and the existing short-gap half-budget. Or show actual
paired cancellation saturation: L1=2(B-1)N-2*sum kappa, hence
L1/N -> 0 iff sum kappa/N -> B-1. The saturation statement is an
exact reformulation, not proof; a certificate requires a source-specific
lower bound on matched mass beyond finite observations. Existing
Mathieu and de Bruijn inverses may transport such a bound but cannot
supply it from finite group symmetry. Next investigate source-specific
matched carry blocks rather than another generic observer. No CI,
GMP timing or normality promotion. Prior donor attribution retained.


### Ranked uniform-pack matching and actual unmatched mass (1 December)

Parent 25e4ba2a052cdaf17274eb54152f3ee8b2e8c3c0. Recovered
FiniteUniformBijectionTransportExact and Collatz aligned-block donors;
these transport uniform reference mass, not temporal pi occupancy.
Use actual moving quotient callback of unchanged source carry owner
(blob 7f2ca06b52dd6ee1719a9d4e988cb6f2e049b2a4). At fixed width
B=10^m, k=min_w C_w, U=N-B*k. Each rank r<k has one actual start
per word; remaining ranks are residual. Every start reopens exactly
once by (word, occurrence rank) and its position. D_w=B*excess_w-U.
A bottleneck word proves optimal complete-pack count, not an optimal
short-span pairing. For B>=2: U<=max|D|<=(B-1)U and
2U<=sum|D|<=2(B-1)U, since the negative gaps sum to half L1,
one gap is -U, all gaps sum to zero. Thus U=o(N) iff normality
at fixed width; no claim that rearrangement creates cancellation.
Actual finite JS execution: 1504748 counted checks, 24 rows at
32..4096, exact original source 8 crosses/8160 carry/24456 windows.
Deepest width 1 k=372,U=376; width 2 k=27,U=1395; width 3
k=0,U=4094 (absent word 304). Global vs width-1024 independent
block unmatched 376 vs 596, 1395 vs 2795. Periodic order-2 control
U=0 at width 2, U=4000 at width 3. Interleaved and clustered
identical single-digit mass both U=0, rank pack max span 10 vs 901:
matching coverage alone does not imply bounded path cost. Full
receipt Paper9RankedSourceMatching20261201.json. New native
BishopPiDecimalRankedMatchingExact constructs actual count total,
finite minimum, excess mass and bottleneck; intended forward/reverse
transport through existing moving endpoint. Uses conservative B+1
factor in native bound including width zero. Source-written only;
no kernel/GMP/CI execution. Remaining genuine analytic payment:
for every fixed m, actual source minimum count = N/B - o(N), or
an explicit constructive lower bound on uniform matched packs.
No inference from finite uniformity or from relabeling time indices.
Next search actual carry dynamics for quantitative lower occupancy
(e.g. return-time discrepancy or uniform block coverage with
sublinear aggregate unmatched mass); no more equivalent endpoints
without a new bound or falsifiable source-specific hypothesis.


### Literal signed carry returns and zero-padded lag energy (1 December)

Reused original source callback, additive fourth argument exposes the
immutable exact admitted raw window (no original arithmetic change).
Actual joint residue event: delta=(10^h-1)r_j mod d, t=B*r_j mod d;
word equality iff B*delta+t<d OR B*(d-delta)<=t, disjoint signs.
Necessary near-return is not sufficient. Derive noncyclic padded
centered-vector V_H = B[NH(B-1)+2 sum_{h<H}(H-h)(B K_h-(N-h))].
With W=N+H-1, H^2||D||^2<=W V_H and B U^2<=(B-1)||D||^2.
Therefore B H^2 U^2<=(B-1)W V_H: a genuine finite occupancy bound
using lag events, not the global minimum. See Docs/proofs/Paper9DecimalCarryReturnEnergy20261201.md for mathematical proof and exact analytic obligation.
Cyclic wrap cap comparator was vacuous; zero-padded CENTERED vectors
remove that artificial cost, not padding digits with zeros. Preserve
all signed bias including negative and exact zero. Finite diagnostic
246415 counted checks, 24 actual rows, 4 controls; full
integer receipt committed. No kernel, CI or GMP timing; no normality
promotion. Need actual source-specific weighted joint return estimate
V_H/(N H^2)->0 for growing H<=N at each fixed width. This is the
next analytic payment, not another endpoint or near-return heuristic.


### Conditioned signed return energy, actual Mathieu covariance and fixed-lag route (1 December)

Parent 54180e8f6931d58004b213e52c659d276ebb7687. Reuse exact
moving source owner fb680848ea29464304cfdc7d54a6b020a50eaaba and
literal Mathieu action owner (additive partition callback only).
Actual first three orbit size partitions [10], [10,90],
[10,90,90,90,720]. New exact diagnostic 452188 counted checks,
24 original rows, five controls, reference interval count checks
6669. Reconciles previous Vlin at every shared scale. For each
word retain scalar lag energy E_w, two truncated endpoint masses,
negative part T_w, and actual orbit within/between cross term.
H*U<=max T_w and T_w^2<=W*E_w. For H=256 at 4096 digits:
width1 old aggregate 60.05%, scalar 24.87%, one-sided 12.70%,
actual 9.18%; width2 aggregate vacuous 647.86%, scalar 96.24%,
one-sided 42.86%, actual 34.07%. H=1024 one-sided 9.69%/34.43%.
Width3 absent word: all unmatched, bounds cannot improve.
One-sided bound uses local counts; no claim of independent
arithmetic estimate. Pair-only quadratic upper counts plus
complement lower bound separately verified, generally loose.
New native BishopPiDecimalOneSidedWindowExact writes finite
convolution total and directed bottleneck bound, kernel pending.
Proof doc Paper9DecimalConditionedReturnEnergy20261201.md includes
exact scalar and orbit covariance formulas, pair-only quadratic,
reference half-open interval counts and short-lag overlap condition.
New substantive weakening: for fixed width, enough to show actual
limsup_N K_h/N<=1/B at each FIXED h>=m, then take H->infinity
AFTER N (short lags cost O_m(1/H)); no uniform growing-H estimate
required. Word-specific analogous pair-only route. These are
explicit upper occupancy bounds for literal fixed rational interval
unions, not the whole modular orbit. No pi-specific bound established.
Retain both orbit components and cross covariance; no assumption
of group/time equivariance. Next attack fixed-lag source interval
upper occupancy itself, not further generic endpoints. No CI,
GMP timing or kernel execution. All attribution boundaries retained.


### COMP6m — quantitative rational separation and square-only source return observer

Independent of P0 bundle/throughput cut 61529f112857. New proof
Docs/proofs/Paper9QuantitativeSeparationAndSquareReturn20261201.md
adapts Niven's classical polynomial-integral argument quantitatively:
for r=a/b in [3,4], even n=2(8b)^2, explicit polynomial F,
0<1/(2n!)<=I<1/2 and |I-2F(0)|<=M|pi-r|, integer F(0).
Hence |pi-r|>1/(4n!M), M=(n+1)(2n)!(a+b)^n4^(2n).
This is a constructive rational separation budget mathematically,
not a kernel-accepted Bishop term. Use exact width and rational
comparison to produce signed Avoid witness, reuse single-boundary
admission; native trig/integral semantics and inequality weld
remain unpaid. Horribly loose cap; adaptive production unchanged.
Retain sharper conditional Mahler owner and existing Lean route.
No fabricated proof inhabitant. Also new square-only fixed-lag
source observer: exact sqrt of integer quotient for ordered
adjacent series corners, coarsen inclusive integer prefix ranges,
count periodic return predicate by block/congruence arithmetic.
No dyadic root approximation needed in this diagnostic. Exact
JS execution 1084894 checks, 32 cutoff rows; original 8 cross,
8160 carries, 24456 windows reproduced. 4096 digits n=73,147,
220,294: width1 lag1 forced/possible 100/3161,196/2207,
281/1257,374/374. Explicit unresolved tail, no assumed return.
Full square admission exact finite return counts; partial upper
bounds remain weak. Actual fixed-lag limsup upper estimate is
still open; no normality promotion or further generic endpoint.
No CI/kernel/GMP benchmark. Attribution Niven prior art separate.


### COMP6n — finite polynomial separation route and sharp return-range obstruction

Parent 5428cce2ce3cb8368adf1bfa9f1599a76ccf9e8f. Recovered concrete
Round11 trig, native product/modulus, global sine-sign compiler,
quantitative cubic and finite mesh owners. New mathematical proof
Docs/proofs/Paper9FinitePolynomialSeparationAndSharpReturnRange20261201.md
avoids general derivative/series interchange, integration/FTC/MVT:
finite G_J=F' S_J-F C_J, exact G'_J=f S_J-F e_J; coefficientwise
primitive and binomial finite mesh comparison, first M->infty for
fixed J then J->infty. Lower bound 1/(3n!) sufficient for previous
1/(4n!M) separation. Original atan-Cayley phase values and actual
native polynomial/mesh and tail proof bodies still outstanding; no
kernel inhabitant. Exact source interval-return extrema: lag digit
comparison bits after a fixed prefix independently selectable;
return is m-run of true bits. Both extrema constructed and reopened.
Decompose inclusive interval into <=18L+2 prefix cylinders. Executed
1,615,283 checks; 270 brute force fixtures; 456 original cases, only
11 improve prior independent bounds. Deepest lag1 width1 unchanged
[100,3161],[196,2207],[281,1257],[374,374]. Interval-only bound is
sharp, unresolved tail not paid by joint constraints; actual source
information beyond enclosure required. Do not add another equivalent
normality endpoint. No CI/kernel/GMP timing, no normality claim.


### COMP6o — actual factorial Horner suffix and scaled separation arithmetic

Literal M_i factorial multinomial, H_n=C^(n-1) S_n; H_(n+1)=C H_n+(-1)^n M_n(A+Bn). Exact suffix because 10^3 divides C, binary exponent 18, quinary 3. Legendre v2(M_i)=3 s2(i), strict term valuation difference -15-3v2(i); exact reduced denominator v2=18(n-1)-3s2(n-1).
Native BishopChudnovskyFactorialHornerSuffixExact source-written affine
splice and factorization; original cross ratio finite tested, native
bridge pending. Exact 4194 checks at 69 cutoffs, original source
8 cross/8160 carry/24456 windows. Low-residue controls distinguish
real-order cylinder. No asymptotic occupancy estimate inferred.
Scaled Niven finite coefficients and primitives 22712 exact checks,
42 cases including n=128,512, Taylor through J=32. Native
mesh/positivity/tail and phase weld remain. Proof doc
Paper9FactorialHornerSuffixAndFiniteSeparation20261201.md. No CI,
native kernel, new GMP timing or normality promotion.


### Whole-system re-audit closure cut (1 December)

See Paper9WholeSystemClosure20261201.md for endpoint-backward dependency
ledger and source-vs-acceptance gates. Correct stale phase gap: actual
BishopOriginalMachinCayleyEndpointExact.originalFive/original239/
originalQuarterEquality/originalFirstZero already source-written.
New BishopPiNivenOriginalPhaseExact instantiates concrete source
phase and quantitative sine lower x/3. New BishopPiNivenFiniteCoefficientExact
constructs scaled Niven coefficients and finite-support recurrence
for F''+F=f; remaining native finite evaluation/mesh/inequality
and explicit signed gap transport not claimed solved. New factorial
HornerSourceWeldExact reuses original sign, binomial factorial
identity and fracAddEdge to write original-prefix equality.
New modular factorial/peeled diagnostic 4557 exact checks, 2415
modular checks, 414 corrupt odd units rejected, 50 corner pairs.
Real-order quadratic residual is distinct from low-radix residue;
normality requires an actual asymptotic source estimate. No CI,
kernel or physical benchmark this cut. Preserve prior donor receipts.


### Closure continuation — finite signed polynomial mesh and real-order cross

Reconcile latest concurrent cache-budget, cross-precision and SPV source
work; retain 7c4294d8fcee one-division peeled cut, no device claim.
BishopPiNivenFiniteMeshExact reuses actual powerDifferenceFactorisation,
originalPowerQuotientSecondOrder and sourcePowerSecondQuotientMonotone.
Writes finite coefficient evaluation, exact signed increment and
second remainder, absolute compact-radius bound and summed finite mesh
endpoint error; actual scaled Niven coefficient/adjoint lists instantiated.
Correct orientation of cubicSineLowerFactors in phase weld. Still need
actual coefficient derivative/product/primitive identification, endpoint
integer/reflection, compact factorial tails and positivity sum limits;
no inhabited apartness term. Source-written/uncompiled.
BishopPiRealOrderSquareResidualExact writes signed ring identities for
square carry, arbitrary radix threshold and adjacent reciprocal cross.
For F=10005*(426880*10^j)^2, R=F Q²-T² x², R'=F Q'²-T'² y²,
R'T²-RT'²=F(Q'T-QT')(Q'T+QT')+T²T'²(x²-y²). On common cylinder
x=y only the signed original series edge remains. At radix B, next
word w iff B²R >= T²(2xBw+w²) and strict successor threshold.
No fresh sqrt needed for each word, but per-digit cost may be worse
than block split. Executed exact JS audit 85891 checks, 14 original
cutoff/horizon rows (32..2048), all admitted deep prefixes match;
partial n=74 at L=2048 shares 1050 depths, 1048 forced two-digit
words, 999 unresolved. Full n=148 2047 forced. This is direct actual
source coupling, not new statistical evidence of normality. For
fractional part f of positive square quotient, R/(T²(2x+1))
= f-f(1-f)/(2x+1), error <=1/(4(2x+1)); no asymptotic frequency
bound follows. Need uniform source-specific cancellation beyond
finite cylinder enclosure. No CI, new physical benchmark or kernel.
