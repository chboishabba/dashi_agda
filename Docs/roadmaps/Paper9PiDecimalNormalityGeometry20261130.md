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
