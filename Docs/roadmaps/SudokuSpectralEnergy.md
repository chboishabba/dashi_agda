# Sudoku exact spectral distribution and separator geometry

**Ownership correction (2026-12-08):** All Sudoku native work belongs in this DASHI formal-and-bridge lane, `experiments/sudoku-native` (package `dashi-sudoku`), not SensibLaw. SLR PR #88 is closed unmerged with zero changed files. Migration commit `15b9dfcf63ef387339fb5d29733e3fe98b8d3f33` preserved all 16 original blob hashes. Historical SLR references below are provenance only, not active dependencies. No sibling game-kernel or SLR integration is planned. No CI. Native and kernel acceptance remain open.


**Current controlling cut:** [SudokuWholeGeometryP0.md](SudokuWholeGeometryP0.md). Squarefree boundary convolution is the complete finite nonlinear receiver; generic phase search and uniform perceptron margin are no longer product correctness prerequisites. Historical proof bodies/receipts below remain separate from compiler acceptance.


Owner: Johl Brown / DASHI, for the present coordinate decomposition and
integration. Classical exact cover, tensor Fourier analysis, ANOVA/Möbius
inversion, Hall matching, and Sudoku fish rules are prior art. This is not
a claim that Sudoku energy formulations themselves are new.

## Whole operator

For box order n≥1, side m=n², carrier N=n⁶=m³, let each axis be Z/n.
Observer masks in axis order (row-high,row-low,col-high,col-low,digit-high,
digit-low) are 15,51,60,53. A marginal A_T sums over the complementary
two axes. Its adjoint replicates the marginal along those axes; hence
A_T* A_T=m P_T where P_T is conditional averaging on the retained axes.
On a product Fourier character with frequency vector a, P_T is identity
if supp(a)⊆T, zero otherwise, by the finite geometric character sum.
Thus the four P_T commute, A* A=m Σ_T P_T, and eigenvalue m k(S) occurs
on every active frequency support S, where k(S)=#{T:S⊆T}.
Its multiplicity is (n-1)^|S|. Sum over the 64 subsets; collect powers of
t=n-1 to obtain five multiplicities:
d0=6t³+11t⁴+6t⁵+t⁶;
d1=7t²+12t³+4t⁴;
d2=2t+7t²+2t³;
d3=4t+t²;
d4=1.
All sum to n⁶, including n=1, with eigenvalues 0,m,2m,3m,4m.

## Exact integer energy (proof)

For a Boolean field x, z=mx-1; A1=m1, so Az=m(Ax-1).
Orthogonal decomposition yields E=||Ax-1||² = Σ_k k||Π_k z||²/m.
For subset S write B_S=n^|S| Σ (marginal_S z)²=N||P_S z||².
Tensor contrast spaces for active support U⊆S are mutually orthogonal,
and their sum is exactly ran(P_S); hence B_S=Σ_{U⊆S} W_U.
Use ascending-subset Möbius recursion W_S=B_S-Σ_{U proper subset S} W_U.
Only subsets contained in at least one observer need evaluation; all
their proper subsets are also observable. W_kernel=N||z||²-Σ_visible W.
Then E=Σ_S k(S)W_S/(mN). This is exact integer arithmetic with no FFT
roundoff. SLR spectral_energy implements this reference; optimization
to shared hierarchical reductions and existing Fourier #1576 remains open.
The frequency-support grouping is independent of the choice of primitive
characters; it does not uniquely determine x or the individual phases.

## Critical negative controls / exact affine residual

For a compatible partial selection of s distinct candidates, each covers
four distinct fibres, so E=4(m²-s), regardless of which compatible
candidates were chosen. Every legal selection has ΔE=-4. Thus bare
scalar energy cannot rank alternative legal selections at equal depth.
The uniform fractional x=1/m is a zero-energy relaxation; Boolean
membership is indispensable. All complete valid solutions have zero
observable energy and identical total kernel energy because their
Boolean count is m². Therefore the five band masses alone cannot recover
the board or distinguish clue-compatible from clue-incompatible solutions.

Let C be the selected set, R the live candidates, and b the uncovered
constraint indicator. The actual remaining problem is A_R y=b with
y Boolean. The affine subspace solution is y=y0+ker(A_R) if consistent.
Full-carrier spectral decomposition remains an exact preconditioner and
energy identity after zero-extension; A_R* A_R is the compression of
A* A to R, not in general diagonalized by the same Fourier basis.
For any left-null witness v with A_R* v=0 and <v,b>≠0, infeasibility is
certified, and the squared real least-squares residual is at least
<v,b>²/||v||². Finite-field analogues certify integer infeasibility but
do not imply a real energy bound. Actual exact dual acquisition and
incremental rank/phase recovery remain open; no uncharged oracle.

## Multi-unit separator

For a fixed digit, uncovered row-digit fibres are left vertices, uncovered
column-digit fibres right vertices, live (r,c,d) candidates edges. Every
compatible completion gives a bijection since every row and column must
contain that digit once. Existing Hall deficiency and tight-set receiver
therefore applies to the whole digit slice. A matched/closed alternating
set recovers arbitrary fish-size exclusions. The native implementation
uses the same trail, dirties the digit slice on each candidate removal
and restoration, and preserves the original box constraints. No phase
identity between pairwise matching and full three-way feasibility is
assumed. Next row/box and column/box projected matchings, and actual
joint boundary relations beyond their marginals.

## Receipts and gates

Executed locally: scripts/sudoku_spectral_probe.py, orders 2,3,4, 12
Boolean fields each, exact integer marginal/energy identity; one valid
zero-energy grid each. Direct numerical A A* eigenspectrum check for
orders 2,3 (rounded within 1e-8), consistent with analytical multiplicity.
Agda source SudokuSpectralEnergy contains zero-energy magnitude receiver
and closed numerical fixtures. The generic tensor inner-product theorem
is mathematical source here, not a kernel-checked Agda proof.
SLR #88 contains source-written integer spectral API and separator mode,
including source-written rollback/fish and baseline-comparison tests.
Rust and Agda unavailable locally. Earlier reports of Hall, incidence and
joint-mask execution have no independently visible tool receipt in the
preceding conversation; retain scripts but do not promote their stated
counts until actual execution is evidenced. No CI, no performance or
polynomial-complexity claim.


## Reconciled earlier controls

An additional independent local Python reproduction executed in this turn:
all 331776 row-permutation boards (288 exact covers); all 65536 Hall graphs
(37823 feasible, 27713 deficient, 30380 contracted, 89088 removed);
1024 joint masks (690 feasible, 334 infeasible, 917 productive, 17818
removed), exact completion preservation and reverse-neighbourhood checks.
Counts agree with earlier stated results. This is a local reproduction,
not proof of execution at the earlier date, native Rust, or a kernel receipt.


## Masked affine / exact phase acquisition cut

For every residual A_R y=b, every original row weight w gives the necessary
equation (A_R^T w)·y=w·b over Z and after reduction over F2/F3.
Reduce [A_R | b | I] by invertible row operations; the last block carries the
actual original weights. The independent native receiver does not trust the
eliminator: it recomputes coefficients from the four incidences and the
right side from uncovered rows. Let H0={0}, H_{i+1}=H_i ∪ (H_i+a_i).
Induction gives exactly the residues of independent Boolean choices for the
row. If rhs is absent, no completion exists. To certify y_j=v, fix the
opposite value and prove rhs absent. Prefix/suffix residue sets implement
the same test in O(k p²) for k nonzero row terms, p=2 or 3.
SudokuMaskedAffineReceiver proves the abstract reachable-sum, opposite-
value and pairing obstruction receivers; concrete field/finite matrix
distributivity and implementation correspondence remain open.

For p=3, x+y=0 forces both false, x+y=2 forces both true. Over F2 these
two constraints alias. This is a declared Boolean consumer distinction,
not an identification of modular elimination with complex Fourier.
For a contradictory row, lift modular weights to centered integers and
independently test A_R^T w=0 and w^T b ≠ 0. Only on success admit the real
energy bound (w^T b)^2/(w^T w). A modular witness alone only excludes
integer/Boolean solutions. Centered lifting is incomplete for real duals.

Retain at most 32 original equation seeds in native search. On another
residual, zero covered-row weights in the local view (not in the seed),
recompute coefficients and rhs, and derive a fresh exclusion. Old
deductions are not transported by assertion. Every such equation is a
linear combination of the new authoritative residual equations, so this
works across sibling branches and rollback. Cache row visits use the
cumulative field allowance; no full dynamic factorization yet.
The versioned DSMC wire encodes prime, deduction and original weights.
Independent replay needs the exact current live/uncovered mask. This
does not certify that the mask arose from the original clues.

### Exact complex-character phase receiver

For n=3, write omega²+omega+1=0 and F(x)_k=Σ_i x_i omega^(-k·i)
on C3^6. In Z[omega], represent a+b omega by (a,b); multiplication
by omega maps (a,b) to (-b,a-b). Six tensor radix-3 butterflies compute
F using only integer additions and rotations. Orthogonality gives
F*F=729 I. The exact linear Sudoku constraint is F(x)_0=81 and all
other observable character coefficients zero. The exact Boolean
receiver is inverse numerator in {0,729} with zero omega component
at every coordinate, equivalently F(x)*F(x)=729 F(x) under unnormalized
DFT. Check clues and the original board independently after inversion.
A candidate toggle changes all phase coordinates by ±omega^(-k·i);
inverse toggles exactly reverse it. Native phase API implements this
reference, not a search producer; delta cost O(729*6) versus full
butterflies O(729*6), so no speedup is inferred. See Fourier #1576 for
future shared compiler integration; no sibling authority imported.

### Local controls actually executed (this turn)
- Earlier incidence/Hall/joint counts independently rerun: 331776/288,
  65536/37823/27713/30380/89088, 1024/690/334/917/17818 respectively.
- Spectral: 36 exact Parseval comparisons and numerical eigenchecks for 2,3.
- Masked affine probe: 512 masks, 32768 checked original row combinations
  per field. F2 1558 contradiction rows, 6060 forced coordinates, 335
  centered real duals; F3 2050, 8101, 1613 respectively. Reopened equation
  seeds: 2044 checks per field, 89 and 116 productive. Counts are row/
  coordinate events, not distinct puzzles or guaranteed improvements;
  infeasible masks allow vacuous deductions. All checked against the 288
  board oracle. Probe masks have all fibres uncovered; selected-state
  transport and native trace replay remain to be executed.
- Exact phase: 32 roundtrips, 160 direct character checks, 192 relative
  toggles; fractional zero-energy and non-Boolean unobserved phase
  perturbation rejected by inverse receiver.
Local independent scripts, not native Rust or Agda execution.

### Remaining P0
Native compiler/kernel acceptance; full clue-to-terminal trace replay;
incremental sparse factorization and phase/row-coordinate transport;
real dual completeness and true phase/convolution producer; stronger
joint three-way separator beyond pairwise matching; costed comparison
with DLX/SAT and generalized hard cores. No uniform polynomial claim.


## Constructive affine projection and signed box dual (2026-12-08)

Let P_T average on the complement of retained mask T. P_T P_U=P_{T∩U}
by product averaging. Therefore K=∏(I-P_T) is self-adjoint and idempotent,
with range equal to the joint nullspace, and Q=I-K projects onto the
observable space. The affine nearest-point map is x0+K(x-x0), x0=1/m.
The eleven distinct nonzero inclusion-exclusion terms (mask, sign) are
(15,+),(51,+),(3,-),(60,+),(12,-),(53,+),(5,-),(49,-),(1,+),(52,-),(4,+).
This is an exact spectral projector without a numerical eigensolver.

For integer fixed-point z=S*x-S/m, the numerator N Qz is computed as
Σ sign*n^|T| marginal_T(z), N=n^6. Every intersection T is contained
in an original observer U; replicating its term onto the U rows gives
an explicit integer row weight w with N Qz=A^T w. Zero weights on
covered rows before using the current residual. No spectral magnitude
is promoted to a proof. For live coordinates a=A_R^T w, b'=w^T b,
any Boolean or real-box completion must satisfy
L=Σ min(a_i,0) ≤ b' ≤ U=Σ max(a_i,0).
Fixing y_i to v replaces its interval by the singleton a_i*v.
If the opposite value is impossible, the Boolean value is forced.
If b' is outside [L,U], gap=dist(b',[L,U])>0, and Cauchy-Schwarz
gives ||A_R y-b||² ≥ gap²/||w||² for every y in [0,1]^R.
This is stronger in scope than requiring an exact left-null witness:
a may be nonzero. It is not an unconstrained-real inconsistency claim.
SudokuSpectralBoxReceiver supplies the oriented finite offset-width
proof body; the signed integer adapter and full projector theorem
still need kernel formalization.

Native fixed-point producer alternates this projection (rounded at
S=4096*m) with clipping and the authoritative live/fixed mask. It
independently checks signed integer interval deductions, then proposes
a per-cell Boolean maximum, checked against original Sudoku and fixed
selections. Stagnation or budget exhaustion is unresolved, not UNSAT.
construct_projected is a branch-free witness/contradiction/unresolved
API; solve_projected retains exhaustive alternatives and orders them
by scores or a verified proposed board. No uniqueness from a proposal.
Current native producer uses one deduction at a time and caps order at
4 and each projection call at 64 rounds; not a complete phase solver.

Actual independent local NumPy controls executed:
- 24 integer projector idempotence, kernel annihilation and original
  row-weight identities (8 each at orders 2,3,4).
- 512 seeded fixed/live masks, 308 with compatible completions;
  139 certified contradiction, 300 coordinate-contraction outcomes
  (235 feasible), 16 verified complete proposals, 57 unresolved.
  1661 coordinate events over these masks; 2785 projection rounds.
  Every admitted deduction checked against all 288 4x4 solutions.
- Classic 9x9 puzzle: batched certified deductions and a verified final
  proposal, no search branches, 27 calls/611 rounds, 44 selections and
  29 explicit exclusions (besides conflict removal). Single-deduction
  independent variant: 60 calls/988 rounds, 32 selections/27 exclusions.
- Hard 9x9 control: no certified deduction or witness after 64 rounds.
The retained probe reproduces the batched campaign; single-deduction
variant was separately executed locally. No Rust compiler, Agda kernel
or exact committed-byte probe execution receipt. No performance claim:
ordinary singleton closure solves the classic fixture more cheaply.

Next controlling cut: sparse shared marginal contraction and incremental
reopening of projected fields; retain true joint phase constraints beyond
the convex relaxation; measure productive acquisition on hard cases,
prove signed integer/native correspondence and independent full trace
replay. The fixed-point loop is not a convergence proof or a uniform
polynomial solver.


## Conditional nonlinear moment and product-simplex dual cut (2026-12-08)

For Boolean residual y, multiply A_R y=b by y_j. The rank-one moment
M=y y^T obeys A_R M=b y^T, M_jj=y_j, and M_ij=0 for conflicting
candidates. The complementary conditional moment is (1-y_j)y=y-M_:j.
These are necessary lifted equations, not a claim that first/second
moments alone characterize Boolean rank one. Classical Boolean moment
lifting / Sherali-Adams linearization and perceptron separation are
prior art. The current acquisition visits one conditioned literal at
a time rather than materializing the dense pair matrix or performing a
full hierarchy. It is not a direct convolution-phase solver.

For any weight w, let a=A_R^T w, beta=w^T b. In the product of one-hot
uncovered cell simplices, the support function is
h(w)=sum_q max_{i in U_q} a_i; its lower endpoint similarly sums minima.
This is exact because the cell groups partition the live candidates.
For every compatible completion, beta<=h(w); beta>h(w) certifies
infeasibility even of the conditioned real simplex relaxation.
The positive squared residual lower bound is (beta-h(w))^2/||w||^2
for this residual and product-simplex domain. This contains the
independent-coordinate box receiver's upper bound as a weaker bound
on the larger cube. Other observer families also partition candidates.

Integer producer: initialize w=0; choose a cell-wise maximizing one-hot
vector v, so h(w)=w^T A_R v; if w^T b>h(w), return the exact integer
certificate. Otherwise set w <- w + (b-A_R v). On covered rows keep
weights zero. Let D={b-A_R v: v ranges over all cell choices}.
If 0 is outside conv(D), strict separation supplies a unit u and
delta>0 with u^T d>=delta for every d in D. Let B=max_{d in D}||d||.
At every failed round w^T d<=0, so ||w+d||²<=||w||²+B²; after t failed
updates, u^T w>=t delta and ||w||²<=t B². Thus t<=B²/delta².
This is a finite-margin convergence argument for infeasible real
product-simplex residuals, not a uniform polynomial margin bound.
If the relaxation is feasible no strict witness exists; budget stops
are unresolved. The lifted Boolean problem can still be infeasible
even if every one-literal real relaxation survives.

Native Sudoku conditional.rs acquires a positive or negative literal
hypothesis, closes singleton fibres on a private residual, then seeks
an EmptyFibre or CellDual endpoint. Independent replay derives the
hypothesis mask, verifies every singleton before selecting, and computes
the final inequality with i128 arithmetic from original incidences.
Only then does the parent trail admit the opposite Boolean literal.
No hypothetical state is committed to the parent. solve_conditioned
tries inexpensive singleton refutations first, then capped dual
acquisition, retaining exhaustive fallback and a cumulative trial+round
budget. This is bounded single-literal probing, not free search or
incremental moment factorization. Certificate struct is standalone
but full path serialization and independent native binary execution
are still open. Hypotheses and repeated snapshots must be charged.

Actual local independent Python execution in this turn:
- 128 seeded 4x4 masks (77 feasible), 2048 literal hypotheses, checked
  against the complete 288-board oracle. 1154 singleton refutations,
  894 unresolved, 228864 dual rounds, zero extra dual refutations.
  No invalid deduction; these controls do NOT demonstrate a dual gain.
- Hard 9x9 fixture, root singleton closure 24 fixed / 216 live.
  Exact rational parent relaxation witness: denominator 12, candidate
  613 (zero-based r8c6 digit2) has numerator 11. LP only proposed this
  rational vector; original integer incidence equations and box bounds
  were independently verified. With candidate 613 true, singleton
  trace [605,74,209,433,34] leaves 171 live and no empty fibre.
  Integer dual in 803 rounds: beta=0, h=-6, squared norm=35322.
  Hence the Boolean endpoint is impossible with positive conditional
  energy gap 36/35322. Independent cell-mask DFS confirmed the
  fixture has exactly one solution (2232 recursive calls under the
  independent order), and r8c6=5. Direct gradient control did not
  find a certificate in 64 rounds. The 30 candidates incident to
  binary fibres gave no positive-literal dual within 1024 rounds each;
  the productive 613 candidate is outside that shortlist.
- These are independent algorithm experiments, not compiled Rust,
  kernel verification, or an end-to-end performance result. The
  retained probe combines the executed controls and explicit rational
  witness; no exact committed-byte execution receipt is claimed.

Next P0: sparse retained marginal sums, normalized witness/condition
transport, complete two-polarity joint constraint propagation and
separator correlations, sharper margin acquisition, benchmark with
all trial/round/scan/replay costs, native and kernel acceptance,
and complete clue-to-terminal independent certificate replay.
