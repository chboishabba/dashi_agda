# Sudoku exact spectral distribution and separator geometry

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
