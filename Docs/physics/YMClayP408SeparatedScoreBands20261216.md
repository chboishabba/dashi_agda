# P.408 · Two spatial score insertions on the periodic Wilson transfer

16 December 2026 · Johl Brown / DASHI, ChatGPT-assisted · #1589 at
269873d7. Continue [RMS9–11](YMClayP408RadialMarkedStress20261216.md),
[MC1–5](YMClayP408ModularScore20261214.md),
[EC3](YMClayP408ElectricClusterCut20261214.md),
[PM14–20](YMClayP408PhysicalMarkedScore20261215.md) and
[the current cut](../roadmaps/YMClayP408CurrentCompletionCut20261215.md).

Prior work includes the [Wilson action](https://doi.org/10.1103/PhysRevD.10.2445),
[Lüscher transfer](https://doi.org/10.1007/BF01614090), spectral
flow as motivation for moving off-band matrix elements to a change
of basis ([Bachmann et al.](https://arxiv.org/abs/1102.0842)),
finite geometric sums and standard Schatten Hölder and matrix calculus. No gapped path
or locality theorem from spectral flow is used. The two Wilson
derivatives, bounded rotations, time summation and signed subtraction
below are DASHI deductions. Retain Bałaban, donor, JMD and reviewer
credits under the [attribution policy](../SourceAttributionPolicy.md).

**Result.** For the homogeneous spatial derivative in RMS11 one can
confine every separated bulk insertion through order two to jumps
of at most 2/N in log transfer energy, where N is the *whole* period
in rows. A single second-order insertion and explicit marked derivatives
keep the eliminated transitions. All rotations are bounded at fixed
mesh with polynomial costs, even on the infinite physical slice space.
The time sums can then be collapsed to one operator per blank arc,
with a static approximation of prescribed accuracy. This gives no estimate
on the sign of the remaining signed response.

## SBd1 · Split the original periodic trace

At a fixed s on the PM path let K be the positive injective physical
transfer, Z=Tr K^N, N even. Keep the original Haar projection, spatial
boundary, temporal coupling, physical clock and mark placements.
Use the full spatial trace score A (or negative deficit), so that
K(s+t)=exp(tA/2) K exp(tA/2). An additive scalar is allowed if used
consistently. Set S=K^(1/2) and

    T(t)=S exp(tA) S,   T(0)=K,   T'=S A S,   T''=S A² S.

This follows in the periodic trace by writing K(s+t)=V V*,
V=exp(tA/2) S and moving the split to V* V. A slice multiplication
H(t) has marked row V* H(t) V. More generally a literal marked path
kernel H(t) of width w between two nonempty blanks is replaced by
V* H(t) V of width w+1 and each adjacent blank loses one half step
per end, hence one step between two marks. Indeed
(V V*)^d=V T^(d−1) V* for d≥1. The same identity works between a
mark and its reflected adjoint. This does not resolve a path mark
into a slice observable. Use the actual two kernel derivatives,
including interior score and any PM18 mark transport. Finite-cutoff
differentiation under the integral follows from bounded scores and
the admitted differentiable marks. All trace identities below use
ordinary derivatives in t at zero. For τ=4s ∂_s use
τ²=16s² ∂_s²+16s ∂_s.

## SBd2 · A bounded rotation with no minimum level spacing

Scale K to norm one by a constant fixed during differentiation.
Write h_i=−log λ_i for its energies. Partition into intervals
I_p=[pρ,(p+1)ρ), p≥0, 0<ρ≤1, with spectral projections P_p.
Let Nbr retain blocks |p−q|≤1, so ||Nbr B||≤3||B|| by the three
block diagonals. Near blocks include degeneracies and every pair
straddling a bin boundary with difference below ρ. Set F=Nbr A.
For far blocks only define

    Q_ij = sqrt(λ_i λ_j) A_ij/(λ_i−λ_j),   Q_near=0.
    D_ij = λ_j A_ij/(λ_i−λ_j) on far blocks, zero otherwise.

Q is skew. The expression D=S⁻¹ Q S is used only as matrix entries
or one block row at a time. Uniformly in p,

    ||P_p D|| ≤ C ||A||/ρ.                                      (1)

Indeed for q≥p+2 the coefficient is Σ_{k≥1}(λ_j/λ_i)^k.
On the entire right tail each summand factors into left and right
diagonal multipliers with norm product ≤exp(−kρ). On q≤p−2 use
−Σ_{k≥0}(λ_i/λ_j)^k. Sum the two geometric bounds. This avoids
asserting boundedness of an infinite triangular truncation.

Here is a useful stronger estimate. For any array B of bounded block
rows with sup_p ||P_p B||≤b, let G(B) multiply the far entries by
sqrt(λ_i λ_j)/(λ_i−λ_j) and kill near blocks. Then

    ||G(B)|| ≤ C b/ρ.                                          (2)

For an input x, separate the two tails of each row. On the right,
the expansion with exponents k+1/2 bounds the pth output norm by

    b Σ_{k≥0} (Σ_{q≥p+2} exp(−(2k+1)(q−p−1)ρ) ||P_q x||²)^(1/2).

Take the l² norm over p by Minkowski and interchange nonnegative
sums. The coefficient is at most
Σ_{k≥0} [exp((2k+1)ρ)−1]^(−1/2) ≤ C/ρ by the integrable decreasing
function bound (or split at kρ=1). The left side is identical in
norm. This constructs the bounded operator directly, regardless of
multiplicity or arbitrarily high common energy. In particular
||Q||≤C ||A||/ρ. No inverse transfer is applied to physical vectors.

## SBd3 · All separated high jumps move into one insertion or a mark

Define the Hermitian array

    B = A² + D(A+F) + (A+F)D*,
    C = Nbr B,    R = G(B).

Products with D use (1) on the left or its adjoint on the right.
The block entries are well defined. Apply (2) to A² and D(A+F),
and G(Y*)=−G(Y)* to the last term, giving

    ||C||≤C₀ ||A||²/ρ,    ||R||≤C₀ ||A||²/ρ².

For the first inequality take three block diagonals and use (1).
R is skew. Rotate **every** row and mark with the same unitary
U(t)=exp(tQ+t²R/2), using U(t) T(t) U(t)* and similarly on marks.
All rotated factors still give exactly the same periodic trace.
The first two derivatives of the rotated blank are

    T'+[Q,K] = S F S,
    T''+[Q,T'+S F S]+[R,K] = S C S.                            (3)

The first identity follows entrywise. Before [R,K] the second
left side equals S B S entrywise since S⁻¹ Q S=D and Q*=−Q.
The last commutator cancels every far block. Only the bounded
operators in (3) are needed. The derivatives exist in trace norm
since S is Hilbert–Schmidt and Q,R are bounded. The rotated marked
block J=V* H V instead has derivatives

    J₁=J'+[Q,J],
    J₂=J''+2[Q,J']+[Q,[Q,J]]+[R,J].                           (4)

These generally carry large jumps. Freezing Q and R at the expansion
point is exact for this Taylor calculation. No derivative of a sharp
spectral projector and no changing identification of physical states
is required. Even if a bin boundary is crossed as s varies, the
assembled derivatives equal the original smooth quantities pointwise.

The near insertion is not obtained by simply filtering both scores.
For each eigenvector,

    C_ii = Σ_near |A_ik|²
             + Σ_far (λ_i+λ_k)/(λ_i−λ_k) |A_ik|².               (5)

In particular, for any real summable diagonal weights w_i the far
part of Σ w_i C_ii combines into a sum over unordered pairs with
coefficient (w_i−w_k)(λ_i+λ_k)/(λ_i−λ_k). This is nonnegative for
increasing weights in λ, including λ^N/Z. There is no such ordering
for a difference of normalized marked densities. The summation is
absolute by the far separation, bounded A and summable weights.
For a two-level test λ=(1,r), A off-diagonal with ones, levels far,
F=0 but C=diag(1,−1)(1+r)/(1−r). The exact second log partition
derivative is N (1−r^N)(1+r)/[(1+r^N)(1−r)]. Thus deleting all
large jumps without (5) would lose a leading term. Taking a
separation just above ρ shows the 1/ρ scale in C is necessary.

## SBd4 · The normalized two-score calculation

Use an unnormalized signed trace sum L_P for P=E,M (M=D+E/4),
combining the actual BC5 placements and orientations at the same Z.
Use PM18's constant ε>0 and set H_P=L_P+ε Z. There is no independent
vacuum derivative to estimate since the regularized ratio is H_E/H_M.
For each trace, including ε Z, compute:

* The first derivative replaces one blank by S F S or one mark by J₁.
* The second derivative replaces one blank by S C S or one mark by
  J₂, plus twice the sum over unordered distinct positions of the
  two first replacements, with their literal cyclic order.

Sum with the original signed coefficients before evaluating

    ∂² log R_BC5 =
       H_E''/H_E − H_M''/H_M − (H_E'/H_E)² + (H_M'/H_M)².       (6)

Both subtractions are necessary. In particular an independent factor
multiplying all traces, however rapidly it changes, cancels exactly.
The s derivative of a mark is included in (4), even if the spatial
score also hits its support. This is the homogeneous sum in RMS11.
It does not describe two independently prescribed local variations
by discarding the commutators at the ends of their intervals.

Take ρ=1/N. Every pair of distinct blank replacements is now a pair
of jumps below 2/N in absolute log difference, and a single blank
second replacement obeys the same restriction. With physical mesh a
the width in energy units is 2/(Na). This restricts differences at
the score insertions only. It neither restricts absolute energies
nor puts the mark on a vacuum band. Costs in (3)–(4) are polynomial
in N and ||A||. The cut depends on the complete fixed physical period
before mesh removal. Do not trade a later large-period limit for
a uniform small bound on (4) or (5).

## SBd5 · Sum the two positions inside an arc

Take an unmarked arc of m≤N steps. For a banded array Y denote by
Y[t] the entrywise multiplier (λ_i/λ_j)^t Y_ij. This definition
requires no global negative powers. Put t_j=j−(m−1)/2 for
j=0,...,m−1. After factoring S^m on both sides, the first and
second derivatives of the rotated arc have exact middle operators

    P_m = Σ_j F[t_j],
    W_m = Σ_j C[t_j] + 2 Σ_{j<k} F[t_j] F[t_k].                (7)

The sign of t_j uses j blank rows on the left. Multiplying out
reconstructs every original integer power. An empty arc has both
operators zero. In particular

    W_m−P_m² = Σ_j (C−F²)[t_j] + Σ_{j<k} [F[t_j],F[t_k]].

The ordered residue is a commutator. The term F² only cancels
algebraically in this one-arc expression, not against the squared
scalar averages of (6).

For exact evaluation put g_m(x)=Σ_{j=0}^{m−1} exp(jx) and
x=log(λ_i/λ_k), y=log(λ_k/λ_l). The middle product for i,k,l
uses the scalar coefficient

    exp(−(m−1)(x+y)/2) [g_m(x+y)−g_m(y)]/(exp(x)−1).

At x=0 use g_m'(y), retaining the exponential prefactor.
At both zero the coefficient is m(m−1)/2. For one position use
exp(−(m−1)x/2) g_m(x). Thus no quadratic enumeration of insertion
times is necessary even at degeneracies. Contributions from different
arcs use their two P operators, and a mixed arc and mark uses P_m
and J₁. These formulas cost spectral operations, with no claim of
polynomial complexity in spatial volume.

## SBd6 · Static reduction with a controlled price for contacts

Here is a stronger consequence for the full normalized expression.
For mρ≤1 there are dimension-independent bounds

    ||P_m−mF|| ≤ c m³ρ² ||A||,
    ||W_m−mC−m(m−1)F²|| ≤ c m³ρ ||A||².                      (8)

Indeed on each adjacent block subtract the midpoint of the union of
its energy intervals from both generators. The remaining norms are
≤ρ. Differentiating the two bounded exponentials gives derivative
bounds c_k ρ^k ||Y|| for |t|≤m and k=0,1,2 after summing three block
diagonals. Since Σ t_j=0 the single sums have second-order error
c m³ρ² ||Y||. For the ordered double sum, the first derivative
estimate gives c m³ρ ||F||². This proves (8), using the 1/ρ cost
in C. The second-order cancellation in the first line is necessary
when multiplying by J₁ or by an exact normalized first derivative.

For clarity, assume each literal split marked block of length d has
its unrotated zeroth through second derivative bounded by B Z^(d/N)
in Schatten N/d norm, with operator norm at d=0. This holds with
polynomial B for polynomial sums of products of bounded slice
multiplications with polynomial caps and derivatives, by factoring
all original K powers and using Schatten Hölder. It holds also at
the corresponding subexponential caps of RMS4 when the product
expansions satisfy those caps. For arbitrary path kernels retain
their actual EC3 norms. A sup bound on a general path integrand
alone is not this Schatten estimate. Take B≥1. The two derivatives
in (4) then cost at most c B (1+||A||)^j ρ^(−j) times Z^(d/N)
for j=1,2. Assume a bounded number of marked blocks and arcs per
trace and use the actual absolute coefficient sum for linear
combinations. For H_P/Z≥ε, the error in (6) from replacing **only**
the two arc operators by their static values in (8) is at most

    polynomial(N,1+||A||,B,coefficient sum,1+ε,1+ε⁻¹) ρ.       (9)

To verify, divide each trace by the same base Z without differentiating
that fixed divisor. Hölder with exponents N/d and 2N/m on the two
outside S^m factors cancels exactly Z. First derivative errors cost
a polynomial times ρ², second derivative errors cost a polynomial
times ρ, including P_m error next to J₁. Products from two distinct
arcs cost at most a polynomial times ρ². The exact and static first
derivatives cost at most a polynomial times 1/ρ, so the difference
of their squares still costs a polynomial times ρ. The undifferentiated
denominators are unchanged. This proves (9) without any bound on
the inverse of an intermediate D or E. Standard scalar conversion
to τ² adds only polynomial factors on the stated path.

For polynomial inputs any prescribed algebraic error is possible with
ρ a sufficiently small fixed power of a and polynomial contact costs.
For superpolynomial accuracy set L=log(1/a), ρ=exp(−L^(7/4)).
This absorbs even exp(O(L^(3/2) log L)) product caps. The resulting
rotation costs grow faster than powers and remain exp(o(L²)).
Do not apply a locality estimate to the rotated marks. The bounds here
are direct trace estimates at fixed physical period and separation
before later limits. In particular one must retain cancellations
among potentially very large terms of (6). No numerical conditioning
claim follows. At ρ=1/N use the exact (7), not a small-error
assertion for (8).

## SBd7 · Pressure cancellation on the surviving near blocks

For the unmarked trace the preceding calculation admits a sharper
check with no costly rotation at a mark. Write p_i=λ_i^N/Z and
μ=Σ p_i A_ii. Then exactly

    ∂² log Z =
      N Σ_i p_i C_ii − N² μ²
      + 2 Σ_{j<k} Σ_{i,l} p_i exp((t_j−t_k) log(λ_i/λ_l)) |F_il|².

Cyclically start at the first gap to obtain the same formula for any
choice of origin. The last term and the near piece of (5) together
are the ordinary near susceptibility. In the far sum the two orders
give N(p_i−p_l)coth(log(λ_i/λ_l)/2)|A_il|² per unordered pair.
For the static approximation the pressure becomes

    N² Tr[p (F−μ I)²] + N Σ_far,unordered
                (p_i−p_l) coth(log(λ_i/λ_l)/2) |A_il|².

The near error is O(N⁴ρ² ||A||²) since the two weights differ by
at most C Nρ times their sum, which pays the odd term. Both displayed
static terms are nonnegative. This does not permit using either
separately to dominate (6). In particular a completely independent
spectator contributes to log Z and to each log H_P in exactly the
same way. The cancellation is an identity before any sign test.

The next quantity to extract is the signed difference of the **marked**
weights multiplying (5), including off-diagonal near blocks. The
ordinary monotonicity proof only uses thermal populations. The actual
BC5 weights have two marked histories and both normalized squares.
No common relative midpoint margin has been deduced.

[Local checks](../../scripts/check_ym_separated_score_bands.py) test
the rotations, arc sums and normalized traces independently of the
analytical estimates.

## SBd8 · Extract the marked weight before bounding the return

For every blank slot in every trace in H_P cyclically write the
trace with a variable replacement as Tr(S Y S T_rest). Accumulate
the trace-class matrices S T_rest S with the actual signed coefficients
divided by H_P at the base point. Subtract the M result from the E
result, take the Hermitian part and retain only near blocks. Denote the
result by W. This includes the two ε Z terms with their own denominators.
Then the whole single blank contribution to (6) is Tr(W C).
There are no derivatives of the weights in this assertion. The
normalized squares and (4) remain in (6).

For a slice mark J=S H S split into two positions with n,m blank
rows between them, the diagonal weight on i before the final E,M
subtraction can be read directly. For each signed summand
c Tr(K^n J K^m J*) the numerator contribution at index l is

    Σ_{ij} c λ_i^n λ_j^m |J_ij|² (n 1_{i=l}+m 1_{j=l}).

It is n,m here, not n+1,m+1. Moving either marked half row into
the weight double counts part of (4). The ε term adds ε N λ_l^N.
Consequently the diagonal far return has the signed population
differences of (5) with exactly these weights, including both arcs.

For the full coherent version put
V_ij=(λ_i+λ_j) A_ij/(λ_i−λ_j) on far blocks and zero elsewhere.
Then D=(V−A+F)/2 and

    C = Nbr( F² + [V,A+F]/2 ),
    Tr(W C) = Tr(W F²) + Re Tr(W V (A+F)).                   (10)

The two orders in the commutator are essential. This removes
the entire would-be far A² contribution as a separate cost.
For finite spectral sums the last term also equals
Tr([A+F,W] V)/2. With infinitely many levels interpret this last
form by common spectral compression, never by assuming V bounded.
Indeed V has row bound C ||A||/ρ by (1), so Nbr(V(A+F)) is bounded
by 3C ||A||²/ρ. Its compressed version converges weakly by entrywise
row convergence and this bound. Trace pairing with the trace-class W
therefore converges. In particular the trace in (10) means the near
pairing. Exact cancellation for a commuting weight in finite matrices
does not require diagonalizing the marked density.

A useful refinement keeps only the noncommuting part in a finite
energy window. Let P be a finite union of whole initial bins, and
compress all three arrays W,V,A+F to P. In that compression the
last term in (10) is bounded by

    (C ||A||/(2ρ)) Σ_{p in P} || [P(A+F)P,PWP] P_p ||_1,

where the subscript 1 denotes trace norm. This follows by summing
the block rows of PVP against the indicated columns. Boundary
commutators must be kept when taking limits. This bound is optional,
and no mesh-uniform estimate on its column sum is assumed.

Finally, the near response weight is genuinely signed even for
positive-entry transfers. The checker evaluates (10) with commuting
multiplication marks and scores in the original site basis and
exhibits both signs of the **complete** single blank difference.
The next calculation is to combine this commutator with the two
orders of the marked derivative (4) on the same weight. Treating
(10) alone as a lower bound would also fail the spectator test.

## SBd9 · Combine the two mark orders with the blank return

For literal slice marks the return in (10) can be summed with its
marked counterpart without separating matrix elements of an unbounded
triangular operator. First work on finite spectral compressions with
the same bins. Factor

    P(t)=S⁻¹ U(t) S exp(tA/2)=M(t)^(1/2) W(t),
    M(t)=P(t)P(t)*,     W(t) unitary.

Here W(t) denotes a polar factor only within this section. In the
compressed test algebra use S exp(tA/2) H(t) exp(tA/2) S even if
the compressed A and H fail to commute. From (3),
M(0)=I, M'=F, M''=C. Since P'=D+A/2,

    W'=V/2,   W''=V²/4+L,
    L=skew(P'')−(F V+V F)/4,
    P''=S⁻¹ (R+Q²) S + D A + A²/4.

Here skew(X)=(X−X*)/2. These follow by the product rule and
(M^(1/2))''=C/2−F²/4 at the identity. Set

    H₁=H'+[V,H]/2,
    H₂=H''+[V,H']+[L,H]+[V,[V,H]]/4.

Using {X,Y}=XY+YX the two middle operators for the rotated mark are

    S⁻¹ J₁ S⁻¹ = {F,H}/2+H₁,
    S⁻¹ J₂ S⁻¹ = {C,H}/2−[F,[F,H]]/4+{F,H₁}+H₂.               (11)

Thus the weight of the **entire** linear C return is obtained in
SBd8 by including marked slots as well, replacing S T_rest S there
by {H,S T_rest S}/2 at that slot. Use H* for reflected slots and
take the Hermitian part of the total as before. For diagonal C this
assigns exactly one extra row to each of the two marked gaps in
the numerator count of SBd8. With this allocation the pressure and
marked terms are on the same N rows. Evaluate the resulting (10)
before bounding. The remaining second contact at a mark is exactly
J₂−S {C,H} S/2, with the **bounded** formula (4) for J₂.
The unbounded intermediate inverse powers in (11) are unnecessary.

For the original slice remove the compression by full bins increasing
to infinity at fixed mesh. Bounded compressed A,H and their adjoints
converge strongly. The Q rotations converge strongly by compression.
For R, each fixed finite input block has a uniformly summable squared
output tail by (1) and the exponential block decay in (2) applied to
each bounded B block. On fixed blocks B converges by the row formulas
and strong convergence of A and F. Thus R converges strongly, as
does C by its finite band. The outer S factors give trace norm
convergence in (4), including commutators, by Hilbert–Schmidt
approximation. The weighted C return and the bounded grouped
remainder consequently converge. No infinite-space claim is made
for the separate L or nested V commutators.

As a check, in the special finite case of isolated eigenvalues with
only the diagonal retained, F_ii=A_ii and
(C−F²)_ii=Σ_{k≠i} coth(log(λ_i/λ_k)/2) |A_ik|².
The latter equals the second derivative of log λ_i under the split
path by twice differentiating its simple eigenvalue equation. In
(11) the commutator −[F,[F,H]]/4 cancels the second-order excess
from averaging two endpoint exponentials inside a marked row.
Ignoring it would assign an extra (A_ii−A_jj)²/4 to a transition.

## SBd10 · A signed result on an isolated transition, and its limit

In that finite simple case write g=log(λ_i/λ_j)>0, b the BC5 spacing.
If only this pair and its reverse carry velocity throughout a smooth
parameter interval, then E/D=4 sinh²(bg/2) independently of the
amplitudes, pads and partition. This assertion is unregularized.
Combining both mark orders and differentiating gives

    (log(E/D))'' = b coth(bg/2) g''
                   − (b²/2) csch²(bg/2) (A_ii−A_jj)².

The first term includes the strictly positive direct repulsion
2 b coth(bg/2) coth(g/2) |A_ij|² from this pair. All remaining
levels k enter g'' with the signed difference of their two coth
terms. In particular coupling the lower eigenvalue λ_j to a
smaller λ_k can reduce g. Even in two dimensions the net sign
can change. Use the positive matrix [[1,d],[d,1]], 0<d<1,
diagonal score A=diag(1,−1) and the same multiplication mark.
Under the congruence by exp(tA/2),
cosh(g/2)=cosh(t)/sqrt(1−d²). At t=0 one has g'=0 and g''>0.
At t=2d and sufficiently small d the curvature is negative.
Indeed at t=d x, 4 sinh²(bg/2)=4 b² d²(1+x²)+O_b(d⁴) with
two x derivatives on compact sets by the integer Chebyshev
polynomial for cosh(bg). Thus d² times the curvature at x=2
tends to −6/25. The mark has nonzero transition since d>0. The checker
also tests both signs in the full regularized single return of
SBd8. A positive pair contribution alone supplies no witness floor.

For multiple pairs an extra term survives even before regularization.
For positive differentiable contributions d_i to D and f_i d_i to E
on a finite stable support, put p_i=d_i/D, q_i=f_i d_i/E,
u_i=(log d_i)', v_i=(log f_i)'. The exact second derivative is

    Σ q_i v_i' + Σ (q_i−p_i) u_i'
       + Var_q(u+v) − Var_p(u).

This identity follows by differentiating the two normalized sums.
At zeros or collisions use (6) directly. The next calculation is
to control the difference of the two transition variances and the
outside-level term on the **actual filtered marked** distributions.
The finite simple example cannot replace the uniform bin estimates
or justify dropping the regularizer on a last passage.

## SBd11 · Bound the variance difference without inverse transition gaps

Use the actual regularizer in (6). At each parameter the unnormalized
M contributions are m_i=d_i(1+f_i/4)≥0, where d_i includes the
unnormalized D weight and f_i=4 sinh²(b g_i/2). Include the unmarked
ε Z as one extra component with ratio 1. The corresponding E
contributions are r_i m_i with

    r_i=4 tanh²(b g_i/2),       0≤r_i≤4.

This is also valid at a vanished gap by continuation of the ratio.
Write p_i=m_i/Σm, R=Σp_i r_i, q_i=p_i r_i/R. On a PM last passage
1/4≤R≤1/2 the density q/p is at most 16 including the unmarked
component. For a finite smooth stable support define u=(log m)',
v=(log r)' with v=0 on the regularizer. Let I=Var_p u and
J=b² Σ p_i (1−r_i/4)² (g_i')² over physical components. Then

    E_q[v²]=4J/R,
    −I ≤ Var_q(u+v)−I ≤ (2 sqrt(I)+2 sqrt(J))²/R − I.          (12)

Indeed (r_i')²/r_i=4b²(1−r_i/4)²(g_i')². Center u at its p mean
and use the L² triangle inequality under q. Thus a small gap does
not itself cause an inverse-gap loss in the variance term.
For the simple spectrum g_i' is the difference of diagonal scores,
so J≤4b² ||A||². I still contains actual mark and population motion.
At isolated component zeros the derivative of a log weight need
not exist. For smooth amplitudes m_i=||z_i||² one has the bound
I≤4 Σ||z_i'−α z_i||²/Σm for any real α by centering and Cauchy
on the positive support. Additional second derivatives at zeros
belong to (6), not to a log formula on a changed support.

A sharper **one-sided** estimate follows by retaining the subtraction.
Use U=u−E_p u. Since Var_q(u+v)≤E_q[(U+v)²], on r_i<R one can
maximize (r_i−R)U_i²+2r_i U_i v_i+r_i v_i² over U_i. For any
0<θ<1, the part with r_i≤θR therefore contributes at most

    4 b² Σ_{r_i≤θR} p_i (1−r_i/4)² (g_i')² / [(1−θ)R]

to the upper bound on Var_q(u+v)−I, independently of the
population velocities there. Keep the other terms with the same
global center. This removes the positive variance cost of arbitrary
amplitude velocities on the slow side of the instantaneous mean
when their gap velocities vanish. It does not control the negative
direction or the population accelerations. An analogous removal
for a lower bound fails already with v=0 and large opposite U on
two equal slow components. The next estimate is the remaining
signed population acceleration combined with the outside-level
return in (5) on the same marks. The actual common BC5 bound,
continuum correspondence and independent acceptance remain open.
