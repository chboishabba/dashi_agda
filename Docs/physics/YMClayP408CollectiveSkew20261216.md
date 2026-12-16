# P.408 · Collective polar moments and a marked low-frequency window

16 December 2026 · Johl Brown / DASHI, ChatGPT-assisted · #1589 at
7679f96a. Use [SP1–10](YMClayP408SharpPolarIncrement20261216.md),
[PI1–6](YMClayP408PolarIncrement20261214.md),
[CC8–12](YMClayP408CollectiveContact20261214.md),
[SBd1–11](YMClayP408SeparatedScoreBands20261216.md) and the
[current cut](../roadmaps/YMClayP408CurrentCompletionCut20261215.md).
[Wilson](https://doi.org/10.1103/PhysRevD.10.2445),
[Lüscher](https://doi.org/10.1007/BF01614090), the SU(2) and Bessel
inputs credited at SP1, the classical Hadamard commutator formula,
Hölder and Schatten interpolation are prior mathematics. For context
on reversible chain displacement see [Naor, Peres, Schramm and
Sheffield](https://arxiv.org/abs/math/0410422). No stationary-chain
estimate is imported for the closed Wilson history. The following
moment extraction and marked estimates are DASHI calculations. Keep
JMD, donor and reviewer credits under the [attribution policy](../SourceAttributionPolicy.md).

## CSK1 · The estimate

Keep exactly the finite periodic defining-SU(2) actor and the original
UV moment assumptions of SP1, including the temporal Haar projection,
nonaliased faces, β≥2, 0≤s≤β and the admitted even N. Use
h=β^(−1/2), d=√(1+s), k=hd, σ=h/d. Let O=Σ c_p O_p with arbitrary
real coefficients at a spatial slice. On the electric midpoint let

    T=C^(1/2) O C^(−1/2),    A=T−T*,    Ψ=W^(1/2),
    W=UρU*,    ρ=K^N/Tr K^N,    C^(1/2) M=U K^(1/2).

We prove, for every fixed positive integer n,

    ||A^n Ψ||_HS ≤ C_n (σ ||c||₂)^n,
    ||O(x₁)−O(x₀)||_(2n) ≤ C_n σ ||c||₂.                        (1)

In particular for every fixed 2≤r<∞,

    ||W^(1/r) A||_(S_r) = ||A W^(1/r)||_(S_r) ≤ C_r σ ||c||₂.    (2)

This removes the coefficient ℓ¹ loss in SP4 equation (8) at all
fixed positive pad fractions. At isotropy the increment estimate
has matching lower order even for higher moments by SP1 and Jensen.
No uniformity in moment order, sub-Gaussian tail or bound on an
unweighted inverse transfer is claimed.

## CSK2 · Local Lie words before the collective sum

Normalize ||c||₂=1 until the end. Work on the raw product as in
SP1, with physical W. For a fixed finite list of faces let
T_p be its individual conjugations. For any product of iterated
commutators in T_p,T_p* of lengths r_i≥2 its norm on Ψ is at most

    C_R σ^R,    R=Σ r_i.                                       (3)

The faces may repeat or overlap. Here are the details since a
triangle estimate on arbitrary T_p words would lose powers when
s is small. Apply the finite-precision SP4 polynomial expansion
on the union of the faces, of bounded size for fixed R. Each
d² T_p or d² T_p* has the same multiplication part d² O_p
and a remainder with a factor k. After that factor is extracted
it is a finite polynomial word in the scaled coordinates
X_{p,a}=d (U_p−1)_a, fields P_l=h ∂_l and smooth bounded
coefficients with bounded unscaled derivatives. The coefficients
also contain nonnegative powers of h. The order of approximation
can be arbitrarily high, fixed before the mesh limit.

Every fixed such word is bounded on Ψ uniformly in the chosen links.
Indeed SP4 controls all pure X moments one face at a time. Multiplication
moments for the union follow by ordinary Hölder on the position
density of Ψ. Pure P moments follow from the commuting link Casimirs
of PI4 and Hölder on spin labels. Commute fields to the right and
apply the mixed estimate SP4 (6) to the union. For total coordinate
degree i bound mixed multipliers by the sum of pure ith absolute
powers. The integration by parts for a single coordinate works
with any of the scaled fields, including a field on a different
face. This uses no independence of disjoint faces.

A commutator between two polynomial words gains k. Expand by the
product rule. Coordinates and smooth multipliers commute,
[P,X] has a factor k, [P,f] a factor h, and [P,P] is h times
a linear combination of fields, with h≤k. The first bracket of
two scaled conjugations gains a further k since their multiplication
parts commute. A bracket of length r≥2 therefore has at least r
factors k by induction on the two subtrees, using k≤√(3/2).
After rescaling, k^R/d^(2R)=σ^R. To pass from polynomial brackets
to actual ones expand the fixed product as a finite sum of words
and use the SP4 shift-string remainder on each. Choose its unscaled
error O_R(h^(2R+2)) or smaller since σ≥h²/√(3/2). This proves (3).
All estimates are on complete words, with no internal projection.

Now call a product of collective brackets of lengths ≥2 a block
product, allowing also the identity. Its norm on Ψ after division
by σ to its total degree is bounded by a constant of that degree.
Indeed every nonzero nested bracket has connected face-overlap
graph since each conjugation acts only on its four raw links.
For a fixed ordered spanning tree, keep one edge and strip all
other leaves. Each sum over a removed label costs at most the
bounded overlap degree since |c_p|≤1. The last edge costs at most
that degree times Σ c_p² by 2|c_p c_q|≤c_p²+c_q². Sum over finitely
many trees. Apply this argument separately to each bracket, then
(3). This also covers adjoints and every fixed number of further
commutators with (T−T*)/σ by the Leibniz rule.

## CSK3 · An odd-order sign controls every fixed order

Write B=T/σ, X=B−B*. Here X is the collective skew. For this
section a block product uses B,B*. For any fixed odd n set
Z=max(1,||X^n Ψ||_HS^(1/n)). For 0≤j≤n,

    ||X^j Ψ||_HS ≤ Z^j.

This is log convexity by moving one skew factor across the inner
product and applying Cauchy. It holds on the smooth columns without
a global skew-adjoint extension. More generally, for each fixed
block product E and 0≤j<n,

    ||E X^j Ψ||_HS ≤ C_{E,n} Z^j.                               (4)

Induct simultaneously for all fixed block products at degree j.
The case j=0 is CSK2. For the square, commute the left j factors
of (−X)^j E* E X^j to the right. Each resulting term is an
expectation of F X^m for m≤2j and F a linear combination of block
products. If m≤n apply Cauchy against F* Ψ. Otherwise move m−n
powers back to the left using the product rule, leaving X^n on
the right. The left vector is a sum of G X^l Ψ with l≤m−n<j.
By induction its norm is O(Z^(m−n)). This proves (4) and also

    |Tr W E X^m| ≤ C_{E,n} Z^m     for 0≤m≤2n−2.                (5)

For (5) use exactly the same last split, now with (4) available.
All trace expressions mean pairings on the smooth columns when
individual factors are unbounded.

Use formal power series only. The normalized one-step increment
Y=(O(x₁)−O(x₀))/σ has moments

    E Y^m = Tr W P^(m)(0),   P(t)=exp(−t B*) exp(t B).

Indeed Tr W (B*)^i B^j equals Tr(K^(N−1) O^i K O^j)/(σ^(i+j) Tr K^N)
by PI1, with both temporal frames retained. The ordering of the
two times is immaterial by reflection. Differentiating gives

    P'(t) = [Σ_{r≥0} (−t)^r ad_(B*)^r X / r!] P(t).             (6)

Each r≥1 coefficient contains a bracket of length r+1, while the
r=0 term is X. Thus P^(2n)(0) equals X^(2n) plus words containing
at most 2n−2 free X factors and at least one bracket. Moving the
free factors to the right only creates further brackets. By (5),

    0 ≤ E Y^(2n) = (−1)^n ||X^n Ψ||_HS² + O_n(Z^(2n−2)).       (7)

For odd n this forces Z≤C_n. The same identity then bounds the
increment moment. For any target order take the next odd order
if necessary and use log convexity and ordinary probability
interpolation. This step cannot simply use the positive leading
term at even n. The fixed-cutoff polynomial domains and finite
shift-string convergence are those of SP4, so no exponential of
an unbounded conjugation was evaluated. Restore ||c||₂ by
homogeneity, including c=0.

Finally apply the CC8 dyadic trace fold to finite compressions of
the whole A. Pass to the limit as in SP4 at fixed lattice: the
compressed nth powers applied to Ψ converge by rough polynomial
spin domination for the finite inventory, before using the sharp
estimate. Interpolate between the weighted Hilbert–Schmidt and
higher dyadic endpoints as in CC10, to obtain (2). There is no
claim that intermediate compressions obey uniform (1).

## CSK4 · Eliminate the extensive score norm in the log curvature

Return to the split row T(t)=K^(1/2) exp(tO) K^(1/2) of SP5.
Use L=log K, L',L'' at zero and U_x Y=exp(ixL)Y exp(−ixL).
Write G=U* A U with the **polar** U of CSK1, P=σ ||c||₂,
and ω=log λ_i−log λ_j. Then G_ij=2 sinh(ω/2) O_ij.
We prove for fixed p,q>0 with p+q≤1, p,q≤1/2,

    ||ρ^p L'' ρ^q||_(1/(p+q)) ≤ C_(p,q) P².                    (8)

Unlike SP5 (11) this uses no ℓ¹ score norm. The point is to put
the two polar factors at the same modular time before bounding.

First, multiplying entries by tanh(ω/4) is bounded on every
S_r, 2≤r<∞, uniformly on spectral compressions. For background
see [Kwapień–Pełczyński, main triangle projection](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/34/1/97410/the-main-triangle-projection-in-matrix-spaces-and-its-applications).
Here is a direct proof. For the upper triangular projection with
norm c_r and Z the upper triangle of Y including its diagonal,
the upper triangle of Z* Z equals that of Z* Y. Reconstruct by
reflection and subtract the diagonal once. Diagonal projection is
contractive by averaging phases. Thus

    ||Z||_(2r)² ≤ (2c_r+1) ||Z||_(2r) ||Y||_(2r).

Start at c₂=1 and interpolate. A shifted comparison of row and
column energies is a submatrix of such a triangle by merging two
ordered lists in a doubled space. Integrate the shifted signs
against the probability density (1/8) sech²(x/4) to recover tanh.
All these multipliers commute with left and right thermal weights.

Let V=U*(T+T*)U/2 in the notation of CSK1. Its entries are
cosh(ω/2) O_ij. Thus

    V−O = (1/2) tanh(ad L/4) G,
    [G,V] = U* [T,T*] U.                                       (9)

The first difference costs C_p P in either one-sided weighted
S_(1/p) norm by (2). The second costs C_(p,q) P² with weights
ρ^p and ρ^q. Indeed CSK2 bounds every fixed power of [T,T*]
on Ψ by the corresponding power of C P² (with order-dependent
constants). The same trace fold as in CSK3 yields one-sided
bounds at exponents ≥2. For a one-sided power a>1/2 use Hölder
with ρ^(a−1/2) and the Hilbert–Schmidt endpoint. Interpolate
between the two orders at total power p+q to distribute the
weights. This argument uses the full signed commutator. Bounding
its two products separately loses the gain.

By SP5 Fourier inversion the first product of (10) there is a
positive mixture of (U_x G)(U_y O), and the second signed term
is its adjoint. Indeed for the three Fourier variables summing
to zero take x the first and y the negative of the last, with
the sign convention of the inverse transform. The measure has
mass 1/6 and finite first absolute moments by the exponentially
decaying transforms of f and f² in SP5. Replace U_y O by U_x V.
The retained sum with its adjoint is exactly U_x [G,V]. The
error factor U_y O−U_x V costs C_p(1+|y−x|) P on either side:
use (9) and integrate [L,O]=g(ad L)G where g is the positive
Fourier filter of SP7. Apply Hölder with p on the first factor
and q on the second, also to the adjoint in reversed order.
Integration proves (8).

Products in this argument may be taken as weighted pairings.
On finite energy vectors the polar identities follow on the smooth
domains of PI3. In particular both orders in the bracket in (9)
are form pairings of two columns. Compressing inside either pairing
converges by square summability of those columns. For the error
products the weighted Schatten factors converge by finite-rank
approximation. The uniform bounds pass to the limit by duality.
No unweighted bound for G or V is used.

Consequently the complete L'' term of SP6 (14), including outside
levels, costs at most

    C b P² Σ_H B_H²/(M+ε)                                      (10)

on positive fixed pad fractions with the original EC3 block norms.
The thermal trace check Δ/3≤Tr ρ L''≤2Δ remains sharp at isotropy.
The scalar part cancels in the marked commutator. It cannot be
used as a positive contribution to (10).

## CSK5 · Move the low commutator to the two actual endpoints

For a fixed lower pad fraction a>0 and a≤p≤1/2 let
0<η<a, γ=1−a+η. The following bound has no inverse level spacing:

    ||ρ^p (U_t O−O)||_(1/p) ≤ C_(a,η) P (1+|t|)^γ
                                     (1+|t|/N)^(1−γ).           (11)

The right-weighted bound is identical. At p=1/2 pair energies
with ratio exp(−w), w>0. The squared multiplier is ≤min(4,t²w²).
Divide by (1−exp(−w))(1−exp(−(N−1)w)) as in TG166 §5.
For w≤1/(N−1) this costs C t²/N. For 1/(N−1)≤w≤1 it
costs C |t| and for w≥1 it costs C. The sum of both thermal
weights is at most twice the larger. By SP3 the resulting norm
is ≤C P √[(1+|t|)(1+|t|/N)]. At any fixed 0<e<a the derivative
bound from (2) and [L,O]=g(ad L)G costs C_e P |t|.
Interpolate ρ^z (U_t O−O) up to p=a choosing e sufficiently
small that (a−e)/(1−2e)≥a−η. For larger p add the extra
thermal power by Hölder. This proves (11).

Use the complete physical z of SP6, with the regularizer component
omitted in commutators. A literal path of width w and raw cap H₀
has an unshifted kernel H dominated pointwise by H₀ K^w. Keep
also the actual H₁=||H||_(N/w)/Z^(w/N), or operator norm at w=0,
where Z=Tr K^N. Each split placement divided by √Z is

    K^(u+1/2) H K^(v+1/2) / √Z,    u+v+1+w=N/2.

Take u,v≥aN for every placement used below. For integer pads i,j
of total u+v+1 the commutator with O of the corresponding placement
has squared HS norm at most

    H₀² E[(O(x_(N/2))−O(x₀))²] ≤ C H₀² N P².

Indeed multiplication by the endpoint difference preserves the
kernel majorant after absolute values. The two half kernels give
exactly the original periodic endpoint law. Apply SP8 with a
half-period indicator. There is no positivity assumption on a
fractional power kernel.

To obtain the half shifts, interpolate the commutator with
K^(u+z) H K^(v+1−z)/√Z on 0≤Re z≤1. On either boundary move
the imaginary powers outside by unitary invariance. The extra
commutator with U_(−Im z) O−O costs at most C_a H₁ P |Im z|
by (2), the derivative filter and Schatten Hölder on the two
pads. Multiply the analytic family by exp((z−1/2)²) and apply
three lines at 1/2. The analytic HS family is bounded on the
strip at fixed cutoff by the positive pads. This proves the
bound C_a P (√N H₀+H₁) on each split commutator.

## CSK6 · Physical-width window and ordered triangle

Write D_H=(Σ_H (H₀+H₁)²/(M+ε))^(1/2) over orientations of the
signed midpoint. In SP7 use the actual B=L'=g(ad L)O and
B₀=exp(−(ad L)²/ν²) B, with ν=1/b and b≤N. Both are averages
of U_y O with probability measures having jth absolute moment
O_j((1+b)^j). This follows from the logistic and Gaussian Fourier
filters, including the unsmoothed B case. For either choice C,
the previous endpoint estimate, (11) and the two positive pads
give, for |x|,|s|≤|t|,

    ||[U_x C,U_s z]||_HS
      ≤ C_(a,η) D_H P [√N+(1+b)^γ (1+|t|/b)].                 (12)

Indeed conjugate back by U_s, subtract O inside the average,
and use (11) at x−s+y. The signed half difference has coefficient
absolute sum one. The actual moving mark is frozen here only for
this commutator, not when differentiating z.

Integrate (12) in the two ordered positions of SP7 (15) and then
against ν_b. Its moments through order four are O_j(b^j) by
the scaled sech² characteristic function. Put

    Q=D_H P [√N+(1+b)^γ].

The entire ordered triangle and the z' cross term, together or
with both insertions restricted to the low window, have absolute
bound

    C_(a,η) [ b² Q² + b Q ||z'_physical|| ].                   (13)

This estimates the actual low window of SP9–10 even at repeated
levels. In particular no replacement by a commuting score or
separate division by a small gap has occurred. The two population
terms of SP6 (13) remain in force with their original signs.
This bound also avoids spending the 1/ν² of SP7 at ν=1/b.

For m unit-weight spatial faces at isotropy the old magnetic cost
in SP7 was proportional to m/β before placement caps. The new
commutator cost is proportional to √m [√N+(1+b)^γ]/β. At fixed
box and physical separations m is of order mesh⁻³ and b,N of
order mesh⁻¹. For comparable raw and Schatten caps the ratio
therefore vanishes at least as mesh^(1/2+a−η) for a≤1/2.
For general path marks keep both caps and the actual pad fractions.
These estimates are mesh-first, with constants depending on a,
and still grow absolutely on the physical calendar. No late
witness floor follows from them alone.

## CSK7 · Eliminate the second vector derivative on the complete response

For the real split of SP6 use its original periodic expectation at
zero tilt. In each half let u and v be the reflected raw path
amplitudes for Y, Z₀ and the single constant √ε, with all
orientations included. Use dot for the mark-only derivative
(including motion of its coefficients). Pair components with
weights 1, −R, 1−R respectively, **frozen** at zero. Write
[ u,v ] for this signed sum of products, W=[ u,v ], so E W=0.
Complex marks use the real part of the conjugate pairing.
These are literal amplitudes before conditioning on the seams.
With A,B the two sums of the row score O over the two halves,
put

    d₀ = (N E O + M′/(M+ε))/2,
    a=A−d₀,    b₀=B−d₀,    J=A−B.

Count each slice once.
Indeed in the split row each internal exponential gives one
score, and the two half exponentials at a marked endpoint
combine there. Gluing the outer square roots gives the original
K at each seam. For marks with width, include the original row
tilt inside that width exactly once and differentiate only the
remaining raw amplitude for dots. Assume twice differentiable
bounded raw marks at fixed cutoff with dominated derivatives.

The full quotient satisfies

    (M+ε) R'' = 4 E [ u̇+a u, v̇+b₀ v ] + E ℛ,                    (14)
    ℛ = [ ü,v ] + [ u,v̈ ] − 2[ u̇,v̇ ]
        + 2 J ([ u̇,v ]−[ u,v̇ ]) + J² W.

To see this divide both unnormalized tilted traces by their
zero-tilt partition and multiply both by exp(−2d₀t). The new
denominator has zero first derivative. Subtract R times its
second derivative from that of the numerator. The integrand is
Ẅ+2(a+b₀)Ẇ+(a+b₀)²W. Expand using (a+b₀)²=4ab₀+J².
This proves (14), including the normalization drift and moving
marks. In particular the first term is a signed difference of
squared velocities. For each component the reflected product
integrates to the squared HS norm of the differentiated half
kernel with drift removed divided by Z. This follows by joining
the two half integrals in the trace, without taking absolute
values of the separate placements. The denominator velocity
after division by √(Z(M+ε)) is precisely z' on its components.

Only the difference score enters the residual. With L₀=N/2,
take the mean-zero cyclic primitive of the profile (+1 on the
first half, −1 on the other), with sign chosen for summation by
parts. Its values before centering run from 0 to L₀ and back,
endpoints once, interiors twice. Its squared norm is
L₀(L₀²+2)/6. Thus by SP8

    E J² ≤ V_J = 2 Δ(c) L₀(L₀²+2)/3 ≤ C N³ P².

For absolute component caps H_i on the ith raw derivatives on
either half and signed weights α, this proves

    |E ℛ| ≤ ||W||∞ V_J
             + Σ |α| (2 H₀ H₂ + 2 H₁² + 4 H₀ H₁ √V_J).       (15)

Here H₁ denotes a derivative cap only in (15). The first term
keeps the signed product. As an additional check, for the
denominator components alone one can replace d₀ by N E O/2
before estimating the norm of z' since orthogonal projection
removes the extra scalar. With ψ the log partition, this gives

    ||z'|| ≤ (||H₀||₂ √(ψ''/2) + ||H₁||₂)/√(M+ε).

Apply Cauchy on the periodic law to the two reflected factors.
The variance of A is at most ψ''/2 since every two-row covariance
is a sum of squared entries of the centered score times positive
transfer powers. This last bound can discard large cancellations.

The N³ cost in (15) still grows at fixed physical separations
for the extensive isotropic score. In particular (14) supplies
no sign for R''. CSK8 evaluates the mixed
half velocity Gram together with the J² term by conditioning on
the same two seam fields, retaining the covariance of the
squared half score with each signed placement. A time-constant
score gives J=0 but can still reweight the Gram. Neither the
SP10 coincident sign nor the low-window bound pays that response
relative to D_j. B2/L5 and the common physical rate stay open.

[Local checks](../../scripts/check_ym_collective_skew.py) cover
formal jets, resolvent alignment, repeated levels, bridge
domination and an exact moving quotient on a two-state ring.
Use --plot with an output filename for the SU(2) class-sector
and independent product diagnostics. These controls do not
verify the interacting asymptotic estimates or constitute a
kernel check.

## CSK8 · Compute the two-seam cancellation

For (14) as a scalar identity the split of A+B is arbitrary.
For genuine conditional independence cut through two opposite
**integer** spatial slices inside the empty pads and give each
shared endpoint half weight in each score. Keep all marked
placements strictly interior. This changes the Gram and ℛ together.
It does not assert positivity of a square-root kernel or identify
the new velocity with z'. The new J profile averages two adjacent
translates of the old one, hence its centered primitive has squared
norm L₀(L₀²−1)/6 by subtracting N/4 from the previous norm.

Condition on both slices ξ with their original density
K^L₀(x,y)²/Z. By the product of the Wilson row kernels the halves
are independent and identically distributed after reflection.
Write m=E[A|ξ]−d₀, X=A−E[A|ξ], v₂=E[X²|ξ]. Then

    E v₂ = E J²/2 ≤ Δ(c) L₀(L₀²−1)/3.

Use the conditional vectors

    h=E[u|ξ],   k=E[u̇+X u|ξ],
    l=E[ü+2X u̇+(X²−v₂)u|ξ].

The conditional expectation of ℛ is exactly
2[ l,h ]−2[ k,k ]+2v₂[ h,h ]. Indeed expand J as the difference
of independent innovations. The cross term of J² contributes
−2[E[Xu|ξ],E[Xu|ξ]] and the same-half terms contribute
2[E[X²u|ξ],h]. Combining with the velocity gives

    (M+ε)R'' = E { 2[ k,k ]+2[ l,h ]+8m[ k,h ]
                         +(4m²+2v₂)[ h,h ] }.                 (16)

In particular the coefficient on the innovation square falls
from four to two. The l term is a centered conditional covariance
for frozen marks. Since E[ h,h ]=0 the last scalar coefficient
can be centered before integration. For example the v₂ part costs
at most 2 E(v₂) times the essential oscillation of [ h,h ].
This removes any seam-independent variance exactly. A remaining
calculation is to control the covariance of [ h,h ] with
4m²+2v₂ jointly with 8m[ k,h ] on the actual Wilson seam law.
The primitive estimate controls the innovation variance alone.
It does not control the between-seam mean m.

## CSK9 · The seam score is the derivative of the actual bridge kernel

Keep the integer seams and half endpoint weights of CSK8. Write
L_0=N/2, K_t=exp(tO/2) K exp(tO/2), k_t(x,y)=K_t^L_0(x,y),
and Z_t=Tr K_t^N. Use the original gauge projected kernels.
For the strictly positive real Wilson kernel at fixed lattice define

    g(x,y) = derivative_t log k_t(x,y) at t=0,
    v(x,y) = derivative_t^2 log k_t(x,y) at t=0,
    psi(t) = log Z_t,   d pi_t = k_t^2 dm dm / Z_t.

Differentiating the half-path integral with endpoints fixed gives
g=E[A|xi] and v=Var(A|xi), with A including half of each shared
endpoint score. The two halves are independent given both seams.
Consequently

    psi' = 2 E_pi g,
    psi'' = 2 E_pi v + 4 Var_pi g,
    derivative_t log(d pi_t/d pi) = 2(g - E_pi g).

These are fixed-cutoff identities on the original periodic law.
In particular the CSK8 between-seam variance is exactly
(psi''-2 E_pi v)/4. A bound on full thermal curvature can be extensive.

For the signed CSK8 Gram put F=[h,h], G=[k,h], m=g-d0,
bar_m=E_pi m, q=g-E_pi g.
The signed normalization gives E_pi F=0. Hence the entire
mean-dependent contribution is exactly

    E_pi(8mG+4m^2 F)
      = 8 bar_m E_pi G + 8 E_pi[q(G-E_pi G)]
        + 8 bar_m E_pi[q F] + 4 E_pi[(q^2-E_pi q^2) F].

A sufficient absolute budget for bounded F and square-integrable G is

    8 |bar_m| |E_pi G|
    + 8 sqrt(Var_pi g) (||G-E_pi G||_2 + |bar_m| ||F||_2)
    + 4 Var_pi g ||F||_infty.

This diagnostic bound may lose cancellation with the other CSK8
terms. Use the signed identity first. Neither the variance identity
nor the CSK1 increment estimates give a witness relative bound on
these products. In particular bar_m=-M'/(2(M+epsilon)) for CSK7's
drift, and the zero frequency is still present. B2/L5 remains open.
The existing GB2–3 witness and clock are unchanged.

The finite exact control in scripts/check_ym_seam_mean.py checks
partition derivatives and CSK8 with signed moving marks on a
finite conditional path model. It does not verify Wilson equilibrium
bounds or provide a kernel proof.

## CSK10 · Compute the seam score from physical transfer insertions

For the CSK9 tilt let L=N/2 and D_t=exp(t O/2). The
positive half kernel k_t=(D_t K D_t)^L has derivative

    k'_0 = (O K^L + K^L O)/2 + sum_(r=1)^(L-1) K^r O K^(L-r).

Indeed differentiate the L factors and telescope the two endpoint
half weights. Thus the centered score q on the two-seam law is

    q(x,y) = k'_0(x,y)/K^L(x,y) - N E_pi O/2.

Here O is the complete spatial slice multiplication, with the
original gauge projection. This formula includes both seam endpoints.
It is valid at fixed cutoff on the positive kernel. The insertion
sum can be evaluated with the continuous divided difference
sum K^r O K^(L-r) in a transfer basis; no division by a level
spacing is needed.

The signed response in CSK8 still uses the same h,k,l and drift.
For F=[h,h], G=[k,h], q centered as above, the exact signed
coupling is the CSK9 expression. In particular, with q centered,

    |E_pi(q (G-E_pi G))| <= sqrt(Var_pi g) ||G-E_pi G||_2,
    |E_pi(q F)| <= sqrt(Var_pi g) ||F||_2,
    |E_pi((q^2-E_pi q^2) F)| <= E_pi(q^2 |F|)

where the last bound uses E_pi F=0. These are sufficient absolute
budgets on the actual signed Gram, and may discard useful cancellation.
They do not supply a uniform bound after division by M+epsilon.

### Forward, requirement, backward

* Forward: CSK8 supplies the full signed curvature, CSK9 supplies
  the exact conditional mean and variance, and the insertion above
  specifies their Wilson kernel. All moving mark derivatives remain.
* Requirement: establish a signed response estimate on the admitted
  literal marks strong enough to yield the existing BC5 relative
  floor or GB3 test. The displayed absolute budgets are optional
  sufficient bounds on just the mean contribution. They need control
  of the signed Gram relative to M+epsilon and control of the
  normalization drift. The other CSK8 terms must be retained.
* Backward: GB1 gives E/D <= (1-v)^2/v+o(1) on a hypothetical
  slow witness. A common positive floor from the forward estimate
  would contradict this for v close enough to one. No estimate on
  the seam mean alone proves that floor. No sign of R'' is assumed.

The exact insertion identities are checked in
scripts/check_ym_seam_insertions.py on finite matrices. This control
does not certify the interacting physical bound or a kernel proof.
