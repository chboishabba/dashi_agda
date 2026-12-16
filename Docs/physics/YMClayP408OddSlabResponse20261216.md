# P.408 · Odd slab response with the interacting exterior retained

16 December 2026 · Johl Brown / DASHI, ChatGPT-assisted · #1589 at
4e9af639. See [current cut](../roadmaps/YMClayP408CurrentCompletionCut20261215.md),
[cell.det.1–3 and SB1](YMClayTerminalFixedSmearUrsellCylinder20261208.md),
[AS7](YMClayP408TemporalAnchorShell20261215.md) and
[GB17](YMClayP408GB17JointQuotientResponse20261215.md).
Wilson [action](https://doi.org/10.1103/PhysRevD.10.2445),
Lüscher [transfer](https://doi.org/10.1007/BF01614090),
Kennedy–Pendleton [SU(2) heat bath](https://doi.org/10.1016/0370-2693(85)91632-6)
for staple background. Swap projections, Haar convolution, Cauchy estimates,
finite differences and Fourier inversion are standard. The slab estimates
and local four-rotation argument below are DASHI calculations. Preserve
Bałaban, donor, JMD and meta-introspector/reviewer credits under the
[attribution policy](../SourceAttributionPolicy.md).

## OSR1 · One odd arc at a time

Use the literal finite periodic source, fixed physical box and separation
before mesh removal, dimensionless mesh a, L=log(1/a), 1≤β=O(L).
Take the original bounded gauge invariant whole marks F,H on disjoint
padded intervals with both blank arcs of positive physical length.
Include reflection and calibration, and take both placements together
if H is a decrement. Write b=||F||∞ ||H||∞, at most polynomial here.
Use cell.det with C_F=K_F⊗K−K⊗K_F and likewise C_H. With swap projections
Π± and unmarked double kernels A=K⊗K Π+, B=K⊗K Π−, put

    R_I = Tr(C_F B_I C_H A_J)/(2 Z²),    R_J = Tr(C_F A_I C_H B_J)/(2 Z²).

Their sum is the bilinear covariance since each difference flips parity.
At isotropy this also handles the original centered two-point function.
Work on R_I and choose m consecutive steps inside I. Only vary the spatial
coupling s of the m−1 interior slices. Assign all endpoint spatial weights
to the exterior. Keep all temporal factors, closing links and both marks.
Let P count interior spatial plaquettes on one copy, X the sum of their
normalized real traces on both copies, |X|≤2P. Use the unshifted spatial
score throughout. Repeat separately inside J for R_J. These two auxiliary
paths meet at the same isotropic endpoint.

## OSR2 · An imaginary score costs no odd contraction

For the SB1 groups let C be the normalized projected temporal convolution
on a whole slice and M the number of spatial links. Its constant eigenvector
has eigenvalue one and the complement has norm ≤λ=exp(−c_G/β) by SB1
(decrease c_G on bounded β by compactness). Thus C⊗C on odd vectors has
norm ≤λ. For l≥2,

    |C^l(x,y)−1| ≤ ε_l = (1+C_G β^(dim G/2) λ^(l−2))^M − 1.

Indeed the centered one-link kernel rows have squared norm at most the
kernel maximum by normalization. Apply the complement estimate between
two such rows, tensorize, then Haar average. Choose l=ceil(C' β L)
so ε_l≤1/8, using polynomial M. Take m>2l with (m−2l)/β much larger
than L. Put δ=4 λ^(m−2l).

At s=z complex each interior multiplier on the pair commutes with swap.
Extract exp(2P |Re z|) in total, leaving contractions. The outer l steps
on each side have absolute kernels dominated by the unweighted double
l-step kernels after extraction, hence boundary row and column L² norms
≤(1+ε_l)². Assign the two interface multipliers to the middle. Propagate
there in the odd space for m−2l steps, inserting the norm-one projection
at the interface. Since A_gate(0)≥(1−ε_l)², this proves pointwise

    |B_gate(z)| ≤ δ exp(2P |Re z|) A_gate(0).

Here (9/8)^4/(7/8)^2 < 4. This keeps the entire signed gate before
bounding. For the real anchor write Z(0)²=Z_+ + Z_- as the two unmarked
parity traces. Even for an inhomogeneous exterior, |Z_-|≤δ Z_+ by the
gate bound and |B|≤A elsewhere. Hence for δ≤1/2,

    |R_I(z) Z(z)² / Z(0)²| ≤ 4 b δ exp(2P |Re z|),

where the left side means the entire numerator divided by the fixed
denominator. Use |C_F Π±|≤2||F||∞ A_F with A_F unmarked, and similarly H.
No positivity of an inhomogeneous operator product is needed.

On |z|≤1/(8P), |Z(z)/Z(0)−1|≤exp(1/8)−1. Cauchy bounds the nth
normalized Taylor contribution at β by 16 b δ (8Pβ)^n. Thus for
m=floor(1/(a L)), all terms through floor(c_G(m−2l)/(2β log(8Pβ)))
together are superpolynomially small in a. This extends growing-order
payment to a shrinking slab with the rest already interacting. There is
no Taylor convergence assumption at β.

## OSR3 · Simultaneous restoration

Alternatively use k=floor(1/(a L^4)) disjoint m=ceil(L³) gates in I.
They fit since their total physical length tends to zero. For S a subset,
set precisely those gates to zero, all others to β. At every nonempty S
the same proof gives |R_I(S)|≤4 b δ^|S| by composition and the denominator
comparison with δ^|S|. Hence

    |R_I(∅) − ∫_[0,β]^k ∂_1 ... ∂_k R_I(s) ds|
       ≤ 4 b ((1+δ)^k−1) = O(a^N) for every fixed N.

Indeed iterated integration gives the alternating sum with coefficient
(−1)^|S|. The differentiated denominator is included. This removes all
proper activation subsets without a loss of 2^k. It leaves a potentially
large simultaneous response.

## OSR4 · Four local rotations at full strength, defining SU(2)

Return to one gate. For s=0,β let μ_s be the signed (possibly complex)
measure obtained in R_I by recording X. The characteristic transform
uses the insertion exp(iξX) with denominator fixed at s. Moving the
projections past the marks leaves just one projection, so expansion gives
two integrals, ordinary paired periods and a joined double period with
the seam outside the gate. In either integral the two mark differences
have product bounded by 4b. Their unmarked masses divided by Z(s)²
are 1 and Tr(U_s²)/Z(s)² for one-period product U_s. The latter is ≤1
at isotropy by positive transfer, and ≤(1+δ)/(1−δ) at zero by OSR2
since Tr(U_s²)=Z_+−Z_-. The same expansion applies to tests of X since
the score is invariant under exchanging copies through the gate.

Select n≥cP pairs of opposite spatial links in interior plaquettes on
one copy with no action plaquette meeting distinct pairs. Greedy deletion
works because each link meets boundedly many plaquettes and each plaquette
has four links. Use nonaliased sides ≥5. Conditional on all other links
the pairs are independent, both marks are fixed and X is a constant plus
a sum of pair scores. Each has the form

    f(u,v)=uᵀ O v + d·u + e·v,     u,v ∈ S³,    O orthogonal.

Quaternion multiplication and conjugation give O. Exactly one plaquette
contains both links. The remaining spatial staples give bounded d,e.
The conditional log weight W includes temporal staples too, with first
and second rotation derivatives bounded by Cβ uniformly.

Let w=exp(iξ f), choose a unit phase q minimizing E|w−q|²=2(1−|Ew|).
For each of the three imaginary quaternion basis units i_r use left
multiplication by exp(t i_r) on u, and likewise i_h on v. Write T for
any single or simultaneous such move. Its pushforward density ratio
against the pair law satisfies

    E[(dT_*p/dp)²] = ∫ exp(2W(T⁻¹x)−W(x)) dx / ∫ exp(W) dx
                   ≤ exp(Cβ t²),

by comparison with W(T⁻²x) along the same orbit and Haar invariance.
Thus E|w(Tx)−q|≤exp(Cβ t²/2) sqrt(2(1−|Ew|)).

For each x the matrix of mixed derivatives (i_r u)ᵀ O(i_h v) has
squared Frobenius norm 2+(uᵀ O v)² by the two tangent projections.
Some entry has magnitude ≥√2/3. The corresponding rectangular difference
of f equals (u'−u)ᵀ O(v'−v), exactly cancelling both staples. It has
magnitude between c t² and t² for small t by uniform Taylor expansion.
Take t=c₀/max(√β,√|ξ|) with c₀ small. There is no phase wrap. The product
of the four corner phases with alternating conjugations differs from 1
by at least c min(1,|ξ|/β). Bound this distance by the sum of distances
to q at the four corners and sum over all nine choices before averaging.
This avoids selecting a state-dependent change of variables. Consequently

    |Ew| ≤ 1−c min(1,ξ²/β²),
    |μ̂_s(ξ)| ≤ C b exp(−c P min(1,ξ²/β²)).

This last estimate already holds at the original interacting coupling.
It also implies Var(f)≥c/β² by expansion at zero, uniformly in the exterior
and in s∈[0,β] since the local argument uses only the derivative caps.

## OSR5 · Density payment and the surviving physical band

For integrability one pair also gives |Ew|≤C β⁴/|ξ|. Given v, u has
density proportional to exp(h·u), |h|≤Cβ, with maximum ≤C β^(3/2)
by a cap of radius β^(−1/2) at the maximum. Project onto the direction
of Ov+d. At latitude x=cos θ the density in x is a constant times
sin θ times the normalized exponential averaged over the transverse
unit sphere. Its total variation is ≤C β^(5/2) by differentiation in θ,
and it vanishes at the endpoints. Integrate by parts at frequency
ξ|Ov+d|. The marginal of v has the same maximum bound by conditioning
on u. The Haar integral of 1/|Ov+d| is uniformly bounded by the
O(r³) cap bound for balls of radius r≤1/2 about any center. This proves
the claim, including the null exceptional direction.

For |ξ|>D β⁴ take D twice the preceding constant and integrate the nth
power tail, costing O(b β⁴ 2^(−n)) for n≥2. Below that threshold at
zero coupling use OSR2 uniformly on the imaginary axis. Fourier inversion
and support in [−2P,2P] give

    ||μ_0||_TV ≤ C b P β⁴ (δ + 2^(−n)).

Thus even arbitrary bounded score selections cost superpolynomially
little in absolute units at the anchor. At isotropy put r=β L/√P.
On [−2P,2P] the inverse transform restricted to |ξ|≤r approximates the
physical density in L¹ with error ≤C b P β⁴ (exp(−c L²)+2^(−n))
by OSR4 and the tail. This also pays polynomial score insertions,
including X−2∂_s log Z(β). It gives no smallness at ξ=0.

## OSR6 · Why reweighting loses the payment

Write ℓ=βX−2 log(Z(β)/Z(0)). Exactly dμ_β=exp(ℓ)dμ_0.
For m as in OSR2 the region ℓ≤log(1/δ)/2 costs at most δ^(−1/2)
times the OSR5 anchor bound. In fact the complementary region is typical
under the physical law. For the ordinary single-period partition let
g=log Z. By conditional variance and OSR4, g''(s)≥cP/β² throughout
[0,β]. Midpoint convexity after subtracting cP s²/(2β²) gives

    E_0 exp(ℓ/2) = E_β exp(−ℓ/2)
                  = exp(2g(β/2)−g(0)−g(β)) ≤ exp(−cP/4)

for the ordinary two independent replicas. Hence even ℓ≤cP/4 has
physical probability ≤exp(−cP/8). For the joined trace the same bound
up to a constant follows by applying the same curvature proof to its
log partition (twice as many probes), then using both endpoint mass
ratios from OSR4. Indeed its half-likelihood integral normalized at β
is bounded by the geometric mean of those ratios times exp(−cP/4).
This also bounds the marked absolute contribution there up to C b.
The large-likelihood region is exponentially rare at zero by Markov.
A low-order anchor argument alone cannot discard it.

As a separate obstruction take a symmetric two-state stochastic transfer
with eigenvalues 1,u on arc I and 1,v on J and spin marks ±1. Direct
swap tracing gives R_I=u(1+v²)/(1+uv)². If u is a product of k gate
eigenvalues any reset kills R_I, yet with each eigenvalue 1−k^(−2)
and v→1 the full term tends to 1/2. This tests OSR3 alone.

The remaining calculation is the signed mass at ℓ>cP/4 in the central
band. One concrete target is to condition on the OSR4 complement and
keep the complex product of pair characteristic functions against the
two mark differences in both traces at ξ=yβ/√P. Its exterior covariance
at y=0 survives all the local bounds. A bound using only absolute pair
norms loses precisely this term. Track it across successive slabs at
fixed physical separation before increasing the period. The estimated
errors are absolute at fixed separation. No division by a vanishing
late D_j, extension to arbitrary conditional marks, continuum existence,
or uniform physical rate follows. The original
BC5 relative margin or another actual B2/L5 producer remains open.

[Local controls](../../scripts/check_ym_odd_slab_response.py) test algebra
and scaling, without kernel verification or independent acceptance.

## OSR7 · Finite type for the other SB1 actions

The qualitative payment survives for every fixed connected compact simple
G with the SB1 faithful action. Constants and the integer r below depend
on the action. Retain the same two opposite links. By multiplying Haar
variables by the fixed intervening links and inverting as necessary, the
pair score becomes

    f(u,v)=χ(uv)+d(u)+e(v),   χ=Re Tr ρ/dim ρ.

At each g there is a unit Lie algebra direction Y and an integer j≥2
with nonzero jth derivative at zero of χ(exp(tY)g). Otherwise all these
real analytic functions are affine, hence constant by boundedness, and
the exponential chart forces χ constant by connectedness. Compactness
gives finitely many choices covering G with derivative bounded away
from zero on each patch. Put r=max j.

For g=uv choose the corresponding direction and move u to u exp(tX),
v to exp(tX)v with X=Ad(u⁻¹)Y. The mixed derivative of orders 1,j−1
is the indicated jth derivative. By continuity and compactness of G²
we may again use a **finite fixed list** of (X,j) with a uniform lower
bound, each valid on a patch of G². Take one forward difference in u
and j−1 in v with step t=c₀/max(√β,|ξ|^(1/j)). All one-link terms
cancel. The repeated fundamental theorem of calculus bounds the absolute
difference above and below by constants times t^j for small c₀, by
uniform continuity and the sign at the base point. Integer binomial
coefficients give a product of phases with total exponent zero and
bounded multiplicity. Comparing each phase with q as in OSR4 and using
the same translated-density estimate for shifts up to rt yields

    |Ew| ≤ 1−c min(1,ξ²/β^r).

To justify an integrable tail uniformly, regard the remaining staples
as parameters on a fixed compact product of groups. At every point some
pure directional derivative of order j on G² has magnitude bounded
below. Indeed in the commuting two-parameter chart above the degree-j
Taylor polynomial has a mixed coefficient bounded away from zero.
Evaluation on j+1 fixed slopes recovers its homogeneous degree-j part
by interpolation. Use a finite cover in pair and parameter space by
flow boxes along the resulting nonzero constant translation fields,
shrunk so that the derivative bound holds throughout, with a smooth
partition of unity. In each box integrate first along the flow.
The normalized conditional density has supremum O(β^dim G) by a
β^(−1/2) ball at its maximum in dimension 2 dim G and the Hessian cap.
Its first flow derivative costs another O(β). Including Haar Jacobians
and cutoffs, the one-dimensional van der Corput estimate of order j≥2
([Stein, Harmonic Analysis, Chapter VIII](https://press.princeton.edu/books/hardcover/9780691032160/harmonic-analysis))
therefore gives

    |Ew| ≤ C β^(dim G+1) |ξ|^(−1/r)    (|ξ|≥1).

Split at T=(2C β^(dim G+1))^r enlarged to at least 1. The integrated
tail beyond T is ≤2T 2^(−n)/(n/r−1) for n>r. Thus OSR5 holds with
β⁴ replaced by T and band radius β^(r/2) L/√P. OSR6 holds with cP
replaced throughout its affinity bounds by cP β^(2−r), still larger
than log(1/δ) on this calendar. This is a fixed-action result only.

## OSR8 · Evaluate the central product before taking absolute values

In either physical trace condition as in OSR4, now selecting pairs on
both copies away from the seam. Write M_X=E[X|outside], V_X=Var(X|outside)
and κ_j for conditional cumulants. Uniformly V_X≥cP/β^r. With the
OSR7 band and any fixed integer d≥2 the conditional transform there is

    exp(iξ M_X − ξ² V_X/2 + Σ_{j=3}^d κ_j (iξ)^j/j!)
        + O_d(P |ξ|^(d+1)).

Indeed each bounded pair score has an analytic log transform in a
common small disc by comparison to 1. Add its Cauchy remainders.
The exact exponential has modulus ≤1 and P times the band radius cubed
tends to zero. This proves the additive bound including d=2.
After inversion on [−2P,2P] the L¹ error from truncation is at most
C_d b P² (β^(r/2)L/√P)^(d+2). For any prescribed polynomial accuracy
choose d large enough before mesh removal. Extending the exact density
comparison outside the band uses OSR7, never a polynomial exponential
continued to large frequencies. Keep the exterior mark differences
and the two trace weights signed in this evaluation.

In particular a test of the whole score line gives no attenuation from
conditional variance. At zero frequency the transform is exactly one
in every exterior. Even weighting by the centered first score leaves
exactly M_X−2∂_s log Z(β). The next calculation is therefore the
connected exterior mark pairing with this **conditional mean** across
successive slabs, retaining the joined trace and its normalization.
This narrows the restoration calculation without inferring decay from
smoothness of the extensive score.

## OSR9 · First exterior insertion as short Wilson loops

For the first derivative there is a smaller calculation than evaluating
all the conditional cumulants. Work at isotropy in defining SU(2).
In each of the two OSR4 traces write W for the full mark difference
product. For each score plaquette p average over its four choices of a
link e. Conditional on all links except e the mark is fixed. Orient
the six unit quaternion staples w_i so the incident plaquettes read
u·w_i with u the link. Put h=Σ_i w_i and z=|h|². Then exactly

    E[u·w_p | exterior of e] = (Σ_i w_i·w_p) F_β(z),
    F_β(z) = 2 ∂_z log D_β(z) / β,
    D_β(z) = Σ_{k≥0} (β² z/4)^k / (k! (k+1)!).

Indeed D is the normalized sphere integral of exp(β u·h) by the
semicircle moments. Differentiate in h. This includes h=0, with
F_β(0)=β/4. Every w_i·w_j is the normalized real trace around a
closed walk of length at most six, since the staples have common
endpoints. Thus z=6+2Σ_{i<j} w_i·w_j. Denote the sum of these
four-choice averages over all score faces of both copies by Y.
The derivative of R_I at β is the OSR4 signed combination with W
multiplied by Y−E_ordinary Y, with the original ratios of masses.
This uses separate tower identities for each summand, without a
simultaneous conditional independence assumption. Center using the
ordinary pair even in the joined trace.

One can remove the special function with a controlled degree. By the
classical [Bessel product, DLMF 10.21.15](https://dlmf.nist.gov/10.21.E15)
applied to D_β(z)=2J₁(iβ√z)/(iβ√z),

    F_β(z) = (2/β) Σ_{k≥1} 1/(z+j_{1,k}²/β²),

where j_{1,k} are the positive zeros of J₁. The product converges
locally uniformly and the reciprocal sum at zero follows from D'(0).
On the Bernstein ellipse for [0,36] of parameter ρ=1+c/β the left
edge is −9(ρ−1)²/ρ, hence for small c the series is bounded by
2F_β(0) everywhere there. Truncating the Chebyshev expansion at
degree N costs ≤C β² ρ^(−N) by the Laurent coefficient bound on
|w|=ρ under z=18+9(w+w⁻¹). Thus N=ceil(β L²) suffices even after
the O(bP) error factor. Keep the resulting polynomial coherent.

This evaluates the first exterior insertion up to superpolynomial
absolute error using only adjacent staple loops. It also isolates a
difficulty in iterating the replacement. At aligned staples the sum
is 6F_β(36) tending to one by concentration. More specifically the
linearized response of the conditional mean link to a transverse
change of one staple is F_β(36) times that change, so the sum over
six aligned changes tends to unit gain. This local test supplies no
uniform strict contraction. The next calculation is the signed
connected pairing of these overlapping loop polynomials with the
actual marks over the two periodic returns, including correlations
between the three spatial and two temporal alternatives to p.
