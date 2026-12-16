# TG185 — Spatially nonconstant Wilson modes around the periodic toron

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry
[2032967d5](https://github.com/chboishabba/dashi_agda/commit/2032967d58b84e42c8d5b4cc4f2fe8c1be511c17).
Continue [CT1–5](YMClayP408CompactToron20261214.md),
[NP1–5](YMClayP408NeutralOpenPatch20261214.md),
[WholeCut §51](YMClayAllDepthOrthogonalGeneratedWholeCut20261204.md)
and [TB3](YMClayP408TerminalBandCut20261214.md).

Attribution under [repository policy](../SourceAttributionPolicy.md).
[Wilson](https://doi.org/10.1103/PhysRevD.10.2445),
[van Baal and Koller, p. 314](https://doi.org/10.1016/0003-4916(87)90032-7)
distinguish the potential excluding spatial constants.
[Van Baal, The size of SU(2) lattice artifacts, Eqs. 5–8](https://doi.org/10.1016/0370-2693(89)91467-6)
already treats the finite lattice background dispersion and oscillator sum.
[Lüscher and Weisz](https://arxiv.org/abs/hep-lat/9504006) for lattice
background fields. The one-loop running coefficient and the effective
Hamiltonian program are prior art. The finite-period mode-by-mode sign
bound, constrained slice calculation and scope audit below are DASHI
work. Retain the CT3 zero-mode, JMD, donor and reviewer credits.

![Fast curvature and direct periodic sums](../../Artifacts/ym-terminal-frontier/TG185.svg)

## FT1. Local density in the original four-dimensional integral

Use defining SU(2), spatial side L≥8, time N, periodic, all sides in
lattice units. Set r=N/L. For uniform estimates keep r in a compact
subinterval of (0,∞). Use quaternion basis −iσ, so the bracket is
twice the vector product. At the static background let temporal links
be identity and spatial links exp(−i C_i·σ/(2L)). Here C_i are three
real colour vectors. Define P(C)=Σ_(i<j)|C_i×C_j|². Write S for the
sum of deficits without β. By CT1,

    S(C)−S(0) = r P(C)/8 + O(r |C|⁶/L²).

The fast subspace has nonzero **spatial** Fourier index, with every
temporal index retained. Let D be the infinitesimal site-gauge map
in left link coordinates, H the literal Hessian of S in link
exponentials, J=D*D, and H_T the compression to ker D*. In these
formulas D and H are restricted to fast modes. The correction to
the negative log density at Gaussian order is

    W(C)=½ log det H_T − ½ log det J.                  (FT1)

Use differences from C=0. Determinants run over real degrees of
freedom, equivalently all complex Fourier symbols with their actual
multiplicities. No doubling of conjugate momenta.

Here is the precise original-law meaning. Allow *all* spatially
homogeneous link variables at each time as base coordinates, with
their product Haar density. At each such background use a local
orthonormal frame of the fast transverse space, exponentiate those
link perturbations on the left, then apply site transformations exp η
with η of zero spatial average at each time. At zero perturbations
the differential is the orthogonal sum of the homogeneous directions
(with fixed volume scaling), the transverse frame and D. J is invertible
there near identity. The inverse function theorem gives a genuine
local chart, without quotienting a putative subgroup of mean-zero
gauge maps. The orbit Jacobian at η=0 is proportional to √det J.
At other small η, left translate the differential back, replacing η
derivatives by their Maurer–Cartan matrix. Its spatially constant
part is tangent to the homogeneous base at zero perturbation and is
eliminated by the base columns. Its fast projection contributes a
factor independent of C. The action is independent of η. Its first
fast derivative vanishes by translation symmetry even off the commuting
valley. At identity H_T is strictly positive at fixed box. Thus for
a sufficiently small fixed chart with a smooth cutoff equal to one
near zero in the transverse fibres and a common gauge cutoff, ordinary
Laplace integration gives, at the indicated static points,

    −log[density(C)/density(0)]
       = β(S(C)−S(0)) + W(C)−W(0) + O_(L,N)(β⁻¹).     (FT2)

Indeed after scaling by √β the odd cubic and linear amplitude terms
integrate to zero and the residual is Gaussian dominated on a smaller
chart by the positive Hessian. Equivalently use the smooth parameter
Morse lemma and Taylor expand its amplitude. The same estimate holds
for any fixed finite number of C derivatives at fixed box by that
lemma. Normalization cancels from this ratio. This is a local piece
of the original periodic Wilson law. It is not the full marginal
over all gauge patches. No uniformity of the Laplace error in L,N
is imported below.

## FT2. Strict negative sign for every temporal frequency

Take C_i parallel, with signed components θ_i, |θ_i|≤1/2. The flat
curl Hessian is the covariant difference squared on transverse
directions. For each colour shift 0,±θ, J has scalar symbol

    4 sin²(πk/N) + 4 Σ_i sin²((2πn_i+θ_i)/(2L)).

Indeed the linearized plaquette is the alternating pair of covariant
differences, with commuting translations. Three transverse logarithms
minus one gauge logarithm in FT1 leave one log per colour. Both charged
sums agree by momentum reflection. Exclude n=(0,0,0) for **every** k.

Fix axis 1, v=L² sin²(θ₁/(2L)), t=L² sin²(πk/N),
x=t+Σ_(i=2,3) L² sin²((2πn_i+θ_i)/(2L)), and

    D_L(x) = sinh²(L asinh(√x/L))
           = [T_L(1+2x/L²)−1]/2,
    u = sin²(θ₁/2) = −D_L(−v).

Here T_L is Chebyshev's polynomial. Multiplication over n₁ leaves
D_L(x)+u up to a constant independent of v, by the roots of T_L−cos θ₁.
For the transverse zero index divide by x+v to remove the spatial
constant. The logarithmic derivative in v of this special term is

    D_L'(−v)/(D_L(x)−D_L(−v)) − 1/(x+v) ≤ −1/(4+x+v).   (FT3)

Take continuous extensions. To see this, D_L=Σ c_j x^(j+1),
c₀=1, c_j/c_(j−1)=2(1−j²/L²)/((j+1)(2j+1)) for 1≤j<L,
by the Chebyshev equation. On [−1/16,∞), D_L''≥1/2: on the
negative part use the alternating decreasing terms starting with
2c₁−6c₂/16, c₁≥21/64, c₂≤2/45. Thus 0<D_L'(−v)≤1
(by the same alternating estimate) and the secant slope exceeds
the left derivative by at least (x+v)/4. This proves FT3.

Each other transverse index contributes between zero and 1/D_L(x).
For centered integer representatives let

    a(0)=0,  b=|i|−1/12,
    a(i)=64(z−z³/6)², z=3.14 b/8,    1≤|i|≤4,
    a(i)=4 b²,                         |i|>4.

Then x≥t+A with A=a(n₂)+a(n₃). Use distance modulo L, the sine
chord bound and monotonicity of L sin(π b/L). For nonzero pairs
A≥5. Consequently

    (5+t)/D_L(x) ≤ 1/P₈(A),
    P₈(A)=1+21 A/64+21 A²/512+165 A³/65536+11 A⁴/131072.

The coefficients are monotone in L. The exact rational sum over
0<max |n_i|≤8 plus the tail is <0.709. For shell m>8 use 8m
points, A≥3m² and the last monomial, bounding the tail by
8·131072/(11·3⁴·6·8⁶). See [checker](../../scripts/check_ym_tg185.py).
Since x+v≤t+3/16 on the special term, the whole one-colour,
one-k derivative is at most −1/[4(5+t)]. Thus the *nonconstant*
determinant decreases in each |θ_i| in this box. Including the
removed factor reverses the comparison for each nonsingular product.

In particular put h_(L,N)=r⁻¹ ∂²_(θ₁)W(0). The two colours cancel
the factor 1/2 from v''(0). At v=0 the magnitude of the special
derivative is 1/t−1/D_L(t)≤4/(1+t), by D_L(t)≤sinh²√t for
t≤1 and the trivial bound for t≥1. Therefore

    −(4/r) Σ_k 1/(1+t_k) ≤ h_(L,N) ≤ −1/(20r).         (FT4)

The sum is bounded at bounded aspect by t_k≥4 dist(k,Nℤ)²/r².
The sign is independent of period, with no ground-state replacement.
Global conjugation, independent coordinate reflections and cubic
symmetry extend this Hessian at zero to h times the identity for
W/r on all nine components.

## FT3. Actual noncommuting quartic log in the same constrained determinant

For small |C| uniformly at fixed aspect,

    [W(C)−W(0)]/r =
        h_(L,N) |C|²/2 − 11 P(C) log L/(24π²) + O(|C|⁴).  (FT5)

The O term is bounded uniformly, including the finite quartic.
Here is the derivation to specify both the sign and the orbit correction.
Write M=H+D D*. Schur complementation in the orthogonal splitting
with longitudinal isometry D J^(−1/2) gives the exact fast symbol

    ½ log det M − log det J + ½ log det(D* M⁻¹ D).       (FT6)

Do not omit the last determinant at off-shell backgrounds.

To justify taking the logarithmic coefficient, let p be the centered
four-momentum in radians and b_i=C_i/(2L) in quaternion coordinates,
b₀=0. The symbols are analytic functions of p,b near zero. With
A_i=2[b_i]×, ∇_i=ip_i+A_i, F_ij=[A_i,A_j], their principal parts are

    D=−∇,  J=−Σ∇_i²,  M_ij=δ_ij J−2 F_ij.

Indeed the exact gauge variation is η(x)−Ad(U_i)η(x+i).
Give link logs, their variations and p degree one. The degree-two
plaquette logarithm is the difference curl plus the bracket of the
two link logs, by multiplying the four exponentials. The deficit
begins with half its squared norm. Left exponential rather than log
variations change the link log only from degree two onwards. Twice
varying the degree-four term gives the square of
∇_i y_j−∇_j y_i plus twice the pairing of the background curvature
with [y_i,y_j] for i<j. Integration by parts gives one −F_ij from
the curl after adding D D* and the other from the bracket. Higher
terms in H,M have degree ≥3. This argument is at a constant
background with a p,−p variation, so differences on the background
vanish and differences on the variations have the stated leading symbols.

Divide M,J by |p|² and D by |p|. At b=0 the normalized elliptic
symbols have uniform positive lower bounds by the lattice sine
inequality. On |b|≤c|p| with c sufficiently small the scaled symbols
and inverses have bounded derivatives through order six in b/|p|,
and differ from the principal expressions by O(|p|) with the same
derivatives near zero, by analyticity and compactness of the unit
sphere. Away from zero use compactness of the zone. The excluded
spatial zero gives |p|≥2π/L. Hence fourth-order replacement costs
O(|C|⁴ L⁻⁴ Σ |p|⁻³)=O_r(|C|⁴). Odd total orders vanish by
spatial inversion. The sixth-order remainder is bounded by
O(|C|⁶ L⁻⁶ Σ |p|⁻⁶)=O_r(|C|⁶). These sums follow by counting
shells of radius L|p| with O_r(m³) points per unit shell.

For the principal symbol use |p|=1 in the angular calculation.
Let S=Σ_ij tr(A_i² A_j²), T=Σ_ij tr(A_i A_j A_i A_j).
Then Σ_ij tr F_ij²=2(T−S). With J=1−2i p·A−Σ A_i² the angular
mean quartic in log det J is

    −S/2 + S − 4(2S+T)/24 = −Σ tr F_ij²/12.

This uses the sphere second moment δ/4 and fourth moment equal
to the three pairings over 24. The first two terms of FT6 reduce
to one scalar log determinant and the spin contribution
−tr(F_matrix²)=Σ tr F_ij²; the linear spin trace vanishes.
For the last term, M∇=∇J+B with B_i=−Σ_j[A_j,F_ji] cubic
by the commutator rule. Thus ∇* M⁻¹∇=I−∇* M⁻¹ B J⁻¹.
The quartic trace correction averages to zero because the linear
coefficient flanking B_i in the cyclic trace is
−A_i+4p_i p·A. The omitted log powers start at order six.
This explicitly checks the off-shell projection at logarithmic order.

Finally a smooth degree −4 kernel summed on the momentum grid
gives r L⁴ log L/(8π²) times its spherical mean plus O_r(L⁴).
Integrate outside a ball of radius const/L up to fixed radius.
The unit sphere area is 2π² and grid density r L⁴/(2π)⁴.
Cell errors are bounded by integrating O_r(L⁻¹ |p|⁻⁵) there
times the density; the bounded inner shell costs O_r(L⁴).
The omitted nonzero temporal axis alone costs O_r(L⁴) by Σ k⁻⁴.
Since Σ tr F_ij²=−4 P(C)/L⁴, multiplication by 11/12 proves FT5.

## FT4. Test the bare rotor scale in both orders

For static backgrounds put C=β^(−1/3) X in the classical plus Gaussian
calculation. Uniformly for X in a fixed ball and bounded positive aspect,

    β^(1/3) [β(S(C)−S(0)) + W(C)−W(0)]/r
      = [1/8 − 11 log L/(24π² β)] P(X)
        + β^(−1/3) h_(L,N) |X|²/2 + O(β⁻¹ + β^(−2/3)/L²).

At fixed L,N the local FT2 error after rescaling is O_(L,N)(β^(−2/3)).
At fixed box the positive bare quartic therefore survives on this
scale. Along β=(11/(3π²)) log L+o(log L) the displayed quartic
coefficient instead tends to zero. More generally the displayed
coefficient changes sign across this slope. This comparison is in
the defining trace normalization β=4/g₀², with the slope as an
explicit hypothesis, not a proof of the selected trajectory.
A negative quadratic fast correction cannot supply a positive
confining Hessian. Neither observation proves a vanishing physical
gap or instability of the full integral. At the matched slope
the logarithm is as important as the bare term. Higher orders and
the omitted part of the law cannot be classified by the fixed-box
Laplace error. In particular CT3's compact spectral limit cannot
simply be inserted into CT4 using the bare kinetic and potential
coefficients.

There is a distinct clock issue. For time-varying homogeneous C_i(t)
with identity temporal links, the exact electric part per time step
is β L³ Σ_i s(U_i(t+1) U_i(t)⁻¹). Its quadratic term is
β L Σ_i |C_i(t+1)−C_i(t)|²/8. This follows by quaternion inner
product, with relative error O(max |C|²/L²) by the sphere exponential
metric and chord expansion in the small ball. A mode
C_i(t)=X_i cos(2πk t/N) with 0<2k<N consequently costs
β L N sin²(πk/N) |X|²/4 to quadratic order. FT5 at static C has
no such kinetic information. The next calculation is the two-insertion
fast log determinant at external frequency 2πk/N minus its value at
zero. It must keep the gauge orbit Jacobian, longitudinal Schur term,
both time orientations and the ordered original period. Even matching
the kinetic logarithm would leave the nonperturbative remainder and
actual signed BC5 propagation through the spatial exterior.

### FT4a. Finite-frequency kinetic logarithm

This next calculation can be carried out at quadratic order. For
C₁(t)=λ X cos(2πk t/N), C₂=C₃=0 and fixed integer k>0, keep the
same fast subspace. Write W_k(λ) for FT1 here and W_static(λ) for
the constant λ X. With q=2πk/N,

    [λ²](W_k−W_static/2)/r
       = −11/(24π²) · (qL)² |X|² log L/2 + O_(r,k)(|X|²).   (FT7)

The factor 1/2 accounts for both temporal Fourier coefficients of
the cosine. This concerns derivatives at zero, without a claim of
uniformity in growing k. Here are details of the subtraction.

At fixed spatial frequency D,H,J,M preserve the entire time block.
Use FT6 on it. At zero field each first derivative connects p to
p±q e₀. In a trace the second derivative returns to p. For an
invertible block O the coefficient of λ² in log det is the trace
of O₀⁻¹ O₂ − (O₀⁻¹ O₁)²/2, subscripts denoting Taylor coefficients.
Apply the inverse product rule as well inside the last term of FT6.
Thus there are two ordered external signs, each with amplitude
product 1/4. The corresponding static term subtracts the value of
each ordered kernel at q=0 with that same weight. This cancellation
precedes any absolute momentum bound.

For |p|>2|q| the quadratic kernel per unit link background has
degree −2 at leading order. More explicitly divide D by |p| and
H,J,M by |p|² and differentiate in link amplitude divided by |p|.
Their coefficients through degree two are analytic in |p| and q/|p|
near zero radial scale with bounded derivatives through order four
in q/|p| for |q|/|p|≤1/2. This follows by the same plaquette
multiplication as FT3, now counting a background difference as
one additional degree. The intermediate inverse symbols at p±q e₀
are uniformly bounded after scaling by the sine inequality.
The order-zero radial terms are precisely FT3's continuum operators
with ∇=∂+A and F including ∂₀A₁. Away from p=0 use periodic smooth
symbols. The even difference therefore costs errors bounded by

    const |X|² L⁻² Σ_(|p|>2|q|) (q² |p|⁻³ + q⁴ |p|⁻⁶) = O_(r,k)(|X|²)

after retaining the principal q² term. The first error is the
lattice remainder, the second the fourth external derivative.
In the omitted ball there are O_(r,k)(1) grid points and all
intermediate spatial frequencies remain nonzero. Rescaling by L
bounds each contribution by O_(r,k)(|X|²). This is why the spatial
zero exclusion must be kept for the whole time block.

For the principal scalar log det J, the seagull (second-order
vertex) is independent of q. Per ordered trace tr A₁(q) A₁(−q),
the bubble is 2 p₁²/(|p|² |p+q e₀|²), since the first vertex is
−2i p₁ A₁. On the unit sphere its q² coefficient averages to
8/24−2/4=−1/6. The spin term gives +2 by the two antisymmetric
orientations of F₀₁ and the same quadratic log expansion as FT3.
The longitudinal determinant contributes zero to the logarithm:
B₁=−∂₀² A₁ already contains q², the quadratic commutator in B
vanishes for a single fixed colour, and the linear flank at q=0
has vanishing angular average as in FT3. The log square in B starts
at q⁴. The net coefficient is 11/6. The two signs together give
Σ tr A₁(q) A₁(−q)=−λ² |X|²/L², using the adjoint trace and
cosine normalization. The FT3 radial sum proves FT7.

Adding the classical electric term, the coefficient difference
per r is therefore

    (qL)² |X|²/2 · [β/8 − 11 log L/(24π²)] + O_(r,k)(|X|²)

for β=O(log L). The same leading subtraction occurs in kinetic
and quartic terms. A calculation changing only the potential while
keeping the bare clock cannot use this result. The unresolved term
is the **full** finite-frequency response of the interacting
conditional integral beyond FT1, including its dependence on the
two calibrated marks. FT7 has no bound on this term on the ordered
calendar.

## FT5. Verification and disposition

[Local checks](../../scripts/check_ym_tg185.py) give the exact Chebyshev
coefficient identity and rational transverse majorant 0.70841061
(rounded), 28 finite boxes with all temporal frequencies tested, 64
Wilson Hessian symbols, 12 small-momentum principal comparisons and
120 static angular evaluations using the normalized 24-cell vertices. The
latter reproduce the spherical second and fourth moments by sign
symmetry and counting supports. At N=L, h is approximately −0.579825,
−0.606372, −0.613399 for L=8,16,48. A first numerical principal-symbol
test used backgrounds outside the positive-Hessian neighbourhood and
failed the log check. The replay restricts the background norm to
0.05 times the momentum norm. No off-region positivity is claimed.
The figure uses direct finite sums. A separate two-frequency continuum matrix-jet check on the same 24 directions at external shifts 0, ±0.001 gives the scalar, spin and longitudinal second coefficients (0.333333, −4.000000, 0.00000021), with two ordered slots and unit imaginary charge. The continuum jet check does not evaluate the full lattice temporal Hessian. The differential, Laplace,
uniform remainder and sum-integral arguments above are analytical,
not certified by floating tests. [Lean](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean)
and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) supply
algebra only. No CI, kernel replay or independent acceptance.
The [OG5](YMClayP408OverlapLoopGram20261214.md) obligations and
same-H scope stand. Both Clay flags remain false.
