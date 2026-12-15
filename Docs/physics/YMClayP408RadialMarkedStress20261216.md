# P.408 · Radial evaluation of the complete marked Ward stress

16 December 2026 · Johl Brown / DASHI, ChatGPT-assisted · #1589 at
9c447276. Continue [OSR9](YMClayP408OddSlabResponse20261216.md),
[PM10, PM14–20](YMClayP408PhysicalMarkedScore20261215.md),
[SC1–9](YMClayP408ShiftedScore20261214.md) and
[the completion cut](../roadmaps/YMClayP408CurrentCompletionCut20261215.md).
Wilson [action](https://doi.org/10.1103/PhysRevD.10.2445),
Lüscher [transfer](https://doi.org/10.1007/BF01614090),
Kennedy–Pendleton [staple law](https://doi.org/10.1016/0370-2693(85)91632-6),
[Bessel recurrences](https://dlmf.nist.gov/10.29),
[product](https://dlmf.nist.gov/10.21.E15) and
[large argument expansions](https://dlmf.nist.gov/10.40).
For related ratio methods see [Segura](https://arxiv.org/abs/2105.02524).
Haar conditioning, Peter–Weyl and graph coloring are standard. The
marked stress, estimates and truncation below are DASHI deductions.
Retain Bałaban, donor, JMD and reviewer provenance under the
[attribution policy](../SourceAttributionPolicy.md).

## RMS1 · The insertion at a mark

Use defining SU(2), the nonaliased original periodic four-dimensional
Wilson law, spatial coupling s in [s_*,β] as in PM16 and temporal β.
For link e use the six weighted staples h=Σ c_i w_i, r=|h|, B=Σ c_i,
X=B−u·h and P=(B²−r²)/2. Here u is the link quaternion. Thus B is
4s+2β or 6β. No link or time boundary is fixed in the final integral.
Write a_e=+1 spatially and −1 temporally. With PM10 notation put

    k_e=(X²+2P)/(2B+3),   K=Σ a_e k_e,
    A(r)=I₂(r)/I₁(r),   λ_n(r)=I_{n+1}(r)/I₁(r),
    C_n=n(n+2),         l_n(r)=r ∂_r log λ_n(r).

Let W_n be any integrable finite spin component in u with label n
(twice spin), with arbitrary bounded dependence on all other links.
Conditional expectation T_e in the actual law satisfies

    T_e W_n = λ_n(r) W_n(h/r),
    T_e(X W_n) = [B−r A(r)−l_n(r)] T_e W_n.

The first identity follows by translating the central kernel. For the
second differentiate the normalized conditional integral in the radial
variable at fixed direction with W_n frozen. At r=0 use λ_0=1,
λ_n(0)=0 for n>0 and l_n(0)=n. The conditional Haar Ward identity
T_e[(|grad S|²−ΔS)W_n]=−C_n T_e W_n gives, by PM10a,

    T_e(k_e W_n) =
      [B−r A(r)−3B/(2B+3)+C_n/(2B+3)−l_n(r)] T_e W_n.       (1)

In particular replacing the star by its conditional mean **alone**
misses a mark term. No division by a conditional mark is used.

## RMS2 · Exact connected pairing and overlapping loops

Define H_e=B A(B)−r A(r), J_{en}=C_n/(2B+3)−l_n(r).
Let Π_{en} project only the e variable onto its Haar label n. Then

    Cov(W,K) =
      Cov(W,Σ a_e H_e) + Σ_e a_e Σ_{n>0} E[J_{en} Π_{en} W].    (2)

Indeed apply (1) one link at a time and subtract the unmarked expectation.
The coefficients are independent of u, and l_0=0. No independence
between overlapping stars is invoked. For W=W_E−R W_M of PM18 use the
literal transported placements and instantaneous R. In particular
E W=ε(R−1), so the first covariance has a generally nonzero subtraction.
The two terms in (2) together enter with factor −1/[4s(E+ε)] in
the derivative of log R. The PM18 mark derivative already canceled
the Ward Laplacian there. J is the correction for inserting k_e
at a mark, not another mark derivative. On disjoint placements the
spin projector acts on just the incident factor. The identity works
also for each fixed blank insertion with the corresponding PM10 a_e.

The Bessel product gives the absolutely convergent positive sum

    H_e=4P Σ_{k≥1} j_{1,k}²/[(B²+j_{1,k}²)(r²+j_{1,k}²)],

where j_{1,k} are the positive zeros of J₁. Every r² is an affine
combination of the length-at-most-six closed walks w_i·w_j of OSR9.
The weights include all spatial-temporal cross terms. This replaces
the whole blank stress by one increasing function of dispersion P
per star. It does not replace the signed covariance by a positive
sum. Both periodic arcs are already included in W. Equivalently,
in the replica expansion apply the conditional identity in each
trace before subtracting the ordinary normalization, using the
actual neighbors through each seam.

## RMS3 · Size and sign of the correction

For fixed n, l_n(r)=C_n/(2r)+O_n(r⁻²) as r tends to infinity by
the Bessel expansions and recurrence. Also
A(r)=1−3/(2r)+3/(8r²)+O(r⁻³). For r≥B/2 and B large this gives

    |J_{en}| ≤ C(n) (1+B−r)/B²,
    |H_e−(B−r)| ≤ C (1+B−r)/B².

Here B−r≤X on every configuration. On r<B/2 one has X>B/2,
0≤H_e≤B and 0≤l_n≤n. For the last inequality factor λ_n into
I_{k+1}/I_k for k=1,...,n. Each ratio is the mean of x on [−1,1]
under density proportional to exp(rx)(1−x²)^(k−1/2), so its derivative
is positive. Dividing the ratio by r gives a decreasing function by
the J_k product, a positive sum of 2/(r²+j_{k,i}²). Thus each
logarithmic derivative with respect to log r lies in [0,1].

Using [BA93](YMClayP408ContinuousBlockWeld20261211.md) at its admitted
fixed-moment scope, X has bounded moments of every fixed order.
Hölder or Markov with moment 3p on the exceptional event therefore gives

    ||J_{en}||_p + ||H_e−(B−r)||_p = O_{n,p}(B⁻²)                (3)

for fixed finite p≥1 and fixed n. The estimate is uniform in link,
volume and s on that scope. Without any moment assumption, for n=1
the conditional Ward inequality A(r)≤2r/(2r+3) and
l_1=r/A−3−rA alone need not give a sharp comparison. Instead use
the Riccati equation for g=l_1,

    r g' = 3−(2+2rA+g)g.

It follows by differentiating A'=1−3A/r−A². At g=3/(3+2r)
the right side is strictly positive for r>0, while this barrier
decreases. Since g=1+O(r²) at zero, g>3/(3+2r) for r>0.
Hence J_{e1}<0 for B>0, including r=0. In contrast for n>2B+1
the bound l_n≤n implies J_{en}>0. No spin-independent sign can be
used, and even a common negative coefficient multiplies a signed mark.

## RMS4 · Remove the imposed spatial Casimir ceiling at the endpoint

Assume the literal endpoint mark is a finite sum of simultaneous
link-label components with **sum of sup norms** ≤a^(−q) for fixed q,
including calibration and placements. Use the original disjoint
reflected supports, finite physical blanks and PM16 translation guards.
This is an explicit restriction. A bound on the sup of a sum does
not imply it. Keep translated, conjugate and reflected components
together. Haar label projections commute with left and right gauge
actions, so the decomposition preserves gauge invariance.

Define the cost of a component by

    U=Σ_e min(C_{n_e}/β,n_e).

For β≥1, r≤6β the preceding sphere density gives
(2k+1) E x=r E(1−x²)≤2r(1−E x). Consequently

    −log λ_n(r) ≥ Σ_{k=1}^n (2k+1)/(12β+2k+1)
                 ≥ (1/15) min(C_n/β,n).

The last step splits n≤β and n>β, using the largest denominator
for the whole sum. Color the graph of links sharing plaquettes with
at most 19 colors (six incident plaquettes, three other links each).
One color carries ≥U/19 of this component's cost. Conditional on
its complement its links are independent and the mark on the other
disjoint support is fixed. Simultaneous use of RMS1 therefore gives

    |E[component × partner]| ≤ exp(−U/285) ||component||∞ ||partner||∞.

This holds also for the original placement before any spectral fold.
It requires neither small staples nor independent boundary laws.
At the isotropic endpoint discard components with U>L^(5/4),
L=log(1/a) in fixed units. Telescoping the two factors gives error
O(a^(−2q) exp(−L^(5/4)/285)) in each BC5 moment, smaller than
every power at each fixed physical separation and period. Apply
this only to the endpoint, before transporting. No truncation error
is divided by D_j until the fixed-j positive inner limit is taken.

For retained components split n_e≤β and n_e>β. Then

    Σ C_{n_e} ≤ β U + 3 U² = O(L^(5/2)).

This uses Σ n_e²≤(Σ n_e)² on the high labels. On the original
β comparable to L calendar the PM20 backward heat multiplier on
[s_*,β] is at most exp(O(L^(3/2) log L)), including the favorable
temporal sign. The PM16 weak-interval comparison at s_* still beats
two such caps by its exp(−c/[a(1+β)]) factor. SC5 with its existing
n_grid comparable to L³, η=L⁻² also beats them by exp(−cL²),
including polynomial score, support, 1/s_* and inverse regularizer
costs at fixed positive endpoint limit. No change of grid is needed.
For (2) one may first apply SC5 to the PM18 K slots as originally
defined, or split the local terms into the two separated slots before
compression. In the latter case use the simultaneous component sum
and l_n≤n, so the extra local factors are polynomial in L or volume.
No claim of equality between separately projected integrands is needed.

Thus for this class even unbounded initial Casimir inventories require
no independent PM20 ceiling. Use ε equal to the retained endpoint
D_β/16 and transport the retained mark exactly. Its endpoint D,E
have the original ordered limits. At an endpoint strictly below the
PM14 threshold with fixed slack the last passage still forces the
signed (2) integral with positive denominator 4s(E+ε) to equal log 2.
The restriction on component sums, mark admission and the common
positive endpoint premise remain. Arbitrary spin growth in the
transported interior was never inferred to be harmless.

## RMS5 · What the local gain leaves

For the surviving low labels (3) controls a local correction, not its
pairing relative to a late D_j. The leading coherent term is the
spatial minus temporal sum of B−r. In fact with V_e=Σ c_i |w_i−h/B|²
one has V_e=2P/B and exactly

    B−r = V_e/2 + (B−r)²/(2B).

Consequently replacing by V_e/2 costs O_p(1/B) per star, larger
than (3). A uniform-field test with all staples identical gives zero
dispersion. A slowly varying abelian curvature with opposite signed
plaquette angles on the two sides of a link can instead have balanced
tangential sum and a positive quadratic deficit. The following calculation
sums this signed quadratic term over link directions before any
absolute estimate. The nonlinear remainder remains open at the actual
marked scale. Neither the local estimates nor the endpoint truncation
yield the BC5 relative margin. The sole B2/L5 dynamical theorem is open.

[Local checks](../../scripts/check_ym_radial_marked_stress.py) cover
finite algebra, sphere quadrature, truncation constants and quadratic controls.

## RMS6 · Sum the directional term and test its sign

The dispersion sum can be evaluated without a chart. Put
T_e=h−(u·h)u (here T_e denotes a tangent vector only in this section).
Then P/B=X−(X²+|T_e|²)/(2B). For any bounded W avoiding the
participating links use the PM10 Ward identity on |T_e|², obtaining

    Cov(W,Σ a_e P_e/B_e)
      = Σ a_e [(1+3/(2B_e)) Cov(W,X_e) − Cov(W,X_e²)/(2B_e)].

For general smooth W also subtract Σ a_e E[Δ_e W]/(2B_e).
The unweighted incidence in Σ a_e X_e is exactly four times the
weighted spatial deficit. The B-dependent incidence on a temporal
face is 3(1/B_sp−1/B_t) times its weighted deficit, so it disappears
only at isotropy. This explicitly recovers the original score inside
the purported leading estimate. Replacing the discrepancy by a small
relative error would be circular.

There is also a direct test of the signed geometry. Linearize about
identity on the periodic torus, using one Lie generator of unit
quaternion speed. Let p and t be the spatial and temporal lattice
momenta with components 2 sin(k_mu/2), using link midpoint phases.
For a nonzero spatial momentum use a spatially transverse amplitude
v with time component zero and p·v=0. Write x=|p|², y=t² and use
Parseval normalization. The quadratic coefficient of Σ a_e P_e/B_e
per squared amplitude is

    Q_T = 2s x − (s x+β y)²/(2 B_sp).

Indeed the plaquette linearization is the exterior difference
i(p_mu v_nu−p_nu v_mu). The linear force is its weighted adjoint
difference, (s x+β y)v on spatial links and zero on temporal links.
X² has no quadratic term. For spatially longitudinal v parallel to
p and zero temporal component the weighted force is β y v and
−β t p·v respectively, giving

    Q_L = β² y [x/B_t−y/B_sp]/2.

A full gradient has zero curvature and zero response. These are tests
on real configurations by pairing conjugate modes. At s=β the
transverse coefficient divided by β is 2x−(x+y)²/12, positive at
(x,y)=(4,0) and negative at (1,4), both attained on sides divisible
by six and even time period. The longitudinal coefficient also has
both signs. For H the same quadratic coefficients at isotropy are
multiplied by the strictly positive derivative (r A(r))' at r=6β,
because B−r and P/B agree to second order. Thus even the exact
unmarked radial sum has both directions of variation arbitrarily
close to flat configurations. This rules out a pointwise sign
argument. The sign of a BC5 covariance remains a separate question.

The next estimate must retain the pairing with the filtered marks.
A concrete calculation is the response of the two transverse terms
after time summation with the actual second and fourth folded
differences, including the contact from the force square. The
quadratic check alone does not justify a Gaussian replacement.

## RMS7 · Both periodic returns in the transverse quadratic test

One can actually do the preceding time sum for the quadratic tangent
model. Fix x>0, one real transverse coordinate q and N periodic times.
Its precision is L=s x I+β Δ_time with positive difference Laplacian.
Use the even quadratic mark q², the scalar analogue of a pair of
opposite momentum curvature modes. This model tests the sign argument
only. Set cosh ω=1+s x/(2β). Solving the periodic recurrence gives

    C(t)=E[q_0 q_t]=(exp(−ω t)+exp(−ω(N−t))) /
                         [2β sinh ω (1−exp(−ωN))],    0≤t≤N.

For the centered covariance of squares use 2C(t)². Let δ_b be the
centered second difference at spacing b and take D=δ_b(2C²)(t),
E=δ_b²(2C²)(t), 2b<t<N−2b. The cross-return constant disappears
and both exponentials have the same multiplier. Hence exactly

    E/D = 4 sinh²(b ω),
    ∂_s log(E/D)= b x coth(b ω)/(β sinh ω) > 0.

To see which part of RMS6 supplies this sign, the full time insertion
is Q=2s x Σ q_i²−Σ(Lq)_i²/(2 B_sp).
For the raw folded products W_D,W_E the connected insertion of
Σ(Lq)_i² equals E[Σ ∂_i² W] by Gaussian integration by parts.
For each separated q_0² q_t² this contact is 4C(0), annihilated by
both stencils. For the remaining term differentiation of the
normalized law gives Cov(W,Q)=−4s ∂_s E[W]. Thus the negative
off-shell part has zero combined pairing here and the actual
unregularized logarithmic response in this model goes in the
opposite direction to a falling ratio. This calculation would fail
if one charged absolute values mode by mode.

Taking x of order a² times a fixed nonzero physical momentum squared
and b of order 1/a gives a finite ratio at isotropy, tending to zero
as that physical momentum goes to zero. The quadratic calculation
does not supply a mass. For the interacting law the next calculation
is the signed correction to this cancellation from the curved Haar
force, specifically the centered X² term of RMS6 together with the
difference H−P/B and J on the **same** folded products. RMS6 warns
against evaluating these separately by recycling the score identity.

## RMS8 · Eliminate the same-star remainder before proceeding

In fact the tempting correction at the end of RMS7 has an exact
degeneracy. For a single link write c=Cov(W,X), d=E[Δ_e W],
j=Σ E[J_{en} Π_{en} W]. From (1) and the unscaled Ward identity,

    Cov(W,H)+j = Cov(W,k_e) = c−d/(2B+3).
    Cov(W,P/B) = (1+3/(2B)) c − [Cov(W,X²)+d]/(2B).

Subtract to obtain the **entire** local correction

    Cov(W,H−P/B−X²/(2B)) + j =
         −3 c/(2B) + 3 d/[2B(2B+3)].

Thus even its complete evaluation returns the same unknown covariance.
This rules out using local radial precision alone to compare the
interacting response with RMS7. The first genuinely different term
to compute is a two-star insertion at distinct times. For links e,f
sharing no face, condition on their common complement. Their laws
are independent there, and each radial coefficient avoids both links.
For W_{nm}=Π_{en}Π_{fm} W one gets exactly

    E[W_{nm} (k_e−E k_e)(k_f−E k_f)] =
      E[W_{nm} (H_e−E H_e+J_{en})(H_f−E H_f+J_{fm})].

For the third cumulant also subtract E[W_{nm}] Cov(H_e,H_f).
This follows by two conditional integrations, including the unmarked
case n=m=0. In particular only the covariance of the exterior radial
variables enters the subtraction. The next comparison is between this
separated return and the adjacent-time contribution sharing a temporal
plaquette, where two such substitutions would incorrectly discard
the conditional covariance. Keep the full signed orientation sums.

## RMS9 · Adjacent return and its signed plaquette sum

Take distinct e,f sharing one face p with coupling γ. Condition on all
other links, absorbing fixed factors and inversions into Haar variables
u,v. The conditional exponent is a·u+b·v+γ c with c=u·v. Let
D_e=2B_e+3, h_e=|grad_e S|²−Δ_e S in this section. For a blank W
independent of both links write cum for the third joint cumulant.
The exact answer is

    cum(W,k_e,k_f) = cum(W,X_e,X_f) + Cov(W,L_ef),
    L_ef = [γ²(4+2c²)−γ c (9+3D_e+3D_f)]/(D_e D_f).            (4)

Indeed k_e=X_e−(h_e+3B_e)/D_e. The two single Ward contacts are
Δ_e X_f=Δ_f X_e=3γ c. For the double contact write z_f=b·v+γ c.
Then h_f=|b+γu|²−z_f²−3z_f and

    Δ_e h_f=−6γ b·u−2γ²(1−c²)+6γ z_f c+9γ c.

The conditional v integration of Δ_v c against the Gibbs law gives
E[b·u+γ−c z_f | u,outside]=3 E[c | u,outside].
Hence E[h_e h_f | outside]=E[γ²(4+2c²)−9γc | outside].
This proves (4) including the mean subtraction. For disjoint stars
the same Ward computation has no contact. For marks meeting either
link, the product rules are essential. Explicitly with W₀=W−E W
and bars denoting subtraction of actual means, the full correction
to cum(W,X_e,X_f) is

    −E[Δ_e(W₀ barred X_f)]/D_e − E[Δ_f(W₀ barred X_e)]/D_f
    + E[Δ_e(W₀ h_f)]/(D_e D_f).

This last formula can be used without differentiating a conditional
mark law. The reverse order gives the same integral.

At isotropy D=12β+3 is common. Sum (4) over unordered distinct
link pairs in a complete blank face inventory, weighting by a_e a_f.
Each spatial face contributes 6 and each temporal face contributes
1+1−4=−2. For an ordered sum double these weights. Thus the entire
off-diagonal contact on those faces is the covariance with

    Σ_p (6 spatial or −2 temporal) [2β² c_p²−β(9+6D)c_p]/D².

The constant has disappeared. Since 4c_p²=1+χ_adj(U_p), the only
additional character in this contact is adjoint. For a partial
inventory sum the actual pair weights instead. In particular opposite
spatial links one time step apart contribute with plus sign, unlike
the total temporal face. This computation concerns the insertion of
two stresses. Differentiating a transported observable twice would
also differentiate its coefficients, its marks and its normalization.

## RMS10 · Diagonal contact and the complete blank square

For e=f the identical Ward product expansion uses Δ_e X_e=3z_e
and Δ_e h_e=−2|h|²+8z_e²+9z_e where h is the staple vector and
z_e=u·h. Under the conditional law E[|h|²−z_e²]=3 E z_e.
Thus the diagonal correction inside Cov(W,·) is

    (6z_e²+3z_e−6D_e z_e)/D_e².

In particular for any deterministic weights b_e supported on blank
links, the difference between the third cumulants with two copies
of Σ b_e k_e and two copies of Σ b_e X_e is exactly the covariance
with the sum of these diagonal terms weighted by b_e² plus (4)
weighted by 2b_e b_f. No arbitrary distant pair remains in the
**difference**. The original X cumulant itself remains. With b_e
the PM10 slice weights its sum is precisely the original spatial
deficit insertion with temporal plaquettes canceled. This is an
exact interacting-law contact computation at finite cutoff.

The next calculation is the signed connected response of the
adjoint face and the diagonal z_e² cross-plaquette products after
combining this square with the explicit s derivative of PM18.
Retain the mark derivatives and the subtraction from log R. No
strict last-passage inequality has been obtained.

## RMS11 · Complete the second derivative and test for circularity

In fact the extra terms in RMS10 cannot act as an independent
restoring force. Use τ=4s ∂_s and U=Σ a_e X_e=4s Σ_spatial(1−c_p)
on the full restoration. Put L=Σ (a_e/D_e) Δ_e and
Γ(F,G)=Σ (a_e/D_e) grad_e F·grad_e G. This L is signed.
Write m=E_s W for one transported PM18 product at a time, so τW=LW.
For any differentiable F, τ E_s F=E_s τF−Cov(F,U).
The first derivative is τm=−Cov(W,K). Differentiating once more,

    τ²m = cum(W,K,K) + Cov(W,LK−τK) + 2 E_s Γ(W,K).           (5)

Indeed cum(W,K,U−K)=E_s L[(W−m)(K−E_s K)] by Ward.
Its first product term cancels −Cov(LW,K) from differentiating
the first derivative. Directly differentiating with U instead gives

    τ²m = cum(W,U,U) − Cov(W,τU)
          −2 Cov(LW,U) + E_s[(τL+L²)W].                    (6)

Here τL differentiates coefficients only, and τU=4U. The same
identities hold for a blank variation with spatial couplings on
a fixed subset of time slices varied together, other couplings fixed.
Use the PM10 slice weights of that subset, the actual local B_e,
and τ acting only on that common coupling. There LW=Γ(W,K)=0
when the marks avoid all weighted links. Thus the **entire** RMS10
contact covariance, including the adjoint and cross-plaquette terms,
is canceled by Cov(W,LK−τK+τU). For general PM18 marks the exact
survivors are given by (6). Neither an adjoint sign taken alone nor
a positive diagonal contact gives a second-derivative reserve.

For R=(E+ε)/(M+ε) with constant ε use (5) or (6) separately on
the two transported products. Explicitly

    τ² log R = (τ²E)/(E+ε) − (τ²M)/(M+ε)
               − (τE/(E+ε))² + (τM/(M+ε))².

Freezing R inside a second derivative would miss the last two
terms. This exhausts the same-star and mixed Ward contacts through
second order. The next genuinely nonlocal calculation is to bound
the difference of the two **separated** connected U insertions in
(6) after these normalized squares are subtracted, for example by
keeping the original two temporal gaps between the insertions in
the transfer trace. No positivity is asserted for this difference.
