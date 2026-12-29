# P.408 · Sharp collective magnetic increment on the original SU(2) row

16 December 2026 · Johl Brown / DASHI, ChatGPT-assisted · #1589 at
ac49c94a. Continue [PI1–6](YMClayP408PolarIncrement20261214.md),
[CC1–6](YMClayP408CollectiveContact20261214.md),
[SBd1–11](YMClayP408SeparatedScoreBands20261216.md) and
[P.205](YMClayTerminalSignedPlaquetteSusceptibility20261207.md).
Wilson [action](https://doi.org/10.1103/PhysRevD.10.2445),
Lüscher [transfer](https://doi.org/10.1007/BF01614090),
Peter–Weyl and the SU(2) tensor rule as in PI3,
[Bessel integral](https://dlmf.nist.gov/10.32.E3),
[recurrences](https://dlmf.nist.gov/10.29) and
[Baricz, Turán inequalities](https://doi.org/10.1017/S000497271000002X).
Standard Laplace expansion, Haar integration by parts and Schatten
interpolation are used below. The polar estimates and their application
to the marked response are DASHI deductions. Preserve JMD, donor and
reviewer provenance under the [source policy](../SourceAttributionPolicy.md).

## SP1 · Statement and actor

At isotropy, for arbitrary real coefficients on the spatial faces of
one nonaliased slice, write O=Σ c_p O_p with O_p=1−Re Tr(U_p)/2.
On the original periodic defining-SU(2) Wilson law one has

    c₀ ||c||₂²/β² ≤ Δ(c) = E[(O(x₁)−O(x₀))²]/2 ≤ C ||c||₂²/β²,
    G(c) ≤ C ||c||₂²/β².                                        (1)

Here G is the PI2 skew Gram. This closes the one power of β left in
PI6. The lower estimate is the original P.205 test, recalled below.
The upper estimates hold with 1/[β(1+s)] in place of 1/β² for
spatial coupling 0≤s≤β and temporal coupling β≥2. Constants are
uniform under the [BA93](YMClayP408ContinuousBlockWeld20261211.md)
and [original UV §9](YMClayTerminalAllGroupUniformMarkedUV20261204.md)
fixed-moment conditions, including bounded log(β)/N on the admitted
even periodic calendar. No arbitrary frozen exterior assertion.

Use precisely the PI notation K=M C M, ρ=K^N/Tr K^N, C^(1/2) M=U K^(1/2)
and W=UρU*. Here C is the normalized electric convolution on the
physical space. For one face put

    T=C^(1/2) O_p C^(−1/2),     A=T−T*,    ||B||_W=||B W^(1/2)||_HS.

T denotes the conjugated multiplication in this note. Work on the raw
product Haar space with W supported on gauge invariants. Use the raw
product electric multiplier for the local calculations. The completed
gauge-invariant operators preserve the physical space. Put h=β^(−1/2),
d=(1+s)^(1/2), k=h d. Thus h≤k≤√(3/2). PI3–4 and BA93 give for each
fixed positive integer m

    Tr W (1+D_l)^m ≤ C_m h^(−2m),
    ||T^m||_W² ≤ Tr ρ O_p^(2m) ≤ C_m d^(−4m).                   (2)

D_l is the positive link Laplacian. The first bound uses temporal
plaquette moments with their actual β even on the anisotropic path.
For the second, conjugate O_p^m once and use PI3's weighted arithmetic
mean at the same period. No spatial moment of W is assumed here.
All polynomial shifts below act on the smooth polar columns of PI3.
Equivalently use the Hilbert–Schmidt vector Ψ=W^(1/2) with the operators
acting on its left. Bounded-degree shifts and (2) justify the indicated
limits by polynomial spin domination at each fixed mesh.

## SP2 · Direct proof of the missing power

This proof of (1) only needs low moments. For j the link label twice
spin, let c_j=I_{j+1}(β)/I₁(β). The recurrence and monotonicity of
a_j=c_j/c_{j+1} give

    asinh((j+1)/β) ≤ log a_j ≤ asinh((j+2)/β).

Indeed a_j=2(j+2)/β+1/a_{j+1} and
a_{j−1}=2(j+1)/β+1/a_j, including a_{−1}=I₀/I₁.
For each allowed ±1 shift it follows that

    log(c_{j+σ}/c_j) = −[(j+σ)(j+σ+2)−j(j+2)]/(2β)
                        + O(β⁻¹+(j+2)²/β²).

Use |asinh x−x|≤C x² for x≥0. In exponentiating the four-link
half sum or its negative, the quadratic Taylor error is bounded by
C Σ_l ((j_l+2)/β)² times a fixed polynomial in the same variables,
by the PI3 ratio bound. Hence for D=Σ_{l in p} D_l,

    T   = O_p − [D,O_p]/(4β) + R_+,
    T*  = O_p + [D,O_p]/(4β) + R_−,    ||R_±||_W ≤ C/β.        (3)

To see the norm estimate, on a fixed shift component the inputs map
to orthogonal output sectors. Square its scalar error and use (2)
and Hölder on the four commuting labels, then sum at most 16 errors.
Crucially the first-order shifts have already been recombined into
the differential commutator before taking a norm.

Write Y=||O_p||_W. On the four-link product, |∇O_p|²≤C O_p and
|D O_p|≤C pointwise by the quaternion trace. Integration by parts gives

    ∫ O_p |∇Ψ|² = Re〈O_p Ψ,DΨ〉 − (1/2)∫ (D O_p)|Ψ|²
                  ≤ C(β Y+1).

The integral sums over all columns. The product rule therefore bounds
||[D,O_p]||_W≤C(1+√(β Y)). By (2) and (3),

    Y ≤ C/d² + C/β + C √(Y/β).

Young's inequality and d²≤(3/2)β give Y≤C/d². Substitution back
into the **difference** of (3) proves

    ||A||_W ≤ C/(d √β).                                         (4)

In particular at isotropy both the original and the adjoint
conjugation have norm O(β⁻¹) in this state. Merely bounding the
absolute shift multipliers separately gives only O(β⁻¹ᐟ²).

## SP3 · Signed collective sum and matching lower test

For a single face transport the four links at time 1 to time 0 using
the original temporal links. The difference of the two plaquette
quaternions is bounded in Euclidean norm by the sum of the four
temporal plaquette chords by telescoping. The deficit is half the
squared chord to the identity. Hence the absolute difference of
the two deficits is bounded by half the sum of the two spatial
chords times that temporal chord sum. The fourth moments from (2)'s
UV inputs give Δ_pp≤C/(β d²), including s=0. Together with (4)
and the exact PI2 identity,

    0≤Δ,   0≤G,   Δ+G/2=J,   J_pp≤C/(β d²).

J is the expectation of the symmetrized commutator of T_p with T_q*,
so its entries vanish for link-disjoint faces. This sparsity holds
only after adding the two positive forms. Positivity bounds each
remaining entry by the geometric mean of its diagonals. At most 16
faces overlap each face. Summing with 2|c_p c_q|≤c_p²+c_q² proves
both upper estimates of (1), without deleting a distant increment
covariance or assuming a sign on it.

At isotropy apply P.205 to the two slices with weights z=(−c,c).
For X_p=β O_p, the opposite-edge probes h_p satisfy
E[h_p X_q]=δ_pq b_p, b_p bounded below positively for large β,
and ||Σ z_p h_p||²≤C||z||₂². Pair with Σ z_p X_p and apply Cauchy.
This gives the lower estimate of (1) on the same calendar. There is
no lower estimate here on G alone or on the velocity of a propagated
BC5 mark. The calculation controls a microscopic row, not a physical
time block.

## SP4 · Local higher powers for both orders at a marked contact

For each fixed positive integer n we strengthen (4) to

    ||A^n||_W ≤ C_n (h/d)^n.                                     (5)

The proof concerns the full polynomial products on smooth polar
columns. Inserting arbitrary spin projections between the factors
would invalidate the cancellation.

**Mixed derivative bound.** Use the four real coordinates
X_a=d (U_p−1)_a and the scaled left vector fields P_l=h ∂_l
on the incident links (including the three Lie directions). Then
Σ X_a²=2 d² O_p. Set Y=1+||(d² O_p)^n||_W. For i+j≤2n,

    ||X^i P^j Ψ||_HS ≤ C_n Y^(i/(2n)),                          (6)

where the factors denote any indicated word with multipliers on
the left. Pure derivatives are bounded by (2), since D_l is central
and dominates squared generators. Pure X powers follow by Hölder.
For a mixed word take first a single coordinate x to the power i.
Integrate the first derivative in ||x^i P_l P' Ψ||² by parts.
For M_ij the maximum over coordinates and derivative strings this gives

    M_ij² ≤ M_(i+1,j−1) M_(i−1,j+1) + C_n M_ij M_(i−1,j−1).

Indeed the differentiated weight has coefficient 2i P_l x, bounded
by C_n k. The two derivative strings in the first term are P' and
P_l² P'. Divide by Y^(i/n) and proceed by increasing total order.
On each finite diagonal the normalized numbers have bounded endpoints
and obey a_i≤(a_(i−1)+a_(i+1))/2+C_n by the quadratic inequality.
Comparison with a constant plus C_n i j on that diagonal
bounds the diagonal. Mixed coordinates follow by pointwise domination
by the sum of the pure powers. Smooth bounded coefficients on the
left cost only their sup norm. The individual coordinates need not
be gauge invariant.

**Polynomial conjugation to finite precision.** Here are details
justifying the use of differential commutators to any fixed order.
On a link, for any integer m≥2 there is a polynomial in h² D_l
of the form

    B_m(D_l)=Σ_{j=1}^m b_j(h) h^(2j−2) (h² D_l)^j,   |b_j(h)|≤C_m,

which approximates log c_l (label l, D_l eigenvalue l(l+2))
up to C_m h^(2m) (1+h(l+1))^(2m+2) when (l+1)/β≤1/2.
In this paragraph l in c_l is a spin label, not a link index.

To verify it, use the integer Bessel integral for I_q(β) and move
the angle contour down by i asinh z, z=q/β, in the convention
exp(β cos θ−i qθ). The vertical sides cancel by periodicity. After
removing exp(β(√(1+z²)−z asinh z)) the integrand becomes

    exp(β √(1+z²)(cos θ−1)+iβ z(sin θ−θ)).

For |z|≤1/2 set θ=h t. The part |t|>h^(−1/8) is smaller than any
power by Gaussian domination. On the rest Taylor expand in h through
degree 2m−1. After factoring the leading Gaussian, the exponent
correction is O(h |t|³+h²|t|⁴) and bounded on that interval. Each
Taylor remainder is bounded by C_m h^(2m) times a fixed polynomial
in |t| times exp(−t²/2). This follows from Taylor's integral remainder
and the removable quotients of sine and cosine at zero. Odd powers
integrate to zero. The resulting coefficients after removing the
Jacobian h are even analytic functions of z, with positive leading
coefficient (2π √(1+z²))^(−1/2). Taking logs preserves the uniform
expansion for sufficiently small h. Taylor expand each even coefficient
through z^(2m), including the leading exponent with prefactor h⁻²,
then subtract the q=1 value. Since z²=h⁴(1+D_l), the claimed
polynomial and error follow. Bounded β can be covered separately
by the rough polynomial spin bounds.

For a fixed word of T and T*, replace each factor by the degree 2m
Taylor sum of exp(±ad B/2) O_p, with B the sum of these four
polynomials and ad B(Y)=[B,Y]. In the W norm of a word of fixed
length the error is O_m(h^(2m)) with constants also depending on
the length. Indeed along each allowed shift the true log difference
is bounded by C h(1+h Σ l) by PI3. Its exponential in either
direction costs at most a fixed polynomial in 1+h Σ l. Taylor
expand the true scalar exponential first, then replace its log
differences by the polynomial differences. Where a label exits
the expansion interval, h(l+1) is at least c/h, so arbitrary
additional powers of h are paid by increasing the polynomial
moment in (2). Intervening shifts change labels by a fixed bounded
amount. Orthogonality for each fixed shift string and (2) finish
the estimate. No exponential of a truncated high-degree polynomial
is used on large spins.

**Counting the differentiated coordinates.** Scale each factor by
d². Its constant term is Σ X_a²/2. Every positive commutator order
has at most one undifferentiated X, a factor k, and terms of the form

    h^e f X^i P^j,      e≥0,     i+j≤2+e,

after extracting k. Here f and every fixed number of unscaled
derivatives are uniformly bounded. To see this, D_l commutes with
all the P fields. Commuting a term h^(2r−2)(h² D_l)^r through a
multiplier differentiates it at least once and leaves at most
2r−1 extra P fields. The first hit on X costs k, later hits on
smooth coefficients cost O(h), and a hit on any remaining X costs
O(k). Accounting for a hit on a coefficient with the extra h proves
the count inductively, even when the remaining X is untouched.
Products of n factors satisfy i+j≤2n+e by the same product rule.
If i+j>2n, delete up to e powers of X in a norm estimate using
|X|≤C/h. If j alone exceeds 2n, delete all X and use (2) at the
required fixed order.

Apply this first to (d² T)^n. Except for (d² O_p)^n every term has
i≤2n−1 and is bounded by C_n Y^(1−1/(2n)) by (6). The product
itself is bounded by (2), and the scaled approximation error is
bounded by choosing 2m≥3n+2. Hence Y≤C_n(1+Y^(1−1/(2n))), so
Y is bounded. In (d² A)^n every factor has a positive commutator
order and supplies k. The scaled approximation error is O(h^n)
and k≥h. This proves (5).

For dyadic n use the CC8 trace fold to conclude

    ||W^(1/(2n)) A||_(2n) ≤ C_n h/d.                            (7)

Here one must justify the fold without a sharp intermediate
spin projection. For fixed lattice take the finite span of all
raw spin sectors up to cutoff R and compress A there. CC8 applies.
As R tends to infinity its nth compressed power applied to Ψ
converges in Hilbert–Schmidt norm to A^n Ψ by the **rough**
PI3 polynomial domination of the finitely many shift strings,
at fixed mesh. Thus the right side of CC8 converges before (5)
is used. The left side passes by weak lower semicontinuity as in
CC9, or by Hilbert–Schmidt convergence with the fixed weight
W^(1/(2n)) (positive powers are smoothing at fixed mesh).
The adjoint gives the other order. No uniform sharp bound on
intermediate truncated words is needed.

For the complete skew of O write A_c=Σ c_p A_p. For 2≤r≤2n,
θ=(2n/r−1)/(n−1), n dyadic ≥2, SP3, (7) and CC10 yield

    ||W^(1/r) A_c||_r ≤ C_n (h/d) ||c||₂^θ ||c||₁^(1−θ).        (8)

In particular both magnetic terms of CC12 improve by a factor
β^(−1/2) at isotropy at their original pad exponents. This does
not bound the electric derivative or change the physical clock.

## SP5 · Outside levels and the signed population acceleration together

Apply [SBd1](YMClayP408SeparatedScoreBands20261216.md) at a fixed
coupling with the original spatial variation O (reverse sign for the
trace score). Put S=K^(1/2), T(t)=S exp(tO) S, L(t)=log T(t) with
the **positive log convention** L(0)=log K. The sign here differs
from MC1's negative logarithm. For v real and x=exp v put

    D_v=√x S (K+x)⁻¹,     B_v=(x−K)(x+K)⁻¹.

Differentiating the logarithm by its resolvent integral gives

    L'=∫ D_v O D_v dv,     L''=∫ D_v O B_v O D_v dv.              (9)

These are derivatives of bounded differences from L(0), even when
the logarithm itself is unbounded. Indeed the resolvent identity
for T(t)−K=S J S, J=exp(tO)−I, gives the difference integral
with middle operator J(I+S²(K+x)⁻¹ J)⁻¹. The Neumann remainder
is uniformly O(|t|³) at fixed cutoff because ||S²(K+x)⁻¹||≤1.
The identity ∫D_v² dv=I gives the same norm order after weak
integration by Cauchy. Truncated log integrals converge on the
common form domain by comparability exp(±|t| ||O||)K and operator
monotonicity (scale both to contractions first). The bounded form
difference gives the corresponding self-adjoint bounded perturbation.
Thus ||L'||≤||O|| and ||L''||≤||O||² without eigenvalue spacing.
See also [higher Fréchet resolvent calculus](https://www.sciencedirect.com/science/article/pii/S0024379522003573).

The apparent O² term cancels before estimating. Since D_v'=−B_v D_v/2
where this prime is in v, the integral with middle
{B_v,O²}/2 is zero by integration by parts. Define G̃=U* A_c U
on the PI3 domain. By CC1,

    G̃_ij=(λ_i−λ_j) O_ij / √(λ_i λ_j),
    [B_v,O]=−2 D_v G̃ D_v,
    L''=∫ (D_v² G̃ D_v O D_v − D_v O D_v G̃ D_v²) dv.           (10)

One can first read (10) in finite spectral compressions. At fixed
mesh the compressed (9) converges weakly by dominated convergence
on finite spectral inputs and its uniform norm bound. This avoids
any unbounded operator product assertion for (10).

For 0<u,w≤1/2 put r=1/(u+w) and write
P_u=||ρ^u G̃||_(1/u), B_u=||ρ^u (O−cI)||_(1/u) for any constant c.
Then

    ||ρ^u L'' ρ^w||_r ≤ (P_u B_w + B_u P_w)/6.                 (11)

Indeed (9) is unchanged at second order by shifting O by a scalar.
D_v has scalar profile f(v−log λ)=1/(2 cosh((v−log λ)/2)).
The triple kernel of each term in (10) is the integral of three
translates of f²,f,f in the indicated order. Their ordinary Fourier
transforms are nonnegative by the beta integral
∫exp(−itv) f(v)^a dv=|Γ(a/2+it)|²/Γ(a), a>0. Fourier inversion
therefore represents the kernel as a positive mixture of three
unitary imaginary powers of K interleaved with the two insertions.
The frequencies sum to zero and the total mass is
∫ f⁴ dv=1/6. Schatten Hölder on the two outside weights gives
(11) first for compressions, then by finite-dimensional testing of
the limit. P_u obeys (8), while CC8 and the plaquette moments give
B_u≤C_u ||c_faces||₁/d² with scalar shift zero. In (11) c_faces
denotes the original coefficient vector, distinct from the scalar c.
Thus the fixed-pad estimate at isotropy is O(β⁻²) times the indicated
coefficient costs. Use positive pad fractions, without shrinking
the period or commuting a spatial multiplier through K.

**Sharp thermal check.** In an eigenpair with λ_i>λ_j put z=λ_j/λ_i.
The diagonal coefficient of |O_ij|² in L''_ii equals

    a(z)=2(1−z) ∫₀^∞ t/[(1+t)³(t+z)] dt.

Subtract B_v(i) before evaluating (9). Interchanging i,j reverses
the sign by reflection of v about the two log energies' midpoint.
Since t/(1+t)≤t/(t+z)≤1, (1−z)/3≤a(z)≤1−z.
The paired coefficient in Tr ρ L'' is thus
ρ_i(1−z^N) a(z), whereas in Δ it is ρ_i(1−z)(1−z^(N−1)).
Consequently

    Δ/3 ≤ Tr ρ L'' ≤ 2 Δ.                                      (12)

This includes the eigenvector motion which separately gives
singular coth coefficients in SBd10. It proves a sharp collective
thermal curvature of order ||c_faces||₂²/β² at isotropy. It does
not give a positive quadratic form on arbitrary marked densities.

## SP6 · Apply (11) before estimating the normalized BC5 derivative

Use the actual split pair of half-period kernels. In each orientation
put I_j=T(t)^(u+j b) H(t) T(t)^(v+(2−j)b) for j=0,1,2, with the
actual split marked block H(t), its width included in the half
period and positive pads left on both sides. Here u,v are pad row
counts, unrelated to the exponents of (11). Put Z₀=(I₀−I₂)/2,
Y=I₀−2I₁+I₂. In the instantaneous transfer basis Y is
−2 tanh(b ad L(t)/2) Z₀, where ad L(X)=LX−XL. The squared norms
of Z₀ and Y divided by the common partition give M=D+E/4 and E
by the BC5 placement algebra. Use direct sums for orientations.
Adjoin just one component √ε T(t)^(N/2) to the Z₀ sum and normalize
the resulting Hilbert–Schmidt vector to a unit vector z. Define
F=4 tanh²(b ad L/2) on each physical component and identity on
the regularizer. Then R=〈z,Fz〉 is exactly (E+ε)/(M+ε).

No spectral branches are required. With real parts understood,

    R'' = 〈z,F'' z〉 + 4 Re〈z',F' z〉
          + 2〈z',(F−R)z'〉 + 2 Re〈z'',(F−R)z〉.                (13)

The log curvature is R''/R−(R'/R)². Formula (13) combines the
population terms of SBd11, including at zeros and crossings, by
differentiating the complete norm first. In particular the last term
has absolute value ≤2√(R(4−R)) ||z''_perp|| by 0≤F≤4, with
perpendicular projection off z. This alone does not pay it.

Here is an explicit use of the sharp contact estimate. Write F on the
physical sector as 4(I−∫ exp(it ad L) dν_b(t)). The even probability
ν_b has characteristic function sech²(b x/2), by the same beta
integral, and second moment b²/2. Duhamel differentiation of the
unitaries is legitimate under this integral by (9) and bounded
perturbation. Separate in F'' the part linear in L'' from the two
L' insertions. For any physical component Y₀ of z, its contribution
linear in L'' has absolute value at most

    4 ∫ |t| ∫₀¹ |〈exp(−i(1−α)t ad L)Y₀,
                   [L'', exp(iαt ad L)Y₀]〉| dα dν_b(t).        (14)

For each pair of placements in (14), move the two left pads adjacent
to L'' for the left multiplication and the two right pads for the
right multiplication. If their fractions of N are p,q, use (11)
with those fractions. All imaginary powers commute with the pads.
The remaining positive powers and the two marked blocks fill the
remaining Hölder exponents exactly as in EC3. Specifically for block
width w and B_H=||H||_(N/w)/Z^(w/N) at the base point, each
placement pairing costs at most

    B_H² (P_p B_q + B_p P_q) / [6 (M+ε)].

Here Z=Tr K^N and the two coefficients of Z₀ have absolute value 1/2.
Use the actual norm for path marks. Thus (14) costs at most 4√2 b
times the maximum displayed pairing bound for one orientation,
by both orders and E_ν |t|≤b/√2. This is an absolute estimate
on the combined virtual term with no inverse level spacing. The
regularizer has no F derivatives. The common trace part of L''
vanishes identically in (14), so inserting the positive (12) as
a lower bound would be erroneous. Independent spectator factors
also cancel in R by tensorization of the split amplitudes.

For comparison the remaining two-L' part has operator norm at most
8 b² ||O||² by the ordered Duhamel simplex and (9). It still needs
the signed cancellation against the last three terms of (13).
The bound on (14) grows with b and the full spatial inventory and
does not justify a continuum passage for these terms separately.
The next calculation is the commutator of L' with the **normalized
marked amplitude** in the two ordered simplex terms, keeping its
pairing with z' on the same modular orbit. A uniform positive
BC5 margin on late witnesses, or another B2/L5 producer, is open.

[Local controls](../../scripts/check_ym_sharp_polar_increment.py)
test the algebra and scaling. They do not simulate the full
four-dimensional Wilson equilibrium or supply kernel verification.

## SP7 · Perform the ordered commutator calculation

Use the physical part of z in formulas involving commutators and
write U_t X=exp(itL) X exp(−itL). Set B=L' and
B_x=exp(−ixL) B exp(ixL), J_t=∫₀ᵗ B_x dx. Then the contribution
of the two ordered B insertions and the z' cross term in (13) is

    8 Re ∫ dν_b(t) {
      ∫₀ᵗ dx ∫₀ˣ dy 〈[B_x,U_−t z],[B_y,z]〉
        −2i 〈U_−t z',[J_t,z]〉 }.                              (15)

This follows from U_t'=i U_t ad J_t, the two Duhamel orders and
self-adjointness of ad B_x. Negative t uses oriented integrals
twice. Keep all summands coherent, including the opposite sign
between the left and right score multiplications. This computation
does not differentiate a signed amplitude through a log at a zero.

There is a one-power improvement for the part with at least one
off-resonant factor. For a fixed dimensionless ν>0 put
χ(ω)=exp(−ω²/ν²) and split B into B₀=χ(ad L)B and B₁=B−B₀.
Equation (9) gives B=g(ad L)O with g(ω)=(ω/2)/sinh(ω/2).
By [CC2](YMClayP408CollectiveContact20261214.md) g is a positive
Fourier average of mass one and G̃ has multiplier 2 sinh(ω/2)
relative to O. The primitive of the second component on **any**
interval is

    ∫_r^t (B₁)_x dx =
      [(exp(−ir ad L)−exp(−it ad L))/i]
         (g² d_ν)(ad L) G̃,
    d_ν(ω)=(1−χ(ω))/ω²=∫₀^(1/ν²) exp(−vω²) dv.

This is regular at ω=0. Its left and right weighted Schatten costs
at fraction p are at most 2P_p/ν² independently of the duration,
by positive Fourier averaging. Compress first as in (11).
For a single normalized marked orientation let

    a₀=2 B_H max_p B_p / √(M+ε),
    a₁=4 B_H max_p P_p / (ν² √(M+ε)),

with maxima over its two placements' positive left and right pad
fractions. For several orientations take the square root of the
sum of squared costs. As in (14) each commutator with U_s z costs
at most a₀ for B_x or (B₀)_x and at most a₁ for any integrated
(B₁)_x. A scalar shift in O cancels. These are bounds on norms
of whole marked vectors in the common HS space.

Subtract from (15) the same expression with both B's and J_t
replaced by their low parts, keeping the actual z and z'. In
the triangle use B₁ on the left with full B on the right, plus
B₀ on the left with B₁ on the right. For the first integrate x
from y to t before taking norms, and for the second integrate y
from 0 to x. Thus the absolute difference is bounded by

    16 a₁ (b a₀/√2 + ||z'_physical||).                          (16)

The triangle contribution grows at most linearly in b at fixed
ν and fixed displayed costs. The cross contribution has no explicit
b. This includes the full high-high return. Estimating the two
orders separately before time integration would instead charge b²
and b. The 1/ν² factor is real, so this saving does not extend to
a cutoff ν of order 1/b by the same argument. A commuting score
has zero high part, but [B₀,z] can remain nonzero even then.

The next calculation is the **low** triangle in (15) together with
the term involving z' and the two population terms in (13), using
the actual differentiated normalized bridge. Its resonant diagonal
part is tested by replacing B₀ with its energy-block diagonal B_d.
Then the inner expression in (15) becomes exactly

    (t²/2) 〈[B_d,U_−t z],[B_d,z]〉
       −2it 〈U_−t z',[B_d,z]〉.

This already carries the signed gap-velocity and amplitude-velocity
interaction. No uniform control of the full window about that
diagonal has been assumed. The sharp row estimate (1) pays a
microscopic cost and leaves the common physical theorem open.

## SP8 · Sum signed increments on the complete physical period

There is a further consequence for actual time-dependent probes.
Let X_t denote the vector of spatial deficits on row t and
Y_t=X_(t+1)−X_t, with all indices cyclic. For any deterministic
real face weights w_t, set S_w=Σ_t w_t·Y_t. Then

    Var S_w ≤ 4 Σ_t Δ(w_t) ≤ C Σ_t ||w_t||²/[β(1+s)].          (17)

Indeed the matrix covariance C_j of X_0,X_j is symmetric by
reflection and translation. For 1≤j≤N−1,

    L_j=C_(j−1)+C_(j+1)−2 C_j ≥ 0

as a quadratic form by the positive transfer. For any scalar
combination, each spectral summand of the uncentered second
difference is a nonnegative squared matrix entry times
λ_i^(N−j−1) λ_k^(j−1) (λ_i−λ_k)²/Z. The constant mean cancels.
The increment covariance is −L_j off the origin and 2Δ at
the origin. Since Σ Y_t=0, Σ_{j=1}^{N−1} L_j=2Δ. Thus the exact
variance is

    (1/2) Σ_t Σ_{j=1}^{N−1} (w_t−w_(t+j))ᵀ L_j (w_t−w_(t+j)).

Apply the squared triangle inequality in each positive form.
One cannot replace the off-origin matrices by entrywise signs.
At isotropy the P.205 lower estimate simultaneously gives
Var S_w≥c β⁻² Σ_t ||w_t−w_(t−1)||².

In particular on every nonzero temporal Fourier mode θ=2πk/N the
covariance eigenblock of X lies between c β⁻² I and
C β⁻² I/[4 sin²(θ/2)] at isotropy. This statement concerns
the original interacting law with no cut on absolute energies.
For any bounded fixed marked product W the normalized mixed
second derivative under the two tilts S_w,S_v is exactly
E[(W−E W) S_w S_v], bounded by
8 ||W||∞ (Σ Δ(w_t) Σ Δ(v_t))^(1/2). If W moves, retain its
product-rule terms as in RMS11. A consecutive b-row telescoping
difference costs at most 4b Δ(c) in variance even with the closing
return. Uniform temporal coefficients on the **increments** give
zero. Uniform restoration of the deficits themselves is the missing
zero frequency and cannot be estimated by dividing (17) by a
vanishing multiplier. The actual homogeneous low response in
SP7 therefore remains the next calculation.

## SP9 · Retain the complete signed low-frequency population jet

This fills the commuting energy-block endpoint of the SP7 calculation,
not its full near window. Use SP6's literal placements, including the
moving split path mark and the regularizer. At a finite spectral
compression in a twice differentiable instantaneous eigenframe (or on
a genuinely commuting smooth path), put

    d_ik = b(log λ_i − log λ_k),
    a_ik = λ_i^(u+b) H_ik λ_k^(v+b),  w_ik=|a_ik|²,
    g(d)=sinh² d,  h(d)=4(cosh d−1)².

The two endpoint contrasts in that frame are Z₀,ik=−a_ik sinh d
and Y_ik=2 a_ik(cosh d−1). No division by a mark or an energy gap
occurs. With sums over both orientations and all pairs, put

    B=Σ w g + ε Z,  A=Σ w h + ε Z,  R=A/B,  Z=Tr T^N.

Freeze R only in the following signed second-jet calculation and
write f=h−R g. Then direct differentiation of A=R B gives

    B R'' + 2 B' R'
      = Σ [w'' f + (2 w' d' + w d'') f_d + w(d')² f_dd]
        + ε(1−R) Z''.                                          (18)

Here w'=2 Re(conj(a)a'), w''=2|a'|²+2 Re(conj(a)a'').
Thus all pad, moving-mark and population derivatives remain,
including at a zero entry; the regularizer is not a fixed
unnormalized constant. For the logarithmic curvature subtract
(R'/R)² after dividing R'' by R. Equation (18) is the scalar
expansion of (13), not another receiver.

Writing x=cosh d−1≥0, the signed functions are

    f=x[(4−R)x−2R],
    f_d=[2(4−R)x−2R] sinh d,
    f_dd=8(3x+2x²)−2R(1+4x+2x²).

Since 0≤R≤4, if 32x≤R then x≤1/8, 2x²≤x/4,
and f_dd≤26x−2R≤−R. This is a uniform signed upper bound
on the squared gap-velocity term in the stated dimensionless
window. It is not a bound on the other terms of (18). At
exact coincidence f=f_d=0 and f_dd=−2R, so the entire pair
contribution to (18) is −2R w(d')², independent of w', w''
and d''. Opening a zero contrast populates the denominator
at order two and the numerator only at order four.
A positive thermal curvature or increasing individual pair
attenuation therefore does not imply increasing normalized
physical attenuation.

[Visual explanation](../diagrams/YMResonantPopulation20261216.svg):
the blue population appears before the orange loss, and their
signed difference has negative curvature at coincidence.
The figure uses exact pair functions, not sampled Wilson fields.

## SP10 · Coincident Wilson block: the moving marked kernel cancels

The preceding crossing term holds on the original finite-lattice
operator, not merely on an assumed differentiable eigenbranch.
Let P be the isolated eigenspace of K at a positive eigenvalue λ.
For compact K it has finite rank. The norm-smooth split transfer
T(t)=K^(1/2) exp(t O) K^(1/2) admits a smooth spectral projection
onto the cluster for small t, by the resolvent contour formula.
Choose a smooth common unitary identification of that cluster
with P (the derivative of the projection can be transported by
the skew commutator of projection and its derivative).
Compress the moving mark in the same frame. In this block
T_P(0)=λ I and T'_P(0)=λ O_P: the frame derivative commutator
has zero P-to-P compression. For nonnegative integer k,
(T_P^k)'=k λ^k O_P at zero.

With p=u+v+2b the three compressed placement derivatives are

    I'_j,P = λ^p [(u+jb) O_P H_P + H'_P
                            +(v+(2−j)b) H_P O_P].

This is exact for arbitrary H'_P, including motion of the projection,
and does not require commuting O_P and H_P. At the base point
both contrasts vanish on the block, and

    Z'₀,P = b λ^p [H_P,O_P],        Y'_P=0.

Consequently that whole moving diagonal block contributes

    (E_un − R M_un)''_P = −2 R b² λ^(2p) ||[H_P,O_P]||_HS².     (19)

Here E_un and M_un are the unnormalized squared contrast sums;
divide by B in (18) to obtain its contribution to R''. There
are no first-derivative or regularizer terms attached to this
block. The trace regularizer is retained once globally.

There is a genuine Wilson selection rule for (19). The homogeneous
spatial score O and K commute with any common exact slice symmetry
of the original lattice and boundary (in particular translations
on a periodic spatial lattice). On an eigenspace carrying a single
complex irreducible representation of a common symmetry group,
O_P is scalar by Schur's lemma; (19) vanishes even for a moving
nonsymmetric mark. More generally, on an isotypic component
O_P acts on its multiplicity space; repeated copies and accidental
cross-representation coincidences cannot be discarded. Translation
invariance alone gives no bound on those multiplicities. This
isolates which coincident transfers can contribute; it does not
exclude near-diagonal mass of the original X.

The full original multiplication score is not an exactly commuting
nonconstant operator: the positive Wilson kernel on the invariant
slice has strictly positive integral kernel (including the gauge
average). If a bounded invariant multiplication O commutes with K,
the kernel (O(x)−O(y))K(x,y) vanishes a.e., hence O is constant a.e.
The diagonal compression in SP7 is instead a spectral projection
of a generally nonlocal operator. It cannot be replaced by the
original local multiplication for the purpose of estimating its
physical cost. Neither the exact selection rule nor strict kernel
positivity provides the needed quantitative near-window bound.

**Finite positive-transfer control.** On four physical points take
the real orthonormal Hadamard frame Q and eigenvalues
(1,r,r exp(t),r exp(−t)), r=1/4. The kernel at zero has positive
entries (r I+(1−r) J/4) and stays strictly positive near zero.
The fixed multiplication mark diag(1,−1,1,−1) swaps the first
two and the last two eigenvectors in that frame. The far swapped
pair stays fixed; the coincident pair opens. The regularizer
ε=10⁻⁸ and the literal positive-pad calendars in the checker give
R(0)>1 and R'(0)=0. Since M_un''>0, E_un''=0 and Z''>0, (18)
implies R''(0)<0. The control preserves a positive symmetric
transfer, fixed slice multiplication and the common period;
it is not a Wilson equilibrium and its score is nonlocal.

**BIDI weld.** Reuse GB2's two actual visibility channels and
GB3's relative C, including its zero convention and the sharper
Jensen bound E/D≥4Q_phys/(1−Q_phys). No new receiver is needed.
Forward: (18)–(19) identify the signed low contribution of
the literal BC5 bridge. Backward: a soft admitted witness can
concentrate near coincidence; (19) cannot give it a positive
lower acceleration. The remaining estimate must retain the
actual near-block score, mark acceleration, and common
normalizer jointly, with a common physical-scale bound sufficient
for GB3 or the existing B2/L5 alternatives. An estimate for
the exact coincident symmetry blocks alone does not supply
that bound. No new independent angular or inverse programme.

[Local exact checker](../../scripts/check_ym_resonant_population.py)
and [Lean scalar bodies](../../Artifacts/ym-terminal-frontier/PhysicalMarkedScore.lean)
cover the pair algebra, low-window inequality, arbitrary
noncommuting block jets and positive-transfer sign control.
1132 exact assertions passed locally (checker blob
4cfd1d0503bed7b133d592ccc97c8440d51b4ffa). Lean source written,
not kernel replayed. No CI, full Wilson equilibrium, all-group
extension, continuum limit or physical gap claimed. Both
Clay completion flags remain false.
