# TG152 — Midpoint virial identity on the original two padded arcs

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry 4b0faa72b.
Use [TG145 LA1](YMClayP408LocalAcceleration20261214.md),
[TG151 IC1–5](YMClayP408HyperfabricIncidentCurrent20261214.md),
[original Haar Ward calculation](YMClayTerminalCenteredStapleWard20261207.md),
[UV moment scope](YMClayTerminalAllGroupUniformMarkedUV20261204.md)
and [TG51–54 and BC5](YMClayP408RetainedBridgeAmplification20261210.md).
Wilson [action](https://doi.org/10.1103/PhysRevD.10.2445), Lüscher
[transfer](https://doi.org/10.1007/BF01614090), standard virial background
[Luca Fanelli §2](https://doi.org/10.5802/jedp.64), Bessel recurrences
[DLMF 10.29](https://dlmf.nist.gov/10.29). The finite-spacing identity,
error accounting and implementation below are DASHI deductions. Retain
existing JMD, donor and reviewer credits.

## MV1. Two moving exteriors and no same-side kinetic variance

Keep TG145's l,r, L=l+r+2, Z and physical endpoint law K^L(P,Q)²/Z.
At the middle slice z write B=K^(l+1)(P,z), C=K^(r+1)(z,Q). Use E₀
for expectation at fixed pins, including z with density BC/K^L(P,Q).
Use the raw product Haar lift with both adjoining temporal gauge frames.
Transport neighbouring slices x,y into the z frame as in TG150. Derivatives
are in z only, holding those frames fixed. Put

    u=∇Σ_e ⟨z_e,x_e⟩,  v=∇Σ_e ⟨z_e,y_e⟩,  w=u+v,
    s=∇S,    S=sum of spatial normalized real plaquette traces at z,
    a=∇log B/β,    c=∇log C/β.

The representation inner product is normalized real trace and the metric
is induced by the faithful unitary representation. The spatial log weight is
βS at isotropy. Given z and pins, the two sides are independent by the
original bridge disintegration. Differentiating their integrals gives
E[u|z,P,Q]=a−s/2 and E[v|z,P,Q]=c−s/2, including the magnetic halves.
No statement of independence after z is integrated.

For a smooth real invariant h let g=∇h, H=Hess h, and define exactly

    r_x=h(x)−h(z)−g·u−H[u,u]/2,    r_y analogously.
    J=∇w+2I,    T=(div H·w+H:J)/(2β).

Colon is metric contraction, div H contracts the first covariant derivative
index with the first tensor index. Then the original LA1 acceleration is

    A(P,Q)=E₀[−g·s+H[s,s]/4−H[a,c]+r_x+r_y−T].           (MV1)

Indeed the central density at fixed neighbours has log gradient β(w+s).
Integrate the divergences of g and H w against this density. Compactness
gives zero for each full weighted divergence. Thus in conditional mean

    g·w = −g·s−tr H/β,
    H[w,w] = −H[w,s]−(div H·w+H:∇w)/β.

Substitute H[u,u]+H[v,v]=H[w,w]−2H[u,v]. The two trace terms cancel.
The remaining kinetic part is −H[u+s/2,v+s/2]+H[s,s]/4. Now condition
on z and both pins. Only the mixed product factors. In particular replacing
H[u,u] by H[a−s/2,a−s/2] before the Ward step loses a conditional variance.
The same physical conditional velocity is

    V(P,Q)=E₀[g·(a−c)/2+(H[u,u]−H[v,v])/4+(r_x−r_y)/2].

These are pin functions. The HS representation multiplies each by
K^L(P,Q)/√Z. All terms for signed sums of marks combine linearly before
the two reflected copies are paired. The scalar gradients of B,C annihilate
gauge directions by invariance. No gauge fixing or separate thermal trace.

## MV2. Size and limitations of the corrections

On the inherited all-set UV admission, for a fixed bounded filling and
h=β times a fixed smooth Wilson loop deficit, every finite p≥1 gives

    ‖r_x‖_p+‖r_y‖_p ≤ C_p β^(−1/2),    ‖T‖_p ≤ C_p/β.

Here norms include the actual periodic history, β≥1. For a temporal chord
with Lie logarithm ξ in a fixed small chart, the tangent projection u equals
ξ+O(|ξ|³) in left coordinates, since the quadratic matrix term is Hermitian.
The Hessian of the electric trace differs from −I by O(|ξ|²): differentiate
along a geodesic, whose second matrix derivative uses a Hermitian square.
Outside the chart compactness and faithfulness bound these errors by fixed
powers of the chord. Taylor along the product geodesic therefore costs at
most Cβ times the cube of the local chord norm, using the bounded derivative
inventory and the direct bounded estimate off chart. This proves the first
bound. Also J is block diagonal of local quadratic size. For a simple loop
the contracted third derivative div H=∇Δh+Ric(g) is O(β times filling chord
norm): Δ inserts the fixed Casimir at each occurrence, and at identity the
real trace of a Hermitian Casimir times a skew generator vanishes. The
Casimir commutes with every holonomy, so the same estimate follows by
telescoping the filling even for a reducible representation. Thus Hölder
and the original chord moments give the second bound for these simple
loops. For a generic smooth mark with only O(β) third derivatives use
O(β^(−1/2)) instead. For SU(2) fundamentals div H=(2−3n)g on a simple
n-link loop in the unit quaternion metric.

The three principal terms are O_p(1) in this same fixed-loop scope:
g=O_p(√β), s,u,v=O_p(β^(−1/2)) from incident deficits, and conditional
Jensen gives the same scale for a,c. These estimates pass through pin
prediction by contraction. **They do not permit dropping the corrections**
against √D/b². They give no uniform bound for a growing smear inventory.
The virial step exactly eliminates the principal same-side second moments
in A, including the invariant part of IC1. It does not eliminate the
mixed exterior response.

## MV3. Exact residual evaluation for simple SU(2) loops

There is a finite list of operations on B,C which retains even the
corrections without a small-error substitution. Strip the middle magnetic
half M=exp(βS/2), ignoring common constants. Then B/M is the product
electric convolution of a positive incoming measure with the temporal
frame integral absorbed by aligning x. Likewise for C/M. On link e write
R_e for the central multiplier on SU(2) representation index j≥0

    R_j=j/β+I_(j+2)(β)/I_(j+1)(β).

The unnormalized electric coefficient is 2 I_(j+1)(β)/β. Differentiating
that coefficient only gives R_j times the coefficient, precisely insertion
of z_e·x_e in the convolution. The other links and incoming law stay fixed.
For quaternion coordinate i the operation

    T_ei f = z_ei R_e f + (∇_e f)_i/β

therefore inserts x_ei: the gradient supplies the tangent projection and
the multiplier supplies the normal projection. For distinct links compose
the operations, contracting indices in the original loop order and applying
quaternion conjugation on reverse traversals. Denote this multilinear
substitution by h(T), extending constants by the identity. Then

    E[h(x)|z,P,Q] = h(T)(B/M)/(B/M)

and analogously for y. This also evaluates the exact velocity without a
second-moment closure. In MV1 one may evaluate r_x by subtracting its
displayed lower terms, with conditional H[u,u] obtained from the ordinary
second derivative of B/M divided by β²(B/M) minus the mean electric Hessian
divided by β. The latter has link blocks −E[z_e·x_e] I, given by R_e.
For T use the same blocks and first derivatives. This requires no estimate
on independent pin draws. Do not iterate T on the same link as though
its z-dependent coefficients were constant. No Hilbert-space contraction
of R is available: R_j≥j/β. For the actual convolutions each insertion is
just integration against a smooth kernel times a bounded coordinate.
Equivalently the Bessel coefficients decay factorially at fixed β, justifying
the finite differentiations. No cutoff-uniform inverse estimate is used.

## MV4. Reverse test and next calculation

In the real Gaussian mode with transfer proportional to
exp(−(x−z)²/2−k(x²+z²)/4), k>0, MV1 is exact for quadratic marks with
J=0, div H=0 and r=0. The conditional mean and variance of z given x,y
are (x+y)/(2+k) and 1/(2+k). The Mehler ratio q satisfies q+1/q=2+k.
The centered square couples only levels separated by two or zero.
The diagonal drops from both contrasts. Hence exactly at arbitrary pads

    ‖A‖²/‖V‖²=4(1−q²)²/(1+q²)²=4k(k+4)/(k+2)².

The three-colour radial sum obeys the same relation. Even zero remainder
and positive stiffness allow collapse when b²k→0. This checks the quadratic
transverse model only. The next Wilson calculation is the signed reflected
Gram of −H[a,c] against −g·s+H[s,s]/4 and the exact MV3 correction, on
the shared four/six-loop inventory. Bound the combined response relative
to the same V, preserving both pins; do not assume a sign of that cross
term or infer an interacting mass from the Gaussian calculation.

[Checker](../../scripts/check_ym_midpoint_virial.py) passed exact SymPy
cancellation and Gaussian checks. Eight continuous S³ one-link conditional
fixtures with two different temporal mixtures, four spatial staples and
linear or quadratic marks gave maximum acceleration discrepancy 1.07e−14,
nested quadrature change 1.51e−11. Omitting any of the three tested terms
produced a discrepancy above 0.001 in some fixture. 32 zonal tests gave
maximum residual below 8e−13. Floating diagnostics only, no rigorous
quadrature enclosure or full lattice integration. TG145, TG148 and
TG150–151 replayed. No kernel verification or independent acceptance.

A first reflected cross test uses five fixed unit quaternion pins x,y
(all 25 ordered pairs), density proportional to exp(2 z·(x+y+B)) with B
the first coordinate vector, and pin weights proportional to squared
normalizers. For the four coordinate marks form matrices K,F of the
conditional kinetic and potential terms multiplied by each normalizer.
The spectrum of (KᵀF+FᵀK)/tr(AᵀA), with A weighted identically, is about
(−0.46491,0.00185,0.01272,0.03728) at both quadrature orders 12 and 20.
Thus there is numerical evidence against termwise sign even in this small
continuous model. This star has neither the lattice gauge projection nor
stationary temporal translation. No inference of a Wilson counterexample.

## TG172 — retained signed response on a whole physical cell

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry a1be2302.
Continue MV1, [RO1](YMClayP408PerronRowOccupation20261214.md),
[CS1](YMClayP408ContrastSlot20261214.md),
[TG143](YMClayP408TerminalBandCut20261214.md) and
[W3–8](YMClayTerminalPeriodicThermalMarkWeld20261207.md).
Wilson and Lüscher as above. The deductions below use finite differences,
Haar integration by parts and orthogonal projection. Preserve the donor
and reviewer credits. [Component diagram](diagrams/YMRetainedSignedGram.puml).

**Finding.** The signed response can be assembled at the exact clock.
There is also an exact constraint relating it to the thermal response
when both use the very same transfer. The constraint still permits a
slow mode. The counterexample below isolates why.

![Three overlapping measurements, signed cancellation and the endpoint audit](../../Artifacts/ym-terminal-frontier/TG172SignedResponse.svg)

### MV5. Reassemble the two arcs before taking any norm

Fix the finite physical transfer K at one cutoff, the same bounded smooth
invariant real slice mark h with multiplication H, even b ≥ 2, positive
pads u,v, L=u+v+2b, Z=Tr K^(2L). Write

    I_t = K^t H K^(L−t)/√Z
    2V_t = I_t − I_(t+2),    A_t = I_t − 2 I_(t+1) + I_(t+2)
    X = Σ_{k=0}^{b/2−1} 2 V_(u+b/2+2k)
    Y = Σ_{k=0}^{2b−2} min(k+1,2b−1−k) A_(u+k).

The first sum telescopes to I_(u+b/2)−I_(u+3b/2).
The second is I_u−2I_(u+b)+I_(u+2b) since the polynomial
(1−z)²(1+…+z^(b−1))² equals (1−z^b)². Thus these are exactly CS1,
D=‖X‖² and E=‖Y‖². MV1 at t uses pads t,L−t−2. Its M+C+R is
A_t after multiplying by K^L(P,Q)/√Z. A single such norm at the centre
is generally **not** E. Both shifts and all marks must be added first.
For a signed mark inventory the Gram is the sum of all nine ordered
component products at every pair of shifts, with both triangular weights.

For each placement, integrating div(Hess h ∇(BC)) in z gives zero on the
compact group. With F=Hess h, the cross term of this divergence is
2F[∇B,∇C]. Expand the other terms and use E[w|z,pins]=a+c−s. Under
the MV1 conditional mean the entire contribution −F[a,c]−T becomes

    F:(Hess B/B + Hess C/C)/(2β²) + (div F·s − F:E[J|z,pins])/(2β).

Here J is the MV1 electric Jacobian only in this formula. This uses both
orientations of RO1, cancelling the first derivatives against T. It
leaves the two actual second derivatives, including conditional variance.
Keep −g·s, F[s,s]/4 and the two exact remainders. Pin-only tests commute
with the integration. A test varying with z adds the derivative of the
test. A quadrature that misses a divergence must carry that signed defect
through both copies. The [Lean](../../Artifacts/ym-terminal-frontier/P408CrossTransport.lean)
and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) extensions
record finite algebra, including the projection below. No kernel replay.

### MV6. A signed matrix lower bound with a recoverable correction

Let U and A have the central V_(u+b−1) and A_(u+b−1) as columns over
marks, flattened in the transfer eigenbasis. Write G_V=U*U, G_A=A*A
and similarly G_X,G_Y. For an ordered positive eigenpair put
t=|log(λ_i/λ_j)| and define

    r=4b² tanh²(t/2),       F(r)=4 sinh²(b atanh(√r/(2b))),
    g(r)=[2 sinh(bt/2)/sinh t]²,   g(0)=b²,   κ=(1+2/b²)/12.

Each velocity row contributes its outer product times r, g, gF to
b²G_A, G_X, G_Y respectively. This follows by cancelling the common
middle power. Equal energies contribute zero. For any 0≤d<4b², set
Q=b²G_A−dG_V. In positive semidefinite order,

    G_Y − F(d)G_X ≥ g(d) [ F′(d)Q + κ Q G_V† Q ].

Indeed g increases by pairing opposite exponents in the geometric sum
for sinh(bt/2)/sinh t. F has nonnegative power coefficients starting
r+κr² by the series of atanh and cosh. Hence the row surplus above the
tangent is at least g(d)κ(r−d)², since (g−g(d))(F−F(d))≥0.
Project the rows of W=diag(r−d)U onto the column space of U.
Then U*W=Q and W*W≥Q G_V† Q, including singular inventories. All
inequalities sum on the positive spectral support by the finite padded
norms and bounded r. No commutation of the mark Grams is used.

At d=0 this recovers a nonnegative contribution from other marks on
the same velocity inventory. For a single signed combination convexity
also gives E/D≥F(b²‖Ac‖²/‖Uc‖²) when D>0 by choosing its own d.
This does not give a positive lower bound on that argument. A single
pair can attain equality. [Exact checks](../../scripts/check_ym_tg172_spectral.py).

### MV7. What the same thermal source can and cannot see

Only match periods when T=2L on the identical spatial box, transfer,
couplings and representation. For W6 take h to be the spatial average
of the plaquette traces, centred under P=K^T/Z. Use symmetry before
conditioning. For another mark the covariance below concerns that mark
and need not be the W6 derivative. Set

    J=I_(u+b),    p=Tr P²,    Z₀=√P (p I−P),    v₀=Tr P³−p².
    C=Cov(W,h)=Tr[P(p I−P)H].

The last equality follows by integrating the second boundary in W3, so
its weighted marginal is the diagonal of P−P². On each ordered pair
Y_ij=4 sinh²(bt/2) J_ij and |X_ij|²=conj(J_ij)Y_ij.
Consequently J*Y=X*X as column Grams, also across marks. Z₀ is diagonal,
‖Z₀‖²=v₀, ⟨J,Z₀⟩=C and ⟨Y,Z₀⟩=0. Thus the actual swap score alone
has zero pairing with acceleration. Projecting J away from the whole
equal-energy subspace gives the stronger joint bound

    C² ≤ v₀ Q₀,     D² ≤ E (‖J‖²−Q₀),
    Q₀=Σ_{λ_i=λ_j} √(P_i P_j) |H_ij|².

No division is needed in the zero cases. In particular the norm squared
of Ev₀J−Dv₀Y−CEZ₀ equals Ev₀(Ev₀‖J‖²−v₀D²−EC²).
A lower bound for Q₀ helps the direct route. An upper bound helps W6.
The two directions cannot be interchanged.

To bound Q₀ from above without resolving eigenvectors, measure the
connected short-torus correlations c_j at separation T/2−j. Pairing
orientations gives weights √(P_i P_k)|H_ik|² times cosh(j log(λ_i/λ_k)).
For 4m<T form B_ij=(c_(i+j)+c_|i−j|)/2, 0≤i,j≤m. By the cosh
product rule, Q₀ ≤ min_{Σz_i=1} zᵀBz. Each equal-energy term survives
with multiplier one and every other multiplier is a square. For m=1
the bound is c₀−2(c₁−c₀)²/(c₂−4c₁+3c₀), retaining c₀ if the
denominator vanishes. This filters separated data with no inverse K.
The original derivative is 2T N_sp C with N_sp=3(2T)³. The filter
does not remove this factor. Apply W6–7's rare-event error afterwards.
There is no transfer diagonalization of the conditioned law here.
[Exact checks](../../scripts/check_ym_tg172_thermal.py).

### MV8. A joint negative control

For ε>0 small take K with diagonal (1,q,q), q=16/25, off-diagonal
entries K₁₂=K₁₃=ε³, K₂₃=ε and their transposes. This is strictly
entrywise positive and positive definite by diagonal dominance.
Use H=diag(0,1,0), K_s=exp(sH/2) K exp(sH/2), T=16, u=1,v=3,b=2.
At ε=0 put r=exp(s/2). The thermal probabilities are proportional to
(1,(qr²)^16,q^16). At r=0.97,1,1.05 their defects lie respectively
below, inside and above [1/414,1/207], strictly. By continuity the
same holds for small positive ε. A crossing therefore occurs and the
integral of the derivative over a complete strip traversal is 1/414.

Yet at r=1 the 2,3 block has eigenvalues q±ε to leading order.
With the first state disconnected H couples just that pair off the
diagonal with magnitude 1/2. Thus X has order ε and Y order ε².
Restoring the first state's links changes each fixed matrix polynomial
by O(ε³) and the common normalization is regular. Hence
E/D ~ 16 ε²/q² while C stays positive. The physical source and the
marked observable here even use the same H. [Rational checks](../../scripts/check_ym_tg172_joint.py).
This refutes a shortcut based solely on the sandwich, positivity and
matched Gram. It is a finite transfer example, with no Wilson realization
or claim about late continuum mass.

### MV9. Two shared SU(2) plaquettes and the failed pin restriction

[Wilson calculation](../../scripts/check_ym_tg172_wilson.py) and
[figure generator](../../scripts/check_ym_tg172_visual.py). With unit
quaternions U,V and d=(1,2,−1,3)/√15 the marks are U·d and U·V.
They are half real traces of U d* and U V*. Both move through seven steps
with electric weight exp(U·U′+V·V′) and half of each spatial action
at each end. Exterior links and temporal frames are fixed. β=1, b=2,
u=1,v=2. The dual span consists of the constant and both marks at either
pin, multiplied by the common path kernel divided by √Z. No acceleration
is used to choose this span.

| Nodes per link | Endpoint states | min E/D | min projected E/D | ‖J*Y−X*X‖ Frobenius |
|---|---:|---:|---:|---:|
| 120 rotated | 4 | 7.42481 | 7.16372 | 0.00898 |
| 24 | 576 | 14.21130 | 10.32981 | <5e−18 |
| 48 | 2,304 | 14.26157 | 10.33008 | <5e−18 |

The first row independently evaluates the remainders. It reproduces
the direct acceleration within 6e−9 but **fails** the stationary test.
The other rows use the whole product grid throughout. For left minus
right on the 24-node grid the signed Gram in magnetic, mixed, residual
order is approximately

    [ 10.487848  −0.386846  −10.100841 ]
    [ −0.386846   0.018722    0.370339 ]
    [−10.100841   0.370339    9.734514 ].

The trace 20.241085 falls to 0.00638740 after cross terms. The mixed
term differentiates the two arc kernels separately, including magnetic
halves. Here the residual is obtained by subtraction and includes
quadrature error. Neither grid encloses the continuous integral. No
gauge projection, four-dimensional field sampling or uniform estimate
is inferred. The check of the stationary identity detects a wrong
measure even when the local virial reconstruction is accurate.

### MV10. Scope of the remaining proof

For fixed smooth slice marks, MV5 retains all shells and nonlinear
returns without charging their unsigned sizes. Conditioning private
columns as in [TG160](YMClayP408CollectiveColumnWeld20261214.md)
still leaves their interacting exterior. The missing estimate is a
common positive lower bound on the full signed response relative to X
for the original Wilson family, including growing smear inventories
and any temporal widths outside the slice argument. For instance the
projection of J off the equal energies pairs with Y to D, but its
squared norm divided by D can diverge on MV8. There is no proof here
that it stays bounded on Wilson slow witnesses. Nor is there an upper
bound below 1/414 for the integrated W6 covariance with fixed reserve.
Retain the TG143 mesh-first then late-period order with ab tending to
the fixed duration, the original group and source, and all OG5 rows.
