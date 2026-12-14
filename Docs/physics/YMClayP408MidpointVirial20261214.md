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
