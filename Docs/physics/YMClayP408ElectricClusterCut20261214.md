# TG173 — Connected electric representation cuts on the interacting transfer

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry 7f712ea11.
Reuse [BC5](YMClayP408RetainedBridgeAmplification20261210.md),
[TG167 PI1–3](YMClayP408PolarIncrement20261214.md),
[wall continuation §7](YMClayP408WallFrequency20261214.md),
[full positive polynomial transfer](YMClayTerminalFixedSmearUrsellCylinder20261208.md),
[E3](YMClayTerminalPeriodicThermalMarkWeld20261207.md) and
[MV5–10](YMClayP408MidpointVirial20261214.md).
[Wilson](https://doi.org/10.1103/PhysRevD.10.2445),
[Lüscher](https://doi.org/10.1007/BF01614090),
[Peter–Weyl](https://doi.org/10.1007/BF01475409),
[compact Lie group spectral background](https://arxiv.org/abs/2302.04139),
standard Casimir calculus and Schatten Hölder (Simon, Trace Ideals and
Their Applications, Ch. 2). EC1–4 are DASHI deductions. Retain donor,
JMD and reviewer credits under the [policy](../SourceAttributionPolicy.md).

## EC1. Central imaginary displacement pays for a whole set of links

Fix the original finite periodic transfer K=M C M on spatial gauge
invariants. M is the unchanged Wilson magnetic half, C the product
electric convolution at β≥1, with normalized real trace x of the
actual finite dimensional faithful unitary representation ρ, kernel
exp(β x) up to an unchanged positive scalar. Keep the site projector
on the raw lift. Let N be the original even period and Z=Tr K^N.
For a set of representation labels A let K[A]=M C P_A M where P_A
selects that joint Peter–Weyl label event inside C. It commutes with
the site projector. In particular 0≤K[A]≤K in form order even though
its pointwise kernel can change sign.

Use any invariant metric, orthonormal Lie basis X_i, i=1,…,m, and
B=max_i ‖dρ(X_i)‖op>0. For an irrep π put
r_π=√(Cas_π/m)/B, with Cas the positive sum of negative generator
squares. In each chosen link replace the kernel by the average of its
left translates by exp(±it X_i/B), over signs, basis and conjugation
by Haar. Continue x using the half sum of ρ and its dual characters,
each divided by dim ρ. This means analytic continuation of matrix
elements, with no contour change of the Wilson integral.

For either representation, averaging is unnecessary for the modulus
estimate on the exponential: the real part of the continued x is
the normalized real trace of cosh(it dρ(X_i)/B) ρ(g). Indeed the dual
trace contributes the complex conjugate with opposite displacement.
The excess over x(g) is at most cosh(t)−1 by the trace norm. Hence
the new kernel is dominated in modulus by exp[β(cosh t−1)] times
the old one. Meanwhile conjugation and the sign average multiply each
original electric eigenvalue by

    m_π(t) = Σ_i Tr cosh(it dπ(X_i)/B)/(m dim π) ≥ cosh(t r_π).

For this formula first translate by real group elements and then
continue each Fourier coefficient by compact integration of entire
functions. Schur averaging gives the scalar. Jensen on the squared
generator eigenvalues proves the inequality by the nonnegative power
series of cosh(t√x). Smooth kernels at finite t retain trace class.
The new convolution is positive in form order. No positivity of a
complex pointwise density is required.

For distinct links S with individual t_e≥0 let A imply
Π_(e∈S) m_(π_e)(t_e) ≥ R>0. Then for p=N or p=∞,

    ‖K[A]‖_p ≤ R⁻¹ exp[Σ_e β(cosh t_e−1)] ‖K‖_p.        (EC1)

Indeed R K[A] is dominated in form order by the tilted transfer.
Apply ordered eigenvalue comparison. For N integrate the tilted
periodic trace, taking moduli of each kernel, including the unchanged
temporal gauge integrals. Taking the Nth root cancels the repetition
of the tilt. For infinity compare on absolute input vectors directly.
This is simultaneous control on the full interacting row. It uses
neither independent spin labels nor the minimum of the electric kernel.

## EC2. A collective cutoff, including sparse peaks

If Σ_S r_e ≥ s |S|, choose t=asinh(s/β). Since cosh u≥exp(u)/2,

    ‖K[A]‖_p / ‖K‖_p ≤ q(s)^|S|,
    q(s)=2 exp[−s asinh(s/β)+√(β²+s²)−β].             (EC2)

Thus even a few exceptionally high labels contributing the entire
budget are charged. On the graph joining spatial links with a shared
endpoint, maximum degree Δ≤10 in three dimensions. With n spatial
links delete the union of events of mean r≥6√β over connected sets
of size ≥k. Each size l has at most n 10^(2l−2) choices by recording
a rooted depth-first tree walk. The union projector is bounded by the
sum of event projectors. Taking t=2/√β already gives q≤2 exp(−12+
cosh(2)−1)<1/5000 since β(cosh(2/√β)−1)≤cosh(2)−1.
Consequently the discarded row has relative norm at most

    ε = (n/100) (1/50)^k / (1−1/50).                    (EC3)

For 1≤k≤n on a connected graph every retained link has r<6k√β
by extending it to a k-set. The retained transfer Kc therefore has
finite rank by compact ellipticity. A further single-link cap r<s
costs at most n q(s) in addition. In contrast to deleting every
link above a constant times √β, the mean cutoff controls extended
regions at that scale even in growing boxes. It still allows sparse
peaks. Magnetic interactions through the retained labels are exact.
The cut is imposed separately within each row, with no joint classical
law of labels at different times.

## EC3. Original normalization, literal widths and relative error

Write L=N/2=u+v+2b+w, with positive pads, b even and w the actual
width of a marked block H. Assume the original path insertion has
sup cap F, including calibration, so |H(x,y)|≤F K^w(x,y) for w>0.
Then ‖H‖_(N/w)≤F Z^(w/N) when N/w is an even integer by cyclic
kernel domination. The required bound is on the sandwiched difference.
In a placement K^a H K^c with a+c+w=L, replace only the blank
rows. For the first replacement series use

    (K^a−Kc^a) H K^c = Σ_(i=0)^(a−1) Kc^i (K−Kc) K^(a−1−i) H K^c.

For an arbitrary width the last factor has a Schatten exponent
which need not be even. The following separate bound avoids this issue.
For any positive kernel domination |H|≤F K^w pointwise, its even
Schatten norms are bounded by those of F K^w, but interpolation alone
would introduce different periods. Instead retain an exact marked
block, and put

    F_eff = ‖H‖_(N/w) / Z^(w/N)   (‖H‖op for w=0).

Use this actual norm when needed. In particular F_eff≤F for slice
multiplications and the above even exponents. For products of bounded
slice multiplications separated by original transfer powers it is
bounded by the product of sup caps by Schatten Hölder, for ANY width.
For a sum use the signed block norm or the sum of these caps.

There is also a width-independent path argument for contiguous
marks with short width w≤L/2. For even L take d=L/2.
Absorb d−w adjacent blank rows into H (on either or both sides),
leaving them exact and keeping the same placement. Then N/d is even
and the enlarged block has the same pointwise cap. More generally
choose d dividing L, w≤d≤L, retaining as many exterior rows as possible.
For a common enlargement at all placements require d−w≤u+v. If
this fails the original F_eff bound still applies. The cut then
acts only on the remaining blanks. Common left/right absorption
preserves the original contrast algebra.

With w now the chosen width define I_a=K^a H K^(L−w−a)/√Z and Ic_a
using Kc on those blanks only. Use the same Z. In each telescoping
summand, Hölder adds reciprocal exponents to L/N=1/2. Both row norms
are at most Z^(1/N), and the difference costs ε times this. Thus

    ‖I_a−Ic_a‖₂ ≤ A := (L−w) ε F_eff,
    |√D−‖Xc‖₂| ≤ 2A,       |√E−‖Yc‖₂| ≤ 4A.           (EC4)

Xc and Yc use exactly MV5's two and three shifted placements, including
the middle coefficient −2. These are errors after signed assembly,
not lower bounds from unsigned individual terms. Also
0≤1−Tr(Kc^N)/Z≤Nε by the same argument and ordered eigenvalues.
No assertion Kc²≤K² is used. [Lean finite norm source](../../Artifacts/ym-terminal-frontier/P408CrossTransport.lean).

For fixed late index first let the mesh decrease, with polynomial n,
L and F_eff in inverse mesh, and the TB2 positive lower bound on D in
that limit. Take k=ceil(log²(1/a_mesh)) on growing physical boxes.
Then A/√D→0 before taking the late limit. Even k=C log(1/a_mesh)
suffices if C log 50 exceeds the combined polynomial exponent.
The optional single-link cap can be O(log(1/a_mesh)) for logarithmic
β by taking t=1 in EC1 with a sufficiently large coefficient.
Hence the removed large connected electric regions cannot supply a
nonvanishing fraction of either contrast amplitude on the √D scale.
No uniformity over unbounded calibrations or a diagonal exchange
of limits is claimed. This does not bound the retained response below.

## EC4. What survives on the retained electric space

For the same cut let P be the retained label projector and
S=P C^(1/2) M, G=S S*, B=S H S*. For a,c≥1 the exact retained
placement before normalization is

    S* G^(a−1) B G^(c−1) S.

Thus form the signed matrix W from the indicated interior powers
and B before pairing. Its squared amplitude is Tr(W* G W G)/Z.
No inverse or assumed positivity of B occurs. More locally, with
U the original PI1 polar isometry and Q the spectral projection
K≥λ_max exp(−h), EC1 at infinity gives

    ‖(1−P) U Q‖op² ≤ exp(h) ε.

Indeed K−Kc=K^(1/2) U* (1−P) U K^(1/2); invert only on Q.
This last estimate is relative even on tiny vectors of Q. It does
not place a low difference pair in Q. EC4 above handles all absolute
energies together on the stated witness calendar.

The immediate interaction calculation is on G itself. Split retained
labels into two disjoint sectors P₁,P₂ and write G_ij=P_i G P_j.
With B kept complete the off-block correction in two successive
powers is exactly P₁ G² P₁−G₁₁²=G₁₂ G₂₁≥0. For arbitrary z>‖G‖,
the return is G₁₂(z−G₂₂)⁻¹G₂₁. To compare it across two energies
z,z' above ‖G₂₂‖, the difference divided by z'−z equals
G₁₂(z−G₂₂)⁻¹(z'−G₂₂)⁻¹G₂₁ (distinct energies).
For a specified connected l-set with mean r≥6√β take P₂ to
select this event among retained labels. Normalize G,B by the original
Perron eigenvalue λ_max (also scale spectral parameters accordingly).
Then ‖G‖≤1, ‖G₂₂‖≤q^l=:η by EC1 applied to S*P₂S, and
‖G₁₂‖≤√η by the Gram factorization. For two actual normalized
eigenvalues z,z'≥d>η this gives a Lipschitz constant η/(d−η)²
for the return. More importantly, if ξ is the first component of
an eigenvector then the second is L_z ξ with
L_z=(z−G₂₂)⁻¹G₂₁. The exact two-energy mark on first components is

    B₁₁+B₁₂ L_z' + L_z* B₂₁ + L_z* B₂₂ L_z'.

The projected components inherit the metric I+L_z*L_z at equal
energy. For slice marks ‖B₁₂‖,‖B₂₁‖≤F√η and ‖B₂₂‖≤Fη.
Thus the correction to B₁₁ costs at most
F[2η/(d−η)+η²/(d−η)²]. Varying just the right energy costs at
most F |Δz'| η d/(d−η)³ by the resolvent identity. These are
operator estimates before summing spectral pairs. They pay for an
individual rare return including both marked eigenvectors. They do
not imply a relative bound for a nearly vanishing marked entry.
Next estimate the summed signed ordinary-spin returns with both pads
and the induced metric, where neither sector has a small norm.
A low difference does not imply z,z'≥d. MV8 and the neutral Gaussian
chain still prohibit an argument from positivity alone.

## EC5. Controls and scope

![Connected set cost and square response](../../Artifacts/ym-terminal-frontier/TG173.svg)

[Checker](../../scripts/check_ym_tg173.py) reuses the single-square
fusion calculation with the exponential magnetic half and electric
Bessel spectrum. All four edge labels coincide on this quotient.
For defining SU2 take the three unit quaternion generators, B=1.
Then m_j(t)=sinh((j+1)t)/((j+1)sinh t) increases in j by the series
of sinh(x)/x. For discarded j≥J use t=asinh(J/β) and
ε=[exp(β(cosh t−1))/m_J(t)]⁴. N=14, u=1,v=2,b=2,w=0,
mark χ₁/2. The lower estimate uses max(0,‖Yc‖−4A)²/(‖Xc‖+2A)².

| β | J | ε | lower estimate | E/D |
|---:|---:|---:|---:|---:|
|4|6|2.18032e−4|0.643|651.55|
|8|9|4.26729e−5|11.956|894.09|
|16|13|2.45698e−5|6.528|1026.05|
|32|18|6.39537e−5|0|1089.69|

These are floating diagnostics at 48 and 80 basis states, agreeing
within 1e−10 for the reported quantities, without interval enclosures.
In all eight, K²−Kc² has a negative eigenvalue below −1e−12.
The last lower estimate is inconclusive. The square is a test of
transfer arithmetic only. SymPy and exact weight moments, 128 two-energy matrix probes, the 1000
scale controls and TG172 spectral, joint, thermal and original polynomial
square regressions ran locally. No kernel replay or independent review.
[TG143 TB3](YMClayP408TerminalBandCut20261214.md) and
[TG141 OG5](YMClayP408OverlapLoopGram20261214.md) remain controlling.
