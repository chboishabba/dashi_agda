# TG179 — Electric character visits and padded returns without a resonance denominator

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry [#1589](https://github.com/chboishabba/dashi_agda/pull/1589) b2ae4d60a, integrated over 146ca13e8.
Reuse [TG173 EC1–4](YMClayP408ElectricClusterCut20261214.md),
[TG176 PR1–4](YMClayP408PacketReturn20261214.md),
[TG177 OS1–5](YMClayP408OuterShellResummation20261214.md),
[all-group UV §9 and even supplement](YMClayTerminalAllGroupUniformMarkedUV20261204.md),
[TG137 AL1](YMClayP408AntipodalLoopScore20261214.md) and
[BC5](YMClayP408RetainedBridgeAmplification20261210.md).
Sources under the [attribution policy](../SourceAttributionPolicy.md):
[Wilson](https://doi.org/10.1103/PhysRevD.10.2445),
[Lüscher](https://doi.org/10.1007/BF01614090),
[Biskup Thm 5.8](https://arxiv.org/abs/math-ph/0610025),
[O'Carroll and Faria da Veiga](https://arxiv.org/abs/2005.00899),
[Serre](https://doi.org/10.1007/978-1-4684-9458-7), Simon, Trace Ideals
and Their Applications, Ch. 2. Retain prior JMD, donor and reviewer
credits. The displaced row, visit estimate and padded application are
DASHI deductions. This supplies an estimate for a chosen exterior in
PR1. It leaves the coherent response through the retained space open.

![Reflected face multiplicity and measured square suppression](../../Artifacts/ym-terminal-frontier/TG179.svg)

## EV1. A fully missing temporal face with its five neighbours

Use the actual isotropic Wilson action with s(g)=1−Re tr ρ(g)/dim ρ
for the given faithful unitary representation, d=dim G, β≥2. Assume
even time length N and spatial sides divisible by four, all ≥4 as on
the cited suitable calendar. Keep H₀=sup log β / min(spatial sides)
finite. Write V for four-volume. Fix a spatial direction 1 and both
transverse parities. The target temporal faces 01 have these transverse
coordinates modulo two and unrestricted 0,1 coordinates.

Tile by closed 1×1×2×2 boxes so each target sits in the transverse
middle. Use the unit 012 cube from this face towards one side of its
tile in direction 2, reflecting the choice in adjacent tiles. Let p
be its target, F_p the other five faces. For ANY subset I of targets,

    E exp β Σ_(p∈I) [s_p + ¼ Σ_(f∈F_p) s_f] ≤ exp(4J |I|),
    J=48+3 log B−4 log h+2d H₀.                         (EV1)

Here h≤1≤B are the Haar ball and half-weight bounds in the UV owner.
In particular the cost is independent of β on this calendar. The
usual unit-cube exponential moment with coefficient 1/192 would not
pay for deleting a whole face.

Proof. The even supplement applies directly to these rectangular
tiles: the tile counts are even, boundary planes pass through sites,
and the same two-half copying maximizer works with tangential links
shared. Reflected real deficits are insensitive to orientation.
The homogeneous product has V/4 tiles. Target faces occur once.
Opposite 01 faces have the other parity in coordinate 2 and occur at
most twice. Faces 02 or 12 are shared across a 1 or 0 boundary at
most twice. No remaining face is a target. Thus in the numerator
after dissemination all faces involving axis 2 still have at least
half their original coefficient. Drop everything except those used
in open peeling along **axis 2**, holding all 2-links fixed. For side
length L₂ the numerator is at most (B β^(−d/2))^[3V(1−1/L₂)].
The original denominator is at least exp(−48V)(h β^(−d/2))^(3V+1)
by the maximal tree restriction. The log ratio is at most JV.
The chessboard power |I|/(V/4) gives EV1. Translated tilings treat
each parity separately. There is no simultaneous deletion assertion
for overlapping classes.

## EV2. Displaced rows and an ordinary electric sector

On the physical invariant space use K=M C M with the full magnetic
halves, C the raw product convolution, S=C^(1/2) M mapping physical
vectors into raw electric space, K=S* S, Z=Tr K^N. Keep the inclusion
of invariants and its adjoint (site Haar projection) implicit.
On a set A of spatial links of the preceding class let U translate
each electric link on the left by g_e. Then

    ‖S* U S‖_N / Z^(1/N)
        ≤ Π_(e∈A) exp(4J−β s(g_e)/24).                 (EV2)

Indeed C is central on each link and commutes with U. Between the
physical states the displaced row is M U C M with gauge projection
on both sides. In raw coordinates these projections integrate the two
endpoint frames independently. Changing to the relative temporal
frame gives the original plaquette product except for one insertion
conjugate to g_e or its inverse in each displaced temporal face.
Explicitly, for frames a,b and endpoints x,y the face argument
g_e^(-1) a_i x_e a_j^(-1) b_j y_e^(-1) b_i^(-1) conjugates by
a_i^(-1) to the shifted standard argument with temporal variables
a_j^(-1)b_j and a_i^(-1)b_i. The extra frame variables have normalized
Haar mass one. This is why centrality of g_e is unnecessary. It
would be incorrect to translate an invariant vector and declare it
invariant without the projections.

For the shifted deficit s'_p the unitary chord triangle inequality
and cube boundary identity give s(g_e)≤6(s'_p+Σ_(f∈F_p) s_f):
first compare shifted and original face, then fill the original by
the other five faces with parallel transports. Thus the weight ratio
is at most exp β[s_p+¼ Σ_F s_f−s(g_e)/24]. The Schatten power is
the trace of N alternating rows and adjoints. The adjoint inserts
inverse translations, with the same bound. The untouched magnetic
halves rejoin. Apply EV1 on N|A| targets and take the Nth root.
All these comparisons are on the original periodic integral.

Choose an embedded circle in G and its order-r subgroup generated by
g, r≥2. The character projection P_e on a chosen residue of left
translation is the usual normalized Fourier sum of U_e(g^j). Use
Q_e=1−P_e. For Q_A=Π_(e∈A) Q_e and R_A=S* Q_A S, expansion and EV2 give

    ‖R_A‖_N ≤ q^|A| Z^(1/N),
    q = 1−1/r + (1/r) Σ_(j=1)^(r−1) exp(4J−β s(g^j)/24).   (EV3)

The identity coefficient is 1−1/r. Each other coefficient has modulus
1/r. The chosen residue can vary by link. For r=3 these are literal
C₃ characters on raw electric links. They need no identification with
a spatial rotation or replica label. For fixed r, q≤1−1/(2r) at
sufficiently large β. More generally s(g^j)≥c min(j,r−j)²/r² by
faithfulness, Taylor expansion and compactness on the circle. Thus
even r≤c₀√β works for sufficiently small fixed c₀, by summing
2 exp(4J) Σ_(j≥1) exp(−c j²/(24c₀²))≤1/2.
No comparison of the bare slope across different groups is required.

## EV3. Pay the resonant columns without reopening them

Use the original G₀=S S* and Q=Q_A for nonempty A. Write C₀=Q G₀ Q,
P=1−Q and J₀=Q G₀ P. Then Tr C₀^N=Tr R_A^N≤α^N Z with α=q^|A|.
Take positive eigenvalues z_i of G₀ and c_l of C₀ with orthonormal
vectors v_i,w_l. Put Y_li=⟨w_l,Qv_i⟩. For α<t<1 and 0≤k≤N,

    Σ_(c_l≥t z_i) z_i^(N−k) c_l^k |Y_li|²/Z
       ≤ t^k (α/t)^N.                                   (EV4)

Simply replace z_i^(N−k) by (c_l/t)^(N−k) and sum first in i by
Bessel. For k=1 this pays the G₀-metric normalized overlap too.
It does not count resonances or bound their unweighted rank.

Go further without a packet split. Write G₀ V=V D₀ on all positive
columns and X=P V, Y=Q V in operator notation. Iterating Y D₀=
J₀ X+C₀ Y gives the exact identity on individual columns

    Y_m=Σ_(k=0)^(m−1) C₀^k J₀ X D₀^(−k−1),
    Y−Y_m=C₀^m Y D₀^(−m).                              (EV5)

This series need not converge as m→∞ on a column with c_l>z_i.
For an integer pad a≥m+1, the **padded** physical lift is instead

    U_a=G₀^(1/2) V D₀^(a−1/2)=V D₀^a,
    U_a−U'_a=G₀^(1/2) Q C₀^m Y D₀^(a−m−1/2),

where U'_a uses X+Y_m. All powers after padding are nonnegative.
The first three factors G₀^(1/2) Q C₀^m have modulus C₀^(m+1/2)
on Q. Hölder with reciprocal exponents (m+1/2)/N and (a−m−1/2)/N gives

    ‖U_a−U'_a‖_(N/a) ≤ α^(m+1/2) Z^(a/N).             (EV6)

Thus for a+c=N/2, both ≥m+1, the signed marked matrix
U_a* Hhat U_c/√Z differs from the one using the two approximate
lifts in Hilbert–Schmidt norm by at most F(2e+e²), e=α^(m+1/2),
where Hhat is the polar transport of the original slice mark, norm
≤F. This follows by keeping both mixed errors and their joint term.
The two and three placements cost respectively 2 and 4 times the
same bound on contrast amplitudes. In particular m of order log²(1/a_mesh)
for fixed r suffices on positive physical pads with polynomial F.
No offset, small resonance rank, absolute-energy cutoff, convergence
of an unpadded resolvent or mark diagonalization is needed. Use
individual columns first and Schatten closure of the padded products
for infinite rank. The retained X and actual energies still enter EV5.
This does not compute them or solve the retained dynamics.

## EV4. Joint local patterns on every blank arc

One can also remove the dependence on unknown eigenvectors in the
**truncation**, using only products of the original rows. Partition
one parity class into disjoint patches of l links (allow a shorter
last patch). Prescribe one joint residue pattern per patch. Let P_B
be the product of the requested link projectors on patch B and
Q_B=1−P_B. For a subset I of patches put R_I=S* (Π_(B∈I) Q_B) S.
Write T=Σ_(j=1)^(r−1) exp(4J−β s(g^j)/24). For |B|=l the identity
coefficient is 1−r^(−l) and all other Fourier coefficients have
modulus r^(−l). By EV2 and disjointness,

    ‖R_I‖_N/Z^(1/N) ≤ q_l^|I|,   q_l=1−[2−(1+T)^l]/r^l

when (1+T)^l≤3/2, which also bounds the shorter patches. Thus the
complement of a single prescribed pattern, even when large, satisfies
EV3–6 with α=q_l for that patch.

Expand a window of m consecutive blank rows by inserting the raw
electric character resolution on the selected links in each row.
Keep the sum of paths visiting the prescribed pattern in **every**
patch at least once during the window. Visits need not coincide
between patches. If there are n patches the exact kept operator is

    W_m=Σ_(I⊆[n]) (−1)^|I| R_I^m,
    ‖K^m−W_m‖_(N/m) / Z^(m/N) ≤ (1+q_l^m)^n−1.         (EV7)

This is inclusion-exclusion on the ordered terms of a matrix product.
All missed patterns in I must be absent at each step, so distributing
the row sums gives exactly R_I^m. No row commutation or positive
trajectory law is needed. Hölder and the binomial theorem give the
bound. In particular imposing this rule on disjoint successive windows
j, possibly with different classes, yields total relative error at
most Π_j(1+q_l^m)^(n_j)−1 by telescoping or expanding window errors.
Untouched residual rows cost one in the matching normalized Schatten
norm. The two blank arcs around a width-w mark can use separate
windows: with total blank length N/2−w the absolute amplitude error
is at most this product excess times TG173 EC3's F_eff. This follows
by Hölder including the original marked block. It needs no positive
lower bound on either pad. Keep Z unchanged throughout. Sum the signed
placements before estimating the contrast, with the same 2 and 4
error factors as in EV3.

For example use r=3 and let L=log(1/a_mesh), l=floor(log_3 L)
at large L, m=ceil(2·3^l L²). On the positive logarithmic β calendar
l T→0. Then q_l^m≤exp(−L²). In each cycle use the 12 orientation
and transverse parity classes successively and all 3^l patterns
successively within each class. Short patches can repeat patterns.
One cycle costs O(L⁴) rows and vanishing physical time. A partial
cycle at an end may be left exact. At polynomial geometry and
calibration the total amplitude cost is superpolynomially small,
hence o(√D) at fixed late index on the [TG143 TB2](YMClayP408TerminalBandCut20261214.md)
witness before the late limit. This is a statement about a sum of
paths with scheduled visits, not about probability of individual
histories. It applies to the original full transfer independently
of the finite EC cut. A visit on raw electric labels is not an
independent physical redraw of a link.

## EV5. Signed survivor and reverse test

For one patch set R=S* Q_B S and A=S* P_B S. The sum through the
first hit in m steps is exactly Σ_(j<m) R^j A K^(m−1−j)=K^m−R^m.
For two prescribed consecutive windows the mixed term R₂^m R₁^m
in (K^m−R₂^m)(K^m−R₁^m) is paid by the product of EV7 costs.
The surviving factors **A** still carry all other links. Even
ubiquitous visits need not give contraction of the signed physical
observable. Tensor the TG177 slow transfer with a rank-one auxiliary
row whose electric lift has flat character amplitudes, so S maps
x to K^(1/2)x tensor the uniform unit vector on character labels.
Then S* U S=0 for each nonidentity group translation, A=r^(−l)K
and R=(1−r^(−l))K exactly. Every kept window is a scalar times
K^m. The original slow pair still has E/D→0. This finite control
rules out deriving a rate from EV2 or the visit counts alone. It
does not realize the Wilson magnetic Gram.

The next interaction term to control is the sum over first-hit
locations j of R^j (A−r^(−l)K) K^(m−1−j) on the two reflected
placements, with the same normalization and spectator links.
EV2 alone gives at most r^(−l)((1+T)^l−1) Σ_(j<m) q_l^j
in relative Schatten norm, bounded by 2((1+T)^l−1). This estimate
may lose against the number of physical rows and mark calibration.
The scalar part retains the original propagation, so even a better
estimate of that difference alone cannot close B2. Estimate the
connected spatial return of the actual visited Gram between
neighbouring patches with the scalar part retained, in the signed
[TG177](YMClayP408OuterShellResummation20261214.md) endpoint pairing.
The [TG178 endpoint envelope](YMClayP408OptimalEndpointBudget20261214.md) can be applied to the original signed response. The electric paths have no positive joint law on which to perform its conditional revelations. The coherent physical lower bound and the [OG5](YMClayP408OverlapLoopGram20261214.md)
source, field, group, synthesis and verification obligations remain.

### EV5a. Adjacent patch returns with the scalar propagation retained

For disjoint patches B,D in the same class, including neighbouring
patches, put p_B=r^(−|B|), u_B=(1+T)^|B|−1 and similarly for D.
Write L(F)=S* F S and Δ_B=P_B−p_B I. Then

    L(P_B P_D)=p_B p_D K + p_D L(Δ_B)+p_B L(Δ_D)+L(Δ_B Δ_D),
    ‖L(Δ_B Δ_D)‖_N ≤ p_B p_D u_B u_D Z^(1/N).             (EV8)

Each centered Fourier series has no identity coefficient. The two
supports cannot cancel as translations on disjoint raw links, and
EV2 applies to their union. Multiplying the two nonempty subset
sums proves EV8. The same product bound holds for any number of
disjoint patches of this class, with one factor p_B u_B for each
centered insertion. Centering here is by the Fourier constant only.

More precisely let φ(F)=Tr[K^(N−1) L(F)]/Z on raw insertions.
It is a positive state. For the actual equal-row covariance,

    |φ(P_B P_D)−φ(P_B)φ(P_D)| ≤ 2 p_B p_D u_B u_D.

The subtracted means cost the second copy of the bound by Hölder.
At distinct rows use the ordered normalized trace with one L at each
row and the intervening original powers. The same connected bound
follows by Hölder, even for adjacent rows. There is no assertion of
a classical joint measure at different times. For the signed reflected
test with a bounded block on each arc, insert Δ_B,Δ_D on blank rows.
Its absolute trace cost on each placement is at most the product of
the two F_eff caps times p_B p_D u_B u_D by the same period Hölder
rule. If centered by the actual φ means instead, the expansion with
both mean corrections costs at most four times this amount. The
scalar and one-sided terms in EV8 remain when assembling a complete
visit. In particular these bounds have no separation decay and cannot
be summed over all ordinary returns as a mass estimate.

The outstanding calculation is the long-distance part of that
complete marked trace after joining the visits through the magnetic
Gram. In particular one needs the retained scalar-channel connected
propagation with the two moving marks of OS4, beyond the small
nonidentity factors in EV8. The slow-register test keeps exactly that
channel. This is the same B2/L5 problem, not another receiver.

## EV6. Checks

[Local checker](../../scripts/check_ym_tg179.py) tests 14,400 reflected
tiles, 729 exact three-row paths (48 negative traces), 540 thermal
inequalities and 120 noncommuting lift identities with 360 padded
bounds, plus 36 two-patch and slow-register controls. On the exponential SU(2) square of TG173 use the raw C₃
torus rotation on one link. Site averaging gives the fraction of
weights −j,−j+2,…,j in each residue by Schur's lemma. For N=30 and
m=5, omitting the zero residue at every row gives the following
measured q=‖R‖_N/‖K‖_N and window errors. The displayed errors are
the differences of contrast operators in HS norm after imposing a
zero-residue visit in every complete five-row window of each pad
(u=5,v=6,b=2). A short final window is exact.

| β | q | first error | second error |
|---:|---:|---:|---:|
|2|0.04816|1.47e−9|1.74e−7|
|4|0.29227|5.22e−6|0.00166|
|8|0.58075|1.50e−5|0.05036|
|16|0.66259|1.01e−6|0.09069|
|32|0.66666|2.13e−9|0.09597|

The second error stays appreciable at fixed m. Orders 48 and 80
agree within 1e−10 in the tested outputs, without rigorous quadrature
enclosures. These reduced tests do not simulate a four-dimensional
continuum field. [Lean](../../Artifacts/ym-terminal-frontier/P408CrossTransport.lean)
and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) give finite
algebra only. No kernel replay, CI or independent acceptance.
