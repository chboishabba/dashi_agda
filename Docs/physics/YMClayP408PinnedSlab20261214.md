# TG138 — two-sided slab projection for the signed cut response

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 86b819d89, integrated on 74ec54ca7.
Use [BA30–32](YMClayP408FullSpatialBidi20261210.md),
[BP1–6](YMClayP408BipartitePosterior20261214.md),
[CH2](YMClayP408CutHeat20261214.md), [HJ6](YMClayP408CutHeatJets20261214.md),
[BC5](YMClayP408RetainedBridgeAmplification20261210.md) and the
[even-period all-set estimate](YMClayTerminalAllGroupUniformMarkedUV20261204.md).
Wilson DOI 10.1103/PhysRevD.10.2445. For strong log concavity, Brascamp–Lieb
and Bakry–Émery see Saumard and Wellner [arXiv:1404.5886](https://arxiv.org/abs/1404.5886).
We use the classical Gaussian integral, conditional projection and heat
Bochner identity. The slab construction, sparse conditioning and marked
error estimates below are DASHI deductions. Preserve donor and JMD attribution.

## PS1. Keep both physical pins

Work on BP's original defining SU(2) periodic law. Use the same two cuts,
independent measurement heat, f=E[F|raw cuts] and N=E|f|², for F=U,V.
Take disjoint blank slabs of radii r lattice steps about the two cuts,
1<=r<=beta^(1/6) with r^6=o(beta). Retain A, the two end slices of
each slab and all temporal links in the slabs. In their given frames
transport the spatial links along the temporal lines to the left pin.
The Haar change has unit Jacobian. Write W_(k,e), 0<=k<=2r, for these
links, L_e=W_(0,e), R_e=W_(2r,e). The relative holonomy stays in R.
Given A the interiors have precisely the Wilson spatial action plus

    beta/2 sum_(k,e) |W_(k+1,e)-W_(k,e)|².

This follows by factoring the original density with endpoints fixed.
For r=1 the variable part per link is -beta W dot (L+R).
Thus the actual temporal neighbours enter jointly, including the
possibility L=-R. More generally for the original unobserved bridge
b_P(A)=E[X_P|A], X_P=beta(1-Re W_P) on the central slices, varying
an endpoint in tangent direction h gives

    D_L b_P[h] = beta Cov(X_P, W_(1,e) dot h | A),
    D_R b_P[h] = beta Cov(X_P, W_(2r-1,e) dot h | A).           (PS1)

Differentiate the normalized integral. Endpoint-only actions cancel.
These derivatives are at fixed transport. The noisy conditional mean
uses the same formula in a fixed observation frame. At r=1 opposite
variations cancelling in L+R give zero joint derivative. A single
nearest-end replacement loses this cancellation.

## PS2. A sparse retained set and a uniform conditional inverse

Choose d=c0/r² for a sufficiently small absolute c0. Use
W_(k,e)=L_e (sqrt(1-|x|²),x) in the positive hemisphere with
|x_i|<=d/sqrt(3). Call a column externally excluded if |R_e-L_e|>d
or a spatial face of the left pin through it has |L_P-1|>d.
Among the rest exclude a column if any interior link leaves its box.
Write H for the union, h=|H|. Retain the labels and all interior
values in H. Conditioning on this information puts the other columns
on a product of boxes, without an extra constraint on their variables.

Every excluded column charges either a large left face or the temporal
faces of that column with total X >= c beta/r^5, by chord triangle
and Cauchy over 2r steps. A face can be charged at most four times.
For any specified k columns use all their candidate faces, <=C r k
in number. The original all-set moment and a subset count give

    P(h>=k) <= (e n/k)^k exp(C r k - c beta k/r^5).             (PS2)

Here n is the total cut link count. In particular E h/n <=
C exp(-c' beta/r^5) by the one-column estimate before the union bound.
This does not require h=0 anywhere in the large volume.

For spatial faces wholly among the remaining columns the BA30 chart
bound gives Hessian >= -C beta d I after summing by bounded incidence:
|W_P-1|<=C d, D²(1-Re W_P)=|D W_P|²+<W_P-1,D² W_P>.
For the temporal action use the common L frame in each column.
The vector parts alone give the Dirichlet difference Gram, with
variations zero at both ends. The scalar parts give a positive Gram
plus error >=-C d² I before multiplying by beta, since scalar
differences are O(d²), also at the pinned ends. Summing squares
along each path gives sum |v_k|² <= 4r² sum |v_(k+1)-v_k|².
The log Haar cost has Hessian >=-4 I. Thus omitting the mixed spatial
faces gives Hessian >= c beta/r² I for large beta. No smoothness
assumption on the excluded columns was used.

Mixed spatial faces touching H can have either sign. Let B be the
remaining interior links in them, |B|<=C r h. On each such chart
coordinate observe an auxiliary Gaussian with mean x and precision
C0 beta, independent given the original history. Retain these values
too and call the enlarged information S. They are **not** supplied
to the physical observer Y. Their normalized densities integrate to
one before conditioning. The mixed negative Hessian is bounded by
C beta times the identity on B by incidence and the quaternion
product rule, so C0 sufficiently large restores the same conditional
lower bound for every Gaussian outcome. Consequently

    Var(g|S) <= C r²/beta E[|grad_chart g|² | S].                (PS3)

This is the convex Neumann Poincaré estimate of BA31 with weight one.
All constants are independent of the count and placement of defects.
For a Gaussian coordinate outside the chart no truncation of its
observed value is needed. Conditioning directly on every neighbour
instead would recreate a new uncontrolled mixed boundary.

## PS3. Remove private slab predictions throughout a lower heat interval

Put a=E[f|S], u=f-a. These are projections of the padded prediction,
not conditional means of the raw interior mark. Let T_t g=E[g|Y_t],
on the unchanged joint law of histories and auxiliary variables.
For a smooth scalar test l(Y_t), its average given the history is
P_t l on the raw cuts. Nonnegative Ricci curvature gives

    2t |grad P_t l|² <= P_t(l²)-(P_t l)².

Indeed integrate 2 P_s |grad P_(t-s) l|² from 0 to t and use
the heat gradient inequality from Bochner. Chart to raw cut derivative
norms are bounded uniformly since each central link uses its own
coordinate and fixed left and right rotations. Hence by PS3,

    |E[u l(Y_t)]|² <= E|u|² E Var(P_t l|S)
                   <= C r²/(beta t) E|u|² E|l(Y_t)|².
    ||T_t u||² <= C r²/(beta t) N.                             (PS4)

Density and Hermitian duality give the same estimate for complex marks.
No likelihood maximum or posterior Poincaré constant occurs here.
CH2 applies to any fixed joint input by conditioning it first on the
raw cuts. Therefore 2 int_s^infinity J_u <= C r²/(beta s) N.
Cauchy against the full gradient proves

    2 int_s^infinity |J_f-J_a| <= C (sqrt(r²/(beta s))
                                      + r²/(beta s)) N.         (PS5)

Take s=r² log(beta)/beta. This tends to zero and lies between t_low
and t_0 of BP6. On [s,t_0] only the projection on the two physical
pins, temporal transports and sparse retained data is needed at o(D_j)
cost. For instance r=floor(beta^(1/7)) grows and the bound is uniform
in volume. This result does not remove the private part for t near zero.
A scalar Gaussian of variance r²/beta measured with additive variance
2t has linear prediction fraction (r²/beta)/(r²/beta+2t), illustrating
why a Poincaré estimate alone cannot extend PS4 to arbitrarily small t.

## PS4. Project both slots of the BP6 face term

Use the gauge-randomized orbit channel of BP, with the same posterior
for both marks. The law of (f,Y) agrees with raw heat by gauge invariance.
PS4 also applies to this channel by averaging the heat test over the
gauge action (Jensen and isometry). Use this choice consistently for a.
Equivalently average the conditional prediction of a given the cuts
over their gauges before applying CH2. BP4 and RP9 then apply to a:
the score is the derivative of the orbit likelihood, and deletion
uses only E|a|²<=N. In particular BP6 on [t_0,t_new] can use a
instead of f by PS5, without any exchange of raw-mark variances.

Put b_S=E[X|S] before observing Y. Under the box law given S,
w dot X for any fixed unit w is C beta-Lipschitz by incidence.
PS3's strong convexity gives the tail about its conditional mean

    P(|w dot (X-b_S)|>v | S) <= 2 exp(-c v²/(beta r²)).         (PS6)

For clarity, use the Bakry–Émery log-Sobolev inequality with curvature
c beta/r² followed by the exponential moment argument: for the centered
Lipschitz function and log mgf K, lambda K'-K <= C beta r² lambda²,
then integrate (K/lambda)'. The box version follows by extending
V-mu |x|²/2 convexly by the supremum of its supporting planes on the
box, adding j times squared distance to the box and restoring the
quadratic. Smooth by convolution, pass to the limit at fixed j then
j to infinity by Gaussian domination, extending the test Lipschitzly.
The same argument applies without auxiliaries when mixed faces are absent.

The orbit likelihood ratio given S is <=exp(C n z^4) by the BP2
deletion bound. Integrating the minimum of one and this multiple of
PS6 gives a conditional second moment <=C beta r²(1+n z^4)
uniformly for fixed y and any unit direction chosen at y. Use conditional
Cauchy in the direction of the covariance vector to obtain

    E ||Cov(a,X-b_S|Y)||² <= C beta r² (1+n z^4) N.              (PS7)

The integrated cost with weight z^8/beta² is at most
C r²/beta (q_0/n + q_0^(3/2)/sqrt(n)) N=o(N) for theta<1/3.
The integrated leading square is O(N) by BP6's individual gradient
derivation, so the cross term tends to zero by Cauchy. This projects
both slots onto the same retained data throughout BP's interval.

## PS5. Remove even the sparse data from the face slot on a growing interval

Use only A and set b=E[X|A] as in PS1. Define an intermediate
reference on the non-externally-excluded columns with the box constraint,
dropping all spatial faces touching external exclusions. Its vector b0
is the expected central X on fully included faces, zero elsewhere.
It depends only on A. It has the same convexity bound by PS2.

Condition now on A, the actual excluded labels and values, without
Gaussian observations. Compare to that reference by adjoining independent
reference coordinates on the internally excluded columns, drawn from
their marginal under the reference. Given these adjoined coordinates,
the two remaining box densities differ by a normalized ratio at most
exp(C beta r h): only faces meeting H can change and each costs <=2 beta.
All temporal terms of the remaining columns agree. The central face
vectors differ only on <=C h faces by <=2 beta each. Apply PS6 to
the reference **before** conditioning on the adjoined coordinates,
using the joint ratio bound after integrating them. This yields for
each unit direction a squared deviation from b0 of expected size

    <= C [beta² h + beta r² (1+beta r h)]

conditional on the labels, values and A. At fixed y the orbit likelihood
adds C n z^4 inside the parentheses. The comparison is of normalized
probabilities on the same remaining boxes. No assumption that all
plaquettes on the physical volume are small is needed.

Write k=ceil(n exp(-c1 beta/r^5)) with c1 sufficiently small.
By PS2, P(h>=k)<=exp(-c k beta/r^5). Choose c1 also small enough
that k>=n^(3/4) on the fixed logarithmic calendar. On q<=n^theta,
theta<1/3, exp(C n z^4) times this tail is still superpolynomially
small. Thus E[h|Y=y]<=2k uniformly, also for a second history independently
resampled from the **original** interior given A after observing y:
its A marginal has the same likelihood cap relative to the original.
Use this second history and Jensen to compare b to b0. We obtain

    E[|w dot (X-b)|² | y] <= C [beta² r³ k + beta r²(1+n z^4)]  (PS8)

for each direction fixed after y. Consequently in PS7 one can replace
b_S by b (estimate X-b directly) up to any q_end<=q_0 with

    r³ q_end k/n = o(1).                                        (PS9)

Indeed the extra integrated squared error is <=C r³ q_end k N/n.
For r=1 this includes a fixed positive power of n by log n comparable
to beta. For r=floor(beta^(1/7)) it includes q_end=exp(beta^(1/8))
eventually. Both dominate q_new. There is no assertion of this removal
up to every theta<1/3. BP3 alone would not supply PS8.

## PS6. What survives on the original calendar

Let [J_g] mean J_(g_U)-delta J_(g_V), and [C(g,b)] mean the same
signed combination of E||Cov(g,b|Y)||². Put t_end=log(n/q_end)/24
with q_new<=q_end<=q_0 as above. At fixed inner witnesses, then in
the ordered late limit with E_j=O(D_j), the joint result is

    E_j-delta D_j =
      2 int_[t_low,s] [J_f] dt + 2 int_[s,t_0] [J_a] dt
      + 96/beta² int_[t_0,t_end] z^8 [C(a,b_S)] dt
      + 96/beta² int_[t_end,t_new] z^8 [C(a,b)] dt + o(D_j).    (PS10)

All predictions integrate over hidden data using the original observation
law. In particular the conditional subtraction in the last term is
E[a b|Y]-E[a|Y]E[b|Y]. Both endpoint scores in PS1 enter its b.
Replacing a by E[F|S] would generally be invalid. For example for a
fair sign F, an independent raw cut and S revealing F, f=a=0 while
E[F|S]=F. This also explains why repeated outward projection cannot
simply assume that the same padded norm is retained.

The estimate removes the private slab gradient on a range extending
to vanishing observation time and removes the entire interior from
the face slot on the PS9 range. The spatial seam between physical
slabs is unchanged. Even growing r here has vanishing physical width.
Next calculate the signed propagation of the projected mark through
the adjacent retained pins: compute the overlap of two conditionally
independent central histories given S when testing a against b, keeping
the common posterior denominator. The short interval [t_low,s] and
the collective signed response still need a physical estimate.
No uniform BC5 margin, B2/L5, all-group extension or independent
acceptance follows. TG94 same-H scope, A0.1, A0.2/C1, G1 and V1/V2
are unchanged. Both Clay flags false.

[Finite checks](../../scripts/check_ym_pinned_slab.py) and
[scalar Lean source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean).

## PS7. Actual overlap and repeated redraws

On raw cut space define P f=E[f|S] and K=P*P, so K first draws S
given the cut, then a fresh cut from its original conditional law
given S. It is a positive self-adjoint contraction. In particular

    <f,K f> = E |a|² = E[conj(f(Xcut)) f(Xcut')].

Here the two central histories are independent given the same S.
The observation likelihood attaches to the first history only:
T_t a=T_t K f. Weighting both copies by it changes the denominator.
At fixed y draw S and S' independently from their posterior. Then
Cov(a,b|y) is half the expectation of (a(S)-a(S'))(b(A)-b(A'))
for real marks. Each a uses an independent **untilted** central redraw.
The two signed slots use the identical kernel K.

One can remove a growing number of these slab fluctuations simultaneously.
For every observed test l, PS3 and the PS4 heat calculation give

    <T_t* l,(I-K) T_t* l> <= C r²/(beta t) ||l||².

For every integer m>=1, (1-x^m)²<=m(1-x) on [0,1]. Spectral calculus
and duality yield ||T_t(I-K^m) f||² <= C m r² N/(beta t).
This avoids a quadratic accumulation in m. Integrating as in PS5 now
allows a to be replaced throughout [s,t_0] by K^m f with
m=floor(sqrt(log beta)). The same replacement in both face integrals
follows from the BP6 individual approximation and PS7–9 for K^m f
(which only require its squared norm <=N). For those integrals alone
one can take any m=o(beta t_0/r²). All these draws reuse the same
operator with freshly sampled conditional data at each step. They
need not share one fixed bad set.

In particular the spectral projection onto K<=1-eta, 0<eta<=1,
contributes squared prediction at most C r² N/(eta beta t) by the
same dual bound. Taking eta=1/sqrt(log beta) removes this entire
spectral range from [s,infinity) with integrated gradient error o(N)
after Cauchy. The surviving near-one sector belongs to a conditional
redraw on the same cut, not to the physical Hamiltonian. No equality
or commutation with physical translation was used. Next bound the
signed U,V overlap on this sector against the true temporal bridge,
including the common normalization. An eigenvalue-one component of
the redraw is not excluded by the argument.

## PS8. Absorb the mixed Gram error on the concurrent four/six interval

Use [TG137 AL1–6](YMClayP408AntipodalLoopScore20261214.md), preserving
its antipodal selection and the six-edge channel. There is a stronger
estimate than the absolute O(n z^14 N) count in AL5. Let i index both
loop lengths, d_i=z^length(i) Cov(f,h_i|Y), and write

    H=E sum_i 3 length(i) |d_i|²,     R=n z^16 N.

For each incident pair freeze both coefficients outside its union
as in AL3. The difference of either scaled coefficient from its
frozen value has L² norm <=C z^(length(i)+4) sqrt(N). The sum of
these squared errors over all incident pairs is <=C R by bounded
multiplicity. The sum of the squared norms of the frozen coefficients
over pairs is therefore <=C(H+R). In the quadratic pairing the gradient
factors are bounded. Changing both coefficients costs at most
C(sqrt(H R)+R) by Cauchy **over pairs and observations together**.
Changing the deleted density to Haar now costs C z^4(H+R) by AL2.
The Haar Gram is diagonal. Restoring the diagonal coefficients has
the same Cauchy cost. AL4's gradient residual also has squared norm
<=C R. Thus

    |J_f-H| <= C (sqrt(H R)+R+z^4 H).                          (PS11)

This absorbs the mixed first correction even when its character matches.
For small z, Young gives H<=C(J_f+R), so there is no assumption on
the size of the unknown diagonal. On [t_0,infinity) the integrated R
is O(n^(2 theta-1) N), while the integrated J_f is <=N/2. Hence
the AL6 formula holds for **every fixed theta<1/2**, theta>0.
The argument no longer needs the square-pair first-correction cancellation
for this error, but still uses AL's full score through length six.
At theta=1/2 the residual bound is order N and this proof stops.

## PS9. Project both loop lengths through the enlarged interval

For h the joint raw four/six trace vector use b_S^h=E[h|S] and
b^h=E[h|A]. Its unit contractions have Lipschitz constant O(1) by
bounded incidence. PS6 therefore gives subgaussian variance proxy
C r²/beta. Crucially log r_x(y), as a function of the input cut, has
Lipschitz constant C sqrt(n) z^4 by interchanging x and y in BP4
(the orbit kernel is symmetric by Haar invariance and heat symmetry).
The same bound holds on every chart. If L is this log likelihood,
PS6 applied to L and Jensen give

    E[exp(2L)|S]/E[exp(L)|S]² <= exp(C r² q/beta).

Cauchy on the PS6 tail then gives for any unit w at fixed y

    E[|w dot (h-b_S^h)|² | y] <= C r²/beta (1+r² q/beta).       (PS12)

This uses concentration of the log likelihood, avoiding a volume
oscillation cost on a typical chart. The integrated error weighted by
z^8+z^12 is <=C r²/beta (q_0/n+r² q_0²/(beta n)) N=o(N)
for theta<1/2. For PS8 with A alone, given excluded labels and values
compare the remaining density to the reference as before. On fixing
adjoined values the density ratio is bounded by exp(C beta r h_count)
in BOTH directions, where h_count is the number of excluded columns.
To apply the likelihood, evaluate it on the actual central links
(including fixed excluded values), a function of the remaining
coordinates only. On the reference product of boxes this function's
log has the same Lipschitz bound. The two-sided ratio transfers the
tilted reference at cost exp(2 C beta r h_count); its tail is handled
by the preceding Cauchy estimate. Integrate over the adjoined variables
using the joint reference law as in PS5. Hence the right side of PS12
for b^h acquires only an additional C r³ k term, including the independent
resample for centering. The PS2 count remains valid since
sqrt(n q_0)=o(n^(3/4)) for theta<1/2. PS9 therefore suffices again.

In PS10 now take any 0<theta<1/2, keep the first two integrals and
replace the last two by integrals over the same respective ranges of

    24 z^8 [C(a,b_4)] + 36 z^12 [C(a,b_6)],

using b_S^h on [t_0,t_end] and b^h on [t_end,t_new], restricted to
the indicated lengths. PS7's repeated redraws remain valid by PS11
applied to their actual conditional predictors. This is the controlling
version. The next physical calculation is still the signed overlap
of the near-one redraw sector with the two true endpoint responses
PS1, now including both loop lengths. Neither a spatial character
selection nor a bound for the redraw alone identifies a mass gap.
