# TG110 — reflected interpolation and a growing Wilson covariance window

13 December 2026. Johl Brown / DASHI, ChatGPT-assisted deduction from
#1589 at 59fad89d3. Use [UV §§9–11](YMClayTerminalAllGroupUniformMarkedUV20261204.md)
including the original Haar score (11.1), marked derivative (11.2), site
reflection and path estimates, and [TG108 SV1–3](YMClayP408PerronFlux20261213.md).
Wilson DOI 10.1103/PhysRevD.10.2445, Osterwalder–Seiler DOI
10.1016/0003-4916(78)90039-8 and Lüscher DOI 10.1007/BF01614090 for
background. Site positivity here follows directly by conditioning on the
two fixed planes as in §9. Polynomial interpolation and heat convolution
are classical. The signed stencil, bounds and application below are internal.

## MC1. Remove the low Taylor coefficients before inverting curl

Use exactly the stationary cylinder of §9 for an admitted fixed group and
representation. Set g=β^(-1/2), M=floor(g^(-1/8)), T=M^(17/8),
L=ceil(M^(9/8)). Take M sufficiently large and spatial sides >1000 L.
Constants below can depend on fixed moment order, group and representation.
All box estimates allow any fixed multiple of M in the support for sufficiently
large M. No extension of the box to fixed physical radius is understood.
Use real components in the §10 orthonormal trace metric.

Let f be a deterministic two-form, bounded in ℓ¹, in such a box, annihilating
all polynomials of total degree <32 in the integer base coordinates separately
per orientation and colour. In §11.2 use this T and truncate h_T,k_T to
radius L around the common root. Then

    ‖Q_T f‖₁ ≤ C M^-2,     ‖h‖₁+‖k‖₁ ≤ C M^(17/16),
    ‖dh‖₁ ≤ C log(2M),    ‖dh−P f‖₂ ≤ C M^-2.                    (MC1)

Indeed each r-fold lattice difference of the heat kernel has ℓ¹ norm
≤ C_r (1+t)^(-r/2) by splitting into r equal convolution times and using
the one-step shift estimate of §11.2. Integrate for r=1,2. For Q_T f,
start at the lower box corner and expand translations in each axis by the
discrete Newton formula through degree 31. The order-32 remainder for n
steps is a sum of translates of the 32nd difference with nonnegative weights
of sum binom(n,32), by repeated telescoping. Expand axes successively,
leaving later shifts intact in each remainder. All surviving terms cost
at most C(M/√T)^32 by the difference bound, including higher total orders.
Truncation costs O(M^-N) in ℓ¹ for every fixed N. Indeed each coordinate
has exponential moment exp(2t(cosh u−1)), so at u=c L/T with small fixed c
the tail beyond L/2 is ≤ 2 exp(−c' L²/T) for t≤T. Bounded shifts and the
time integral preserve superpolynomial decay. Finally dh_T=(I−Q_T)P f
for the orthogonal exact projection P on the infinite lattice. Use
‖P Q_T f‖₂ ≤ ‖Q_T f‖₁ before embedding.

Write F for the rooted normalized curvature of §10, S for the positive
action in exp(−S), X=F(dh). The actual §11.1 estimates now yield in every
fixed Lp

    F(f)−X = O(M^-2),      g D_h S−X = O(M^-4),
    g D_h F(j)−〈dh,j〉 = O(M^-4)                                  (MC2)

for j supported within L+O(1) with ℓ¹ norm O(log(2M)). Indeed the first
error uses dF=O(g L⁴) against k plus MC1, with exponent
−8+4(9/8)+17/16=−39/16. The other two cost at most
C g L² M^(17/16) log(2M), exponent −75/16 before the logarithm.
Enlarge the path box by a constant factor for differences. All X have
bounded fixed moments by MC2 and the pointwise moment bound on F.
In particular testing the score against X gives
E X²=‖dh‖²+O(M^-4). Thus if ‖f‖₂=O(M^-2), then ‖F(f)‖_L²=O(M^-2).

## MC2. Reflection at the correct half shift

For one component at plaquette base x inside the box choose an active
axis i. For each of 32 site planes r=x_i+1,…,x_i+32 interpolate evaluation
at the point y with coordinates x except y_i=r−1/2. In axis i use nodes
r+jM+s, j=1,…,32, averaging the degree-31 Lagrange rule over
s=0,…,M−1. In other axes replace r by x_l and target x_l.
Take the tensor product of the averaged rules. This signed stencil b_r
has ℓ¹ norm O(1), ℓ² norm O(M^-2) by bounded rescaled weights on disjoint
intervals. Its positive-orientation reflection b'_r uses base 2r−1−z_i,
so both stencils reproduce the same polynomial evaluations. Consequently
F(b_r−b'_r) is O(M^-2) in L² by MC1–2.

First root on the plane, using positive-half paths for b_r. Site reflection
takes F(b_r) to −F(b'_r)+O_L²(g M²), by orientation and the §11.3
path comparison. Hence positivity gives
‖F(b_r)‖² ≤ C ‖F(b_r)‖ (M^-2+g M²). Apply to every colour. Changing to
the common box root transports the entire vector by one random isometry
plus O_L²(g M²) by the loop bound. This step uses the vector norm.
It never identifies random colour frames.

Finally interpolate evaluation at x_i from those 32 half-integers,
with fixed weights, combining b_r into b_x. Now δ_x−b_x annihilates
the required polynomials. Direct reflection of a rule targeting x_i
would miss by a full lattice step. We have proved for each component

    F_x = X_x + R_x,    X_x=F(dh_x),    ‖R_x‖_L² ≤ C M^-2,
    ‖dh_x−Pδ_x‖₂ ≤ C M^-2,    ‖R_x‖_Lp ≤ C_p.                     (MC3)

## MC3. Pay both mixed terms on the original law

For indices i,j now including colour and face, put B_ij=〈dh_i,dh_j〉,
A_ij=〈dh_i,δ_j−dh_j〉. Thus |A_ij|≤C M^-2 by projection orthogonality
and MC3. For any monomial W of degree at most three in X,R, actual
Haar integration by parts gives

    E X_i W = E ∂_i W + O(M^-4),    ∂_i X_j=B_ij,  ∂_i R_j=A_ij.

This is the product rule using MC2 also on δ_j−dh_j and bounded moments.
In particular E X_i² R_i² = B_ii E R_i² + 2 A_ii E X_i R_i + O(M^-4)
is O(M^-4). For the pure remainder a stronger estimate follows already
in MC2. For small ℓ² stencils there set u=‖X‖_6. Test the score against
X⁵ and use Hölder on the errors **before** discarding powers of u. Then

    u⁶ ≤ 5(‖dh‖²+C M^-4)u⁴+C M^-4 u⁵,

so u=O(M^-2), including u=0. Thus the reflected sum of the positive
mark Z=F(b_r) and its actual reflection ΘZ has L6 norm O(M^-2).
Apply site positivity to Z³. Expanding (ΘZ)³+Z³ and using Hölder gives

    ‖Z‖₆⁶ ≤ E Z³((ΘZ)³+Z³) ≤ 3 ‖Z‖₆⁵ ‖ΘZ+Z‖₆.

The same transport and interpolation therefore give ‖R_i‖₆=O(M^-2).
This avoids any higher-moment assumption on a discarded field.

Now Cov(X_i²,W)=E ∂_i² W+O(M^-4) for quadratic W by two integrations.
For W=X_j², X_j R_j, R_j² the leading terms are respectively
2 B_ij², 2 B_ij A_ij, 2 A_ij². The covariance between the two
remainders 2X R+R² costs O(M^-4) by Cauchy. Summing colours and using
the chord error O_L²(g²) of §11.4, for Y=βs on spatial faces we get

    |Cov(Y_p,Y_q) − (dim G/2) P_pq²| ≤ C (M^-2 |P_pq| + M^-4).     (MC4)

Here P_pq is one colour's signed free projection entry. The two cross
terms must be included even when testing only the same orientation.
In particular every space-time box of side M has covariance operator
bounded by C_G by absolute row sums, since Σ_q P_pq²≤1 and there are
O(M⁴) faces. For equal spatial position and temporal lag M, §10.5 gives
P_pq=O(M^-4) for the same magnetic face, hence covariance O(M^-4).
Positivity of temporal transfer extends this last upper bound to **all**
later lags. This is absolute microscopic control.

## MC4. Uniform return on growing momentum sets

Use centered unitary spatial Fourier marks at stride one with three
orientations and temporal transfer T_a. Put h_i as in SV1 and
R(k)=Π_i max(1,h_i/M). For the equal-time Gram C and lag-b Gram C_b,

    C(k) ≤ C_G R(k) I,    0 ≤ C_b(k) ≤ (C_G/M) R(k) I,   b≥M.      (MC5)

Here is the localization step. For a single orientation and any transverse
linear combination (including a temporal average), its axis covariance
c_m is nonnegative symmetric decreasing to the midpoint by TG108.
For each axis let l=min(M,ceil(h_i)), d=ceil(l/2). Its spectral sum
at k_i is bounded by C(h_i/l) times the variance of the normalized
length-l sum (normalization 1/√l). Indeed the latter variance dominates
Σ_{m=0}^{d−1} c_m by triangular weights. The two short ends cost at most
twice this sum. For nonzero frequency, summation by parts on the remaining
interval [d,n−d] costs at most 2 h_i c_d by total variation including the
two endpoints. At zero use n c_d instead. Use d c_d ≤ Σ_{m<d} c_m.
An empty interval has no cost. Since h_i/l≥1/2 this proves the assertion.
Apply one axis at a time, retaining normalized windows in previous axes.
The spatial proof works first at finite temporal period, then by the
stationary limit. The final box variance is bounded by MC4. For the second
bound use also a time sum of length M normalized by 1/√M. Each lag in
its variance dominates C_b by spectral monotonicity, yielding the factor M.
Take traces to include all cross orientations.

By [P.207](YMClayTerminalSignedPlaquetteSusceptibility20261207.md)
C≥c_G I. Thus for **arbitrary coherent combinations** supported where
R(k)≤M^(1−ε), 0<ε≤1, squared return at 2b≥2M is at most
C'_G M^(-ε) times the initial squared norm. For example all three
|sin(k_i/2)|≥M^(-5/4) suffice with ε=1/4. Even one zero coordinate is
allowed if the product condition holds. Independently MC4 and temporal
positivity give the same relative upper bound C_G N/M⁴ for combinations
of N distinct spatial faces anywhere, by Cauchy on the lag-2b Gram.
Hence near-unit return in this bare span needs Ω(M⁴) faces and cannot
be supported entirely in the stated momentum region.

## Scope and next calculation

A positive spatially constant covariance M^-4 exp(−a²|t|) added to
independent unit contact noise passes the box bound, the lag bound and
the absolute lower frame. It dominates the zero mode on volumes much
larger than M⁴ and survives fixed physical times. This is a test of the
bounds only. For k=a p the factor R can still be enormous. The estimates
do not iterate compressed returns, normalize a vanishing continuum mark,
or pass from stationary time to BC5's moving periodic witnesses.
MC5 below calculates the signed two-insertion response of the **block-averaged**
R_i R_j sector against a retained separator at distance >L. The single
box estimate permits coherent variance M^-4 there. A useful improvement
must charge its long-range part to actual innovations across scales,
including the moving marks. B2/L5 remains open.

[Proof map](diagrams/YMMatchedCurvature.dot) · [Finite controls](../../scripts/check_ym_matched_curvature.py) and
[scalar Lean source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean).

## MC5. Exterior response on the same cylinder

The derivative errors in MC2 are actually O(M^(-9/2)) since
75/16>9/2. Let Q be conditional expectation on all raw links outside
the radius 2L box, and write [Z]=Z−E Z. For any two interior indices
as above,

    ‖Q [F_i F_j] − Q [R_i R_j]‖₂ ≤ C M^(-9/2),
    ‖Q [R_i R_j]‖₂ ≤ C M^-4.                                      (MC6)

Indeed multiply the Haar equation by any exterior test of L² norm one.
Its derivative vanishes on every varied link. The remaining score error
times one interior mark is controlled in L² by L4 times L4, and the
derivative error directly in L². Thus Q(X_i X_j), Q(X_i R_j) and
Q(R_i X_j) equal B_ij, A_ij and A_ji respectively up to the first error.
Center before summing. Bounded cylinder tests suffice by density. The
last bound uses MC3 with the sixth moment improvement. These estimates
also hold for any fixed ℓ¹ budget of signed pairs, including a block mean.
For the centered energy average over M⁴ translates the exterior conditional
variance is therefore O(M^-8), compared to the O(M^-4) total variance
upper bound. No lower variance for this time average is inferred.
In particular two such local energies at distance >4L have covariance
O(M^-8): each is supported in the other's exterior, and one can project
both because the two interiors are conditionally independent given the
complement of their union (leave a link collar between them). Explicitly
condition on that complement. By the local Wilson specification the
conditional means are the same as conditioning separately on each full
exterior. This also follows first on cylinder tests by local Haar
resampling, then in stationary time. Consequently the N-face return
bound improves to C_G N/M⁸ at temporal lag ≥6L. The next unresolved
quantity is propagation of the centered quadratic residual between such
exteriors at successively larger separations. The MC4 toy law would fail
MC6's separated bound. Replacing its amplitude by M^-8 still defeats a
uniform relative conclusion on volumes much larger than M⁸.

## MC6. Spend the improved bound on coherent low modes

Take W=floor(M^(17/8)), spatial sides >1000 W. On any space-time
W-box the energy covariance operator has norm O(M^(1/2)). Indeed split
into disjoint M-boxes (allow shorter boundary pieces). Every pair block
has norm O(1) by MC4 and covariance Cauchy. For each block at most
O((L/M)⁴)=O(M^(1/2)) other blocks come within 6L in all coordinates.
Their union of matrix blocks costs that much by the row and column sum
test on block norms. Every other pair has entry bound O(M^-8) by MC5,
with the local path boxes chosen separately around each face. These cost
O(W⁴ M^-8)=O(M^(1/2)) by ordinary row sums. Use torus distances.

Repeat MC4's window argument now with W instead of M, including time.
For any nonzero combination f of centered spatial Y's supported in
momentum set K, P.207 yields

    ‖T_a^b f‖² / ‖f‖² ≤ C_G M^(-13/8) sup_{k in K} Π_i max(1,h_i/W),
    2b ≥ W.                                                        (MC7)

In particular all three |sin(k_i/2)|≥M^(-5/2) give O(M^(-1/2)).
There is no independence assumption on the spatial modes beyond exact
translation symmetry. This is a vanishing relative return after one
growing lattice interval for these inputs. The normalized output need
not be in their span. Neither this result nor the N/M⁸ bound controls
the late normalized fixed-smear words of [BC5](YMClayP408RetainedBridgeAmplification20261210.md).
A fixed physical Fourier mode can still carry the entire slow signal.

## IC reconciliation at 30143a8b7

[Concurrent TG109](YMClayP408InfraredConcentration20261213.md) uses
R≤β^(1/76). MC5 improves its per-site soft mass by spectral positivity.
At t=ceil(6L), the projection on energies ≤E of one centered Y has
squared norm ≤ C_G exp(atE) M^-8. Sum over three orientations and use
spatial Parseval. The zero momentum soft Gram thus costs at most
C_G exp(atE) V/M⁸ for V spatial sites, instead of order V/R² when
both exponents stay bounded. This does not eliminate the V factor.
MC7 independently covers the shrinking angular range with a subphysical
time of order W lattice steps. Here aW→0 on the same logarithmic calendar.
