# TG135 — recursive pressure estimate and a shorter signed heat interval

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 a7ff51567.
Use [SP2–7](YMClayP408CutPressure20261214.md), [HJ6](YMClayP408CutHeatJets20261214.md),
[IO8–10](YMClayP408InnovationOrbitScore20261214.md) and
[BC5](YMClayP408RetainedBridgeAmplification20261210.md). Wilson
[DOI 10.1103/PhysRevD.10.2445](https://doi.org/10.1103/PhysRevD.10.2445).
Free boxes, axial gauge and Gaussian comparison follow Chatterjee
[DOI 10.1016/j.jfa.2016.04.032](https://doi.org/10.1016/j.jfa.2016.04.032).
The recursive large-face payment, averaged root estimate and resulting cut bound
below are DASHI deductions. Retain SP's transfer, donor and JMD provenance.

Work throughout at SP's defining SU(2), rectangular periodic and logarithmic
calendar scope. Write B=log beta, L=floor(alpha (beta/B²)^(1/7)), epsilon=B/L.
Here alpha is a sufficiently small fixed constant. We prove SP2 at this larger L, uniformly for its arbitrary signed weights.
RP6–8 below reach q=beta^(2+1/7)/B^4 by posterior differentiation. This removes a growing
interval of the **total** heat integral, including the surviving mixed and
direct terms together. No sign of either term is required.

## RP1. Count the load of an axial tree

In an open four-box of side lengths comparable to l, choose a uniform root
among its vertices, walk in coordinate order from that root, allowing negative
steps. The union is a tree (the parent decrements the last displaced axis
toward the root). For an i-edge commute its final positive step back through
the later axes in decreasing order, cancelling a backtrack if needed. This
fills its loop by at most C l distinct squares. For nonnegative face data b,

    E_root sum_e sum_(P in fill(e)) b_P <= C l sum_P b_P.       (RP1)

Indeed for an i,j square, i<j, coordinates before j of the starting edge
are fixed by the square, the j coordinate has O(l) choices, and all after j
are free but the corresponding root coordinates must coincide with the
square. These last two factors cancel in expectation. An arbitrary fixed root
need not have this load bound.

Put X=beta d as in SP. Separate large faces X>K B² and let R be their total X.
For any configuration with R<=D l³ B² choose a root satisfying RP1 for the
large data. The chord logarithms in that gauge obey, by the product triangle
inequality and angle-deficit comparison,

    sqrt(beta) |a_e| <= C (l sqrt(K) B + u_e),
    u_e = sum_(large P in fill(e)) sqrt(X_P),
    max u_e² <= C l R,      sum u_e² <= C l² R.

Consequently beta² sum |a_e|^4 <= C (l^8 B^4 + l³ R²) <= C l^9 B^4.
Every chord lies in the small chart since l^4 B²/beta tends to zero uniformly
for l<=L. The norm of the error between the chordal face vector and Ca,
scaled by sqrt(beta), is at most C l^(9/2) B²/sqrt(beta) <= C l B,
by the local quadratic Taylor bound and bounded incidence. Constants can
depend on fixed K,D. All weight arrays below lie in [1/4,2].

## RP2. Open-box induction with no tilted moment hypothesis

Write I(W) for the normalized Haar integral of exp(-sum W_P X_P) on the
open box, G(W) for the log Gaussian integral of SP2 with the same weights
and constant Haar density at zero. Its value is independent of the spanning
tree. Linear tree changes between chord coordinates are integral with integral
inverse (subtract vertex differences along the new tree), hence unimodular
per colour. The curl quadratic form is unchanged. For the nonlinear integral
each fixed tree gauge leaves product Haar on chords by invariance. We sum
upper bounds over all possible roots, without asserting that selecting the
best root preserves probability.

Use top boxes of lengths L to 2L and bisect each side into floor and ceiling
halves down to bounded sizes. Take l=L/2^depth and stop when l<4. All lengths
are comparable to l. At depth d allow weights from 1/2-d tau to 3/2, where
tau=c/B with fixed c small enough that the minimum stays >=1/4 at every
depth. We claim

    log I(W) <= G(W) + A l³ B.                                  (RP2)

On R<=D l³ B² apply RP1. The squared norm inequality with loss 1/l in
the Gaussian quadratic coefficient costs at most C l³ B² in the exponent
if using only the coarse error C l B. To get the needed sharper cost, use
loss B/l instead when l>=2B. The cost is then C l³ B and the determinant
loss is O(l^4 B/l). Explicitly |x+y|² >= (1-r)|x|²-|y|²/r,
r=B/l. Haar density is bounded by its value at zero. The root count adds
O(log(2l)). For l<2B use r=1/2 and the original error squared
C l^9 B^4/beta=o(1), giving O(l^4)<=O(l³ B). This proves the good part
with a constant depending on D,K. At bounded bottom boxes simply use I<=1
and G>=-C l^4 B by the upper curl norm.

For the bad part sum over possible sets S of large faces. Extract
exp(-tau D l³ B²/2 - tau K B² |S|/2) and replace W by W'=W-tau 1_S.
Drop crossing plaquettes between the children and use the child bounds.
The following estimate has a constant independent of A,D,K:

    sum_children G_child(W') <= G(W) + C l³ B + C tau |S|.       (RP3)

Indeed join the child trees by a tree of crossing links and use that parent
gauge. In the parent Gaussian restrict the free crossing chords to balls of
radius beta^(-1/2), at log cost O(l³ B). Crossing curls cost O(l³) plus
C beta times the squared boundary chord norm. As in SP2 this positive
penalty has rank O(l³) and relative norm O(l^5) by the child axial filling
bound (choose axial child trees), hence log cost O(l³ log(2l)).
Finally each weight derivative of G has magnitude <=3/(2 W_P) by the
diagonal of the weighted curl range projection. This proves RP3.

The sixteen child errors sum to 2 A l³ B. The subset sum is <=
(1+exp(C tau-tau K B²/2))^(C l^4), bounded by two for K sufficiently
large. There is a constant-ordering issue: the good-part constant above
depends on D. To close the induction, **first** fix c,K, then choose A
large enough for the bottom and determinant costs, then D so cD/2 exceeds
2A+C+10. Finally shrink the top scale to

    L=floor(alpha (beta/B²)^(1/7)),   0<alpha<=1 fixed.          (RP4)

Indeed the Taylor cost in the good part divided by l³ B for l>=2B is at
most C(K,D) l^7 B²/beta <= C(K,D) alpha^7. Make it <=1. The small-box
o(1) is uniform for these fixed constants. With slack for adding good and
bad integrals this proves RP2. The constant factor in RP4 is understood
in the opening scale throughout. No rare-event estimate under a tilted
periodic Gibbs law has been assumed.

## RP3. Match the lower comparison and take the cut

Drop crossing faces between top boxes for the upper bound. For the lower
bound use exactly the crossing restriction and Gaussian boundary penalty
of SP2. Under each penalized Gaussian, beta times each component variance
of Ca is bounded by 4 by the projection formula and quadratic domination.
Thus with probability at least 1/2 per box both beta ||Ca||²<=C L^4
and max sqrt(beta)|(Ca)_P|<=C sqrt(B), by Markov and a Gaussian union
bound. Fixed axial filling gives max |a|<=C L sqrt(B/beta).
The scaled face Taylor error is <=C L^4 B/sqrt(beta), giving action
error <=C L³ B by multiplying by the sum of the two scaled norms.
The log Haar cost O(L^6 B/beta) also fits. Hence SP2 holds with RP4
and epsilon=B/L, with the same Gaussian second derivative bound.

SP3 now gives for any fixed bounded signs or weights on both slices a
centered sum tail at C n sqrt(epsilon) of at most 2 exp(-c n epsilon)
by taking s proportional to sqrt(epsilon) and the threshold constant
large. In SP5 retain the same clipping and good sets. For q=beta² Q,

    eta <= C Q (B sqrt(epsilon) + beta^(-1)),  Q=beta^(1/14)/B³.

This tends to zero as O(B^(-19/14)). The SP6 residuals stay exponentially
small since exp(C Q)=exp(o(beta)), and exceptional pair probabilities
still absorb this factor. The same row and triple estimates of SP5
(the section on the denominator) thus give, for both actual marks,

    N(t_new) <= C B^(-19/14) N(0) + superpolynomial absolute error,
    t_new = (log n - (2+1/14) B + 3 log B)/24.                  (RP5)

Along HJ6 late witnesses E_j=O(D_j) this pays the whole interval above
t_new at o(D_j), mesh first, with the original norm, pads, clock and
Wilson law. The gain in observation time is ((1/14-1/25) B-3 log B)/24,
positive only asymptotically. This does not accelerate physical time.
For finite meshes keep the better applicable bound. In particular using a
fixed positive fraction of log n as the gain would be invalid.

The [finite checks](../../scripts/check_ym_recursive_pressure.py) address
tree geometry, determinant comparison and scale algebra. They do not
integrate the continuous Wilson law.

## RP4. Pay observation-dependent directions before integrating

There is a stronger gain. For any real unit face vector w on the two cuts
and m=n epsilon, we claim on the original input law

    P(|w dot (X-E X)| > C B sqrt(m)) <= C exp(-c m/beta).        (RP6)

First consider the entries <=1/(2 sqrt(m)) in absolute value.
The SP3 centered log moment for these weights at argument sqrt(m)
or its negative is O(m). Indeed for any array u with max |u|<=1/2,
compare the log partition functions at tilt u and -u to the untilted
one by RP2–4. Convexity bounds the centered log moment above by their
second difference. The Gaussian second derivative along u is bounded
by C sum u_P²: write the trace as the squared Frobenius norm of the
compression of diag(u/W) to the weighted curl range, times 3/2.
Repeat one slice in time and divide by T as in SP3. Apply separately
to each slice with u=sqrt(m) times its small weights and use a union
bound. This gives the desired estimate even at threshold C sqrt(m).

The other entries occupy at most 4m positions. On them the contribution
from X<=K B is bounded by 2 K B sqrt(m) by Cauchy, and the centering
has cost O(sqrt(m)) by the [even-period all-set moment](YMClayTerminalAllGroupUniformMarkedUV20261204.md).
For the remaining tail, a single coordinate can be as large as 2 beta.
A bound on the sum alone would therefore **not** prove RP6 at rate m:
we use the rate stated above. With original probability at least
1-C exp(-c m/beta), the total X on faces exceeding K B is <=m/beta.
Indeed sum the all-set exponential estimate over subsets, extracting
exp(-c m/beta) and exp(-c K B |S|) from the two lower bounds on the sum.
Choose K large so n exp(-c K B)=o(m/beta). The squared tail norm is
then <=2m. This proves RP6.

Fix any observed y, also allowing arbitrary prefixes. The posterior
density relative to the original input law is bounded by exp(C n z^4)
by the CH7 single deletion ratio on every subgraph, multiplied over edges
and divided by the marginal. For q=n z^8<=n^theta with fixed theta<1,
n z^4=sqrt(n q)=o(m/beta). Apply RP6 for the deterministic direction
chosen **after fixing y**, then multiply the probability by this bound.
No union over directions, conditioning on the mark, or replacement of the
actual likelihood. Since ||X||<=C beta sqrt(n), this proves uniformly

    ||Cov(X | y)||_op <= C n epsilon B².                         (RP7)

This also holds for prefixes using all original face coordinates. The
center used to test the posterior variance can be the original mean.

## RP5. Control the net gradient including the mixed term

Write f=E[F|raw cuts] as in CH2. In the gauge-randomized observation
realization f is invariant, so grad f_t=Cov(f,grad log r_x(y)|y).
By CH7 and IO3 the score on each observed edge equals

    z^4 sum_(completed squares through e) chi(x_P) D_e chi(y_P)
       + O(z^5).

Indeed differentiate the deletion ratio with respect to that edge.
The deleted factors are independent of it. The one-edge differentiated
heat remainder has the same large-time order, including O(z^(8/3))
after degree one by the polynomial derivative bound in Peter–Weyl.
The displayed incidence matrix has uniformly bounded operator norm
by bounded row and column sums. Since chi(x_P)=2-2 X_P/beta, RP7
bounds the conditional variance of the score in **every** unit direction
by C(q epsilon B²/beta² + n z^10). The remainder uses its full squared
norm. Test in the direction of the actual gradient and apply conditional
Cauchy with Var(f|y), then average. This yields

    J_F(t) <= C (q epsilon B²/beta² + n z^10) (N_F(0)-N_F(t)).    (RP8)

The same proof applies to partial predictions with their own N and J.
In particular the net gradient is controlled before resolving the
order-dependent positive and negative parts of CJ4. No claim on their
individual absolute sums follows.

Take q_star=beta^(2+1/7)/B^4 and t_star=(log n-log q_star)/24.
Integrate RP8 from t_star to infinity by CH2: q and n z^10 decay
at rates 24 and 30, respectively. The first coefficient starts at
O(B^(-5/7)), the second at n^(-1/4) q_star^(5/4). Hence

    N_F(t_star) <= C B^(-5/7) N_F(0),
    E_j-delta D_j = 2 int_[t_low,t_star] (J_U-delta J_V) dt + o(D_j).

This strengthens RP5 without mark caps at the upper end. It also
excludes any fixed relative loss carried above this threshold even
for a diffuse direction selected by the posterior. The lower end
still uses HJ6's hypotheses. Next estimate the signed mark–face
covariance vector itself below t_star, where a large eigenvalue of
the face covariance need not be occupied by either mark. In particular
a bound on the conditional variance of the raw mark in place of f
would lose the required normalization. The common BC5 margin remains
open. No kernel replay, independent acceptance or Clay promotion.

## RP6. Evaluate the signed term below the new cutoff

Continue to q_0=n^theta, 0<theta<1/5, t_0=log(n/q_0)/24.
Let c_P(y)=Cov(f,X_P|y). The leading gradient in RP5 is
A=-2 z^4 sum_P c_P grad chi_P(y)/beta. Its residual has squared
L² norm <=C n z^10 N(0). Integrated from t_0 to infinity that is
o(N(0)), since n z^10 at t_0 is n^((5 theta-1)/4). By Cauchy against
the **full** gradient, whose integrated square is N(0)/2, replacing
J by E|A|² costs o(N(0)) in integrated absolute error.

In this square only incident pairs P,Q occur, O(n) of them. For each
pair delete the observation of all edges in their union, calling the
remaining observations R. Conditional on x,R the deleted edges have
joint density 1+O(z^4) relative to product Haar by boundedly many
CH7 deletions. The same holds conditional on R. Therefore uniformly
in the deleted values,

    |c_P(y)-Cov(f,X_P|R)| <= C beta z^4 E[|f| | R].

Indeed the posterior Radon–Nikodym ratio changes by 1+O(z^4);
expand the covariance and use X_P<=2 beta. Either coefficient is
bounded by C beta E[|f| | R]. Freeze both at R, integrate the gradient
pairing against Haar and restore the coefficients afterward. Each
of these three errors costs <=C z^12 N(0) per pair including the
prefactor. Under Haar distinct square characters are orthogonal by
a private edge, and each has unit norm and eigenvalue 12 for minus
the product Laplacian. Integration by parts thus gives 12 times the
Kronecker delta. Since n z^12=o(1) at t_0, the integrated errors vanish.
Using RP8 above t_star gives the actual paired formula

    E_j-delta D_j = 2 int_[t_low,t_0] (J_U-delta J_V) dt
      + 96/beta² int_[t_0,t_star] z^8 E sum_P
         [ Cov(f_U,X_P|Y)² - delta Cov(f_V,X_P|Y)² ] dt + o(D_j).   (RP9)

For complex marks take modulus squares. The posterior, faces and
observations are shared. The coefficient 96 uses the unit quaternion
metric and unnormalized defining character. Replacing f by F **inside
the covariance** is exact by the raw-cut tower, though using the raw
mark variance for the error estimates would be unsafe. This removes
the observed character Gram from the entire intermediate segment
without imposing independence of the marks and measured edges.
The signed conditional face pairing itself and the lower integral
remain. Next compute the mixed temporal-neighbour response of that
pairing with the physical pads fixed, retaining the denominator's
conditional mean subtraction. A positive bound on either individual
square does not compare the two sectors.
