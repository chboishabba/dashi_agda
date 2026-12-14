# Strong restoration: exact axial/angular conditional score transport

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 24198a93090d21c2ffee6336a0673c682f25acbd.
Use the authoritative completion cut, BA91–94 and BA66, TG40–42
(in YMClayP408RetainedBridgeAmplification20261210.md), TG95,
TG177 OS1–5, RC1–3 and the all-set original moment owner. Original
Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI
10.1007/BF01614090; classical one-dimensional Stein kernel
(integration by parts of the centered tail), sphere rotations,
Haar conditional expectation and gamma asymptotics. New DASHI
application: bounded explicit conditional transport of the actual
strong-path spatial score including staple misalignment, with
annealed mobility and deterministic vacuum subtraction on the
same original retained score. Retain Bałaban, JMD, reviewer,
meta-introspector and donor provenance under SourceAttributionPolicy.
No new compulsory criterion; no physical margin proved.

## STS1. Literal strong-path conditional law

Use defining SU(2) unit quaternions q on S^3. In the original
anisotropic periodic law mu_s proportional to exp(s A) mu_0,
temporal coupling beta, spatial coupling s in [beta/2,beta],
A is the complete sum of spatial normalized real traces.
Let C be any deterministic nonincident inventory of spatial
links (no original plaquette contains two, e.g. a subset of
one original colour on an admitted even calendar). Let Q be
the complete raw complement of C. All actual temporal links
and the periodic closing condition remain. At fixed Q each
selected q_e has its original independent conditional density
proportional to exp(r_e dot q_e) dH(q_e), where

    w_e=sum of four oriented spatial unit staples,
    u_e=sum of two oriented temporal unit staples,
    r_e=s w_e+beta u_e, t_e=|r_e|, n_e=r_e/t_e if t_e>0.

Orientation/inversion are taken in the actual link frame so
the trace pairing is the Euclidean quaternion dot product.
The spatial score splits exactly as
A=A_notC+sum_(e in C) w_e dot q_e.
There is no independence of Q, no alteration of its actual
marginal, and no restriction of the full compact fibre.

For one link put x=n dot q, q=x n+sqrt(1-x²) omega, omega
uniform on S² in n-perp. Let

    p_t(x) proportional to exp(t x) sqrt(1-x²),
    m(t)=E_t x, w_parallel=w dot n, w_perp=w-w_parallel n.

Thus the centered conditional score is w_parallel(x-m)
+ w_perp dot q. At t=0 choose the full Haar transport below
directly. These are the two actual sectors in TG40–42; the
adverse angular sector is not declared to have a good sign.

## STS2. Exact bounded radial and angular score transport

Define the ordinary positive axial Stein kernel

    tau_t(x) = [int_x^1 (y-m(t)) p_t(y) dy]/p_t(x)
             = [int_-1^x (m(t)-y) p_t(y) dy]/p_t(x),
    h_t(x)=tau_t(x)/(1-x²).

The centered tail is nonnegative (use its upper form for
x>=m and lower form otherwise). For smooth scalar F on the
sphere, integrating in x at fixed omega, with zero boundary
flux, gives

    Cov_t(x,F)=E_t[h_t(x) grad x dot grad F].

Indeed grad x=n-xq, and differentiation along the meridian
at fixed omega equals grad x dot grad F/(1-x²). Derivatives
are in the round unit quaternion metric.

A global bound valid at all t>=0 is

    0 <= h_t(x) <= 2/3.                               (STS1)

To prove it put D(x)=(2/3)(1-x²)p_t(x)
-int_-1^x (m-y)p_t(y)dy. D vanishes at both endpoints;
D'/p_t=(2t/3)(1-x²)-x-m is concave, positive at -1
and negative at 1. It changes sign once, so D>=0.
For t=0 the kernel is exactly h=1/3. Endpoint values
may be defined by the one-sided limits; Haar-null poles
are irrelevant.

For t>=1 define the angular field

    V_perp(q) = [x w_perp-(w_perp dot q)n]/t.

It is tangent, is a constant skew-matrix rotation field
on the ambient sphere divided by t, and has zero Haar
divergence. Its derivative of x is -(w_perp dot q)/t.
Haar integration by parts in the actual tilted law yields
E_t[V_perp dot grad F]=E_t[(w_perp dot q)F].
For 0<t<1 use instead the exact S² angular field

    V_perp=(1-x²)(w_perp-(w_perp dot omega)omega)/2,

since the spherical first-harmonic eigenvalue on S² is 2.
This field is tangent to the fixed-x sphere, and the same
identity follows by the S² integration by parts. It is
bounded by |w_perp|/2, and can be set zero at the poles.
At t=0 simply take V=grad(w dot q)/3, the S³ Haar
first-harmonic identity.

For t>0 use the actual total conditional transport

    V_e=w_parallel h_t(x) grad x+V_perp.

For every smooth F, with other coordinates retained,

    Cov_s(w_e dot q_e,F | Q)
       = E_s[V_e dot grad_e F | Q].                 (STS2)

The equation follows first integrating one link with all
other selected variables fixed, then using the conditional
product law. It is the full centered score, no linear-mark
or favourable-sign hypothesis. This is a tangent field on
the compact conditional sphere; not a physical time
generator or a change to a new ensemble.

## STS3. Strong-path annealed mobility at the actual Wilson scale

For t>=1 the variable z=t(1-x) has density proportional to
exp(-z) sqrt(z) sqrt(1-z/(2t)) on [0,2t]. The normalizer
is bounded below by an absolute positive constant (use
0<=z<=1), and every fixed z moment is uniformly bounded.
Consequently

    1-m=O(t^-1), E[(1-x²)^(p/2)]=O_p(t^-p/2),
    P(x<0)<=C(1+t)^(3/2) exp(-t).

A useful stronger pointwise bound is h_t(x)<=C/t for
0<=x<1. If 1-x<=1/t, use the upper tail definition with
y-m<=1-m, p_t(y)/p_t(x)<=exp(t(1-x)) for y>=x>=0.
It gives tau_t<=C(1-x)/t. Otherwise use the lower tail,
put d=x-y>=0 and bound m-y<=1-y=(1-x)+d. Since
sqrt(1-y²)/sqrt(1-x²)<=1+sqrt(2d/(1-x²)), integrate
against exp(-t d) over d>=0. The assumption
t(1-x)>=1 gives tau_t<=C(1-x)/t again. Divide by
1-x². The exponentially small negative axial half is
paid with (STS1). It follows that

    ||h_t(x) grad x||_(Lp(p_t)) <= C_p t^(-3/2).

In fact t³ E|h_t grad x|² tends to 3/4: at fixed z>0
the scaled density converges to Gamma(3/2,1), its
centered tail Stein kernel converges to z, and t h_t
converges to 1/2. This follows by dominated convergence
of the tail integrals at fixed z using their common
normalization. On x>=0 the preceding pointwise bound
dominates the scaled square by C z, with uniformly
exponential gamma tails; x<0 costs O(t^(9/2)e^-t).
Thus the radial mobility scale is sharp, not an
artifact of bounding the conditional transport.

Return to the actual strong path. Put B=4s+2beta and
L_e=B-r_e dot q_e, the sum of the six original weighted
incident deficits. All-set moments on the actual BA93
strong-path law bound ||L_e||_p by C_(G,p), and its
exponential moment uniformly (fixed six plaquettes).
Since B-t_e<=L_e, the event t_e<beta forces L_e>=3beta.
Its probability is exponentially small in beta, not
asserted superpolynomial in a. On t_e>=beta,
each oriented staple v satisfies
||v-q_e||_(2p)=O_p(beta^-1/2) by its literal incident
deficit; for the complete sum,
|n_e-q_e|<=2|r_e-B q_e|/B. Therefore on the admitted
strong path ||w_perp 1_(t_e>=beta)||_p<=C_p beta^-1/2.
With |V_perp|<=|w_perp|/t and the radial estimate,
using the global bounded fields on t_e<beta,

    ||V_e||_(Lp(mu_s)) <= C_p beta^(-3/2),
    beta/2<=s<=beta.                                (STS3)

All constants are independent of volume, e and this
interval; defining SU(2) only. At t_e small no inverse
t_e or regularity restriction was used. This is an
annealed local estimate, not a pointwise worst-boundary
smallness claim. The fixed finite moment order constants
are not uniform in p.

Also the exact axial/angular conditional variance is

 Var_s(w_e dot q_e|Q)=w_parallel² Var_t(x)
                      + (m(t)/t)|w_perp|²

with the Haar limit 1/4 at zero; the transverse variance
identity follows by integrating the derivative of
(1-x²)p_t(x). The same bounds give
||Var_s(w_e dot q_e|Q)||_p<=C_p beta^-2. For deterministic
coefficients k_e the conditional product law yields

 ||Var_s(sum_e k_e w_e dot q_e|Q)||_p
                         <= C_p beta^-2 ||k||_2².    (STS4)

This is an actual local-color score budget independent
of the support count in coefficient norm, but the norm
of the complete restoration score can be extensive.
No conversion to the physical reflected denominator D_j.

## STS4. Exact strong-path retained score and vacuum subtraction

From the same rescaled axial density,
m(t)=1-3/(2t)+O(t^-2) for t>=1. To see the remainder,
compare its first moment with Gamma(3/2,1) using
|sqrt(1-z/(2t))-1|<=z/(2t) for z<=2t; the omitted gamma
tail is O(t^-1) at each fixed moment, and the normalizer
has a uniform lower bound. Thus the first z moment differs
from 3/2 by O(1/t).

The actual conditional mean of the full spatial score is

 A_Q=E_s[A|Q]=A_notC+sum_e (w_e dot n_e) m(t_e).

On t_e>=beta the exact identity
4-w_e dot n_e=(1/2)sum_(four spatial staples v)|v-n_e|²
and the estimates of STS3 give its Lp norm O(beta^-1).
Also |B-t_e|<=L_e. Hence
||(w_e dot n_e)/t_e-4/B||_p on this good event is
O(beta^-2). Define, including bad fibres,

 R_e=(w_e dot n_e)(m(t_e)-1)+6/B,

with an arbitrary unit n_e if t_e=0 (m(0)=0); keep
the same n_e in every term below. The bounded definition
on the bad event and its probability give

 A_Q=A_notC+sum_e w_e dot n_e -6|C|/B+sum_e R_e,
 ||R_e||_p<=C_p beta^-2.                            (STS5)

This is an exact identity with a local remainder bound,
not a Taylor substitution in the actual full law.
The deterministic term -6|C|/B cancels exactly in
the centered retained spatial score. Equivalently the
remaining classical score is a constant minus the sum of
the untouched spatial plaquette deficits and the
nonnegative spatial staple alignment deficits
4-w_e dot n_e. Their *signed covariance* with the
actual marked test is not fixed by nonnegativity.
The full sum of R_e cannot be estimated relative to
D_j merely from its per-link Lp bound.

## STS5. Consume directly in the original signed outer restoration

For fixed literal gauge-invariant separated marks F,G
whose original dependency sets meet disjoint selected
links of C, their conditional covariance given Q vanishes
exactly by product conditioning. Set f=E_s[F|Q],
g=E_s[G|Q]. Conditional differentiation gives

 dot f = sum_(e in C intersect supp F)
             E_s[V_e dot grad_e F |Q],

and likewise dot g. All terms of the complete original
spatial score outside the respective mark dependency
cancel in this conditional derivative. For smooth bounded
marks with explicit calibrated coefficients, this is an
identity at finite cutoff, not a uniform derivative estimate
for all renormalized smeared marks. The actual centered
conditional covariance derivative is

 d_s Cov_s(F,G)
   = E_s[(f-E_s f)(g-E_s g)(A_Q-E_s A_Q)]
      + Cov_s(dot f,g) + Cov_s(f,dot g).             (STS6)

Use STS5 in the first term and STS2 in the other two,
before summing the literal signed periodic placements.
The same exact normalized formula applies to every
admitted such placement (use real/imaginary parts and
the literal adjoint). No independent normalizations.
If marks share selected links, retain the actual
conditional covariance and its derivative instead.
If selecting a colour that touches the two boundary pins
or altering BA93's grid, verify the literal dependencies;
no arbitrary new collar factorization assumed.

The direct bound on a moving mean, for conjugate finite
p,q and a fixed selected support, is
||dot f||_1 <= C_p beta^-3/2 sum_e ||grad_e F||_q.
For any common fibre test F, Cauchy also gives
|dot f|² <= Var(F|Q) Var(sum_(e in supp F) w_e dot q_e|Q);
the latter has the STS4 coefficient-norm envelope.
These are local conditional payments. Neither the raw
gradient sum nor conditional variance is automatically
controlled relative to the physical D_j.

The selected L5 problem is unchanged: the complete
strong interacting retained signed covariance of the
classical alignment/untouched defects and the remainder
sum, together with the actual moving marks, must yield
E_j>=delta_G D_j-o(D_j), or a sufficient direct P.408
alternative. STS6 removes an explicit deterministic
vacuum term and represents the local angular response
without an assumed sign; it does not establish strict
collective attenuation or group coverage. No new
mandatory gate. AS1–7, BA94 and TG143 remain intact.
Both Clay flags false; no CI, master mutation,
independent acceptance or full continuous Wilson integral.

## STS6. Verification

Available JS runtime: scripts/check_ym_strong_spatial_score_transport.js,
2560 exact integer stereographic S³ tangent/rotation checks
and 7980 numerical conditional radial quadrature checks
(t=0,0.25,1,...,512; 32768 midpoint samples per t).
Maximum reported integrated identity residual 2.88e-10;
these are floating diagnostics, not certified enclosures.
Scaled radial mobility t³ E|h_t grad x|² at t=512 is
approximately 0.7507317, consistent with the analytical
limit 3/4. Executed blob afa6a13d495773617533e40ac4035bf5fd04f599,
fetched byte-identical. Initial numerical attempt hit
underflow/zero density at extreme t; final checker skips
zero-weight underflow samples and avoids 0/0, reporting
finite diagnostics only, not uniform numerical certification.
No Lean/Agda kernel replay; scalar formal source only.
