# TG184 — exact winding-coordinate / nonconstant-mode interaction on the periodic Wilson law

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589
2032967d58b84e42c8d5b4cc4f2fe8c1be511c17.
Reuse [TG183 CT1–5](YMClayP408CompactToron20261214.md),
[TG182](YMClayP408NeutralOpenPatch20261214.md),
[TG181](YMClayP408MagneticBlockSaturation20261214.md),
[TG177 OS1–4](YMClayP408OuterShellResummation20261214.md),
[TG143 TB2–3](YMClayP408TerminalBandCut20261214.md) and original
BA93–94/P.408. Wilson, Confinement of quarks, DOI 10.1103/PhysRevD.10.2445;
Lüscher, Some analytic results concerning the mass spectrum of Yang-Mills
gauge theories on a torus, Nucl. Phys. B219 (1983) 233–261 (TG183 provenance).
Standard maximal-tree Haar gauge fixing, quaternion multiplication, Ising
cycle expansion and log-partition differentiation. New DASHI synthesis:
exact conditional winding-coordinate ring, its induced radial Hessian and
conditional flat-exterior negative control. Not a physical mass-gap proof.
Preserve JMD/donor/reviewer and SourceAttributionPolicy scopes.

## WC1. Actual Haar factorization, not a homogeneous restriction

Work on the original finite periodic SU(2) spatial-time rectangle, all
extents >=2 and temporal extent N>=3. Choose a direction i and its seam
of positively oriented spatial links crossing from the last coordinate
to zero. At each slice choose a spatial spanning tree avoiding this seam
and including the non-seam path completing a designated straight winding
cycle. This is possible: the seam-deleted spatial graph is connected,
and the specified straight path is acyclic. Based tree gauge leaves
product Haar on remaining spatial links and all temporal links: sequential
tree Haar changes followed by left/right translations on every other
link preserve product Haar. Retain independent residual conjugations at
the slice roots; do not set temporal links to identity.

For every seam link e at slice t write U_e=g_t R_e, where g_t is the
designated seam link and R_anchor=I. The anchor is a representative of
the based straight winding holonomy (up to orientation). Conditional
on g_t, translating the other seam links preserves Haar. Thus the exact
Wilson integral is over independent Haar dg_t and the remaining tree
coordinates Y, with precisely the original action. Y includes all other
seam differences, transverse holonomies, nonconstant and temporal links.
The construction can be repeated directionwise, retaining the other
directions in Y; no independent three-direction factorization is claimed.

## WC2. Exact conditional magnetic and temporal coupling

Orient a touched plaquette with seam direction first (cyclic trace and
inversion leave the Wilson scalar unchanged). A spatial face has trace
scalar Re(g_t A g_t^-1 B); a temporal face has
Re(g_t A g_(t+1)^-1 B), with A=R_e V R_f^-1, B=W^-1 from its
literal two other links V,W. Untouched plaquettes are independent of g.

For unit quaternions define the real matrix
M(A,B)_(ab)=<e_a A, B^-1 e_b> for the standard R^4 basis.
Then Re(g A h^-1 B)=g^T M(A,B) h and M is orthogonal.
For spatial faces only sym M contributes; its trace is 4 A_0 B_0.
Equivalently Re(g A g^-1 B)=A_0 B_0-(Ad_g A_vec) dot B_vec.
The entire nonconstant spatial interaction appears through these actual
Y-dependent matrices, not a quadratic approximation to link angles.

Consequently the conditional law of g given Y is exactly

  proportional to prod_t dg_t exp(sum_t g_t^T S_t(Y) g_t
                                  + sum_t g_t^T J_t(Y) g_(t+1)),

with S_t the sum of spatial beta_s sym M, J_t the sum of temporal
beta M, and untouched action canceled only in this conditional
normalization. All plaquettes have been accounted for. This holds at
each restoration parameter s (spatial coefficient s, temporal beta),
including isotropy. No sign, rank, ferromagnetic alignment or uniform
lower coercivity of the matrix sums is asserted. In particular triangle
bounds are upper bounds only.

## WC3. Exact conditional center sign integration

Choose measurable representatives x_t of [g_t] in RP^3 and write
g_t=sigma_t x_t, sigma_t in {+1,-1}. Onsite terms are unchanged;
let j_t=x_t^T J_t x_(t+1). The normalized independent sign sum is

  2^-N sum_sigma exp(sum_t j_t sigma_t sigma_(t+1))
   = prod_t cosh(j_t) (1+prod_t tanh(j_t)).

Proof expand each factor cosh(j_t)(1+sigma_t sigma_(t+1)tanh(j_t));
only the empty and full edge sets have even incidence on the cycle.
The expression is positive for finite couplings and independent of
the representative signs. For a contractible spatial slice Wilson word
the number of crossings of this cut is even mod 2, hence each such word
is even in g_t and can be included unchanged in this conditional sign
sum (not arbitrary temporally extended marks). This is not TG183's
thermal flux-character decomposition; both identities are exact at
their respective scopes. The full-cycle factor cannot be dropped.
If at least m seams obey |j_t|<=J0, its deviation from one is at most
tanh(J0)^m; no such good-seam inventory on the actual law is proved.

## WC4. Integrate Y on the original law: exact renormalized radial response

Let S_s(g,Y) be the full original Wilson deficit action in WC1 coordinates,
including untouched faces; define
I_s(g)=int exp(-S_s(g,Y)) dY and U_s(g)=-log I_s(g).
No replacement of the induced Y law by independent conditional
blocks or Gaussian fluctuations. Finite compact smooth integration
justifies differentiation along smooth coordinate curves. For commuting
derivatives in distinct slices (or ordinary chart partials),

  D_t U_s = E[D_t S_s | g],
  D_u D_t U_s = E[D_u D_t S_s | g]
                 - Cov(D_t S_s,D_u S_s | g).           (WC4)

This is the exact log-partition Hessian, including the sign of the
nonconstant-mode reaction. For distinct nonadjacent slices,
D_u D_t S_s=0 by WC2, so the entire induced mixed derivative is the
NEGATIVE connected conditional torque covariance. In particular a bare
nearest-neighbor conditional ring does not imply a nearest-neighbor
effective radial action.

Independent residual conjugations h_t at tree roots send
g_t -> h_t g_t h_t^-1, R_e -> h_t R_e h_t^-1, spatial remaining links
by conjugation, temporal links by h_t V h_(t+1)^-1. They preserve Haar
and all plaquettes. Hence U_s(g) is separately a class function of
each g_t. For any conjugacy-orbit curve g(tau) the derivative and
second derivative of U_s vanish; along that curve the full conditional
mean action second derivative equals the conditional score variance.
This cancels the angular gauge response exactly, not the radial one.

Write g_t=cos(theta_t)+n_t sin(theta_t), theta_t in [0,pi].
The actual radial marginal is proportional to
exp(-U_s(theta)) prod_t sin^2(theta_t) dtheta_t. On interior charts
the radial negative log density V_s=U_s-2 sum log sin(theta_t) has
Hessian WC4 plus the diagonal Haar term 2 csc^2(theta_t). Mixed
radial derivatives remain precisely WC4. Global center flips
theta_t -> pi-theta_t for all t leave U_s invariant. No uniform
positive radial Hessian relative to the physical clock follows.

For a literal fixed raw mark F its conditional predictor f_s(g)
satisfies D_t f_s=E[D_t F|g]-Cov(F,D_t S_s|g).
For restoration A=-partial_s S_s, partial_s U_s=-E[A|g] and
partial_s f_s=Cov(F,A|g) when F has no explicit s-dependence.
The original connected mark covariance is
E[Cov(F,G|g)]+Cov(f_s,g_s), with g_s here denoting the predictor of G.
Apply every original signed placement coefficient to BOTH terms;
each is on the original normalized law. This is the connection to
TG177's moving-mark/outer cumulant identity, not a replacement of
its admitted common retained filtration. To use WC4 as a physical
producer still requires a same-witness estimate of the full signed
radial/remaining-link interaction, including conditional mark
covariances and all nonconstant-mode returns. Neither the sign of
a scalar torque covariance nor its rooted summability is asserted.

## WC5. Exact conditional soft control, not a physical counterexample

For the particular flat Y with every remaining link identity,
S_t is a scalar matrix and J_t=J I_4, J=beta times the transverse
seam area in lattice sites. This is an admissible conditional
configuration, not a positive-measure ensemble or uniform estimate.
The conditional g ring is the S^3 rotor transfer with kernel
exp(J g dot h). Normalizing its constant eigenvalue, the traceless
quadratic class function F(g)=4 g_0^2-1 has eigenvalue ratio
r_2=(4 E_J z^2-1)/3, where z=g dot h has density proportional to
exp(J z) sqrt(1-z^2) on [-1,1]. Rotation invariance of the conditional
second moment gives this formula by evaluation at g=I.
Under scaling v=J(1-z), normalized density converges to
v^(1/2) exp(-v), and polynomial moments converge by domination.
Thus E_J(1-z^2)=3/J+o(1/J), r_2=1-4/J+o(1/J).
At fixed nonzero transverse physical area and cell b a->tau,
b/J->0 along weak coupling beta->infinity, so r_2^b->1.
The mode is even under center and residual conjugation.
It is not a contractible plaquette excitation: on this flat Y all
spatial contractible marks are constant. No assertion of positive
spectral weight or a gapless physical Wilson theory. The example
rules out obtaining the requested common physical rate merely from
a uniform-in-Y conditional winding-ring gap. An annealed marked
estimate on the actual exterior law is essential.

## WC6. BIDI status and verification

Forward: original periodic Wilson measure -> exact winding and
nonconstant coordinates -> conditional ring and exact induced radial
torque/mark response. Shared: control actual signed conditional
and induced covariance terms on the same calibrated P.408 witness.
Backward: TG177 OS4 / TG143 TB3 common physical band floor or the
existing direct P.408 bound. WC1–4 are finite-cutoff identities and
WC5 an analytic conditional control, not a new mandatory route.
No uniform bound on the renormalized torque covariance, coupled
physical neutral propagation or common q_G<1 is established.
No new group coverage. OG5/all 60 rows and both false Clay flags
retained; A0/C1/G1, conditional B1/B3, H/V scopes unchanged.

Exact finite integer/quaternion checks executed in the available
JavaScript runtime, not on the user's workstation, with no CI:
27,591 assertions PASS, checker
[check_ym_tg184.js](../../scripts/check_ym_tg184.js), corrected
deterministic sample coverage blob 2b035d105527433ac74a361b0d321fb28d1a42a3.
Checks cover matrix identity and trace, literal plaquette incidence on
2x2x2x3 periodic geometry, residual gauge covariance, exact center
sign polynomial and log-partition Hessian algebra. Finite checks
do not verify compact integration, the analytic asymptotic, a
physical estimate or formal kernels. No Agda/Lean kernel, independent
acceptance, CI or master mutation.
