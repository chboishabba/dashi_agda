# Strong fixed-direction collective response — classical score absorption and signed obstruction

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 3d21e1be34a0950b79b0a99de8121936a8e232a3.
This is an actual-source continuation of
[CS1–6](YMClayP408CoherentStapleShape20261215.md) and
[STS1–6](YMClayP408StrongSpatialScoreTransport20261215.md),
using [BA93–94](YMClayP408ContinuousBlockWeld20261211.md),
[TG39–42](YMClayP408RetainedBridgeAmplification20261210.md),
[TG177](YMClayP408OuterShellResummation20261214.md),
[TG143](YMClayP408TerminalBandCut20261214.md) and the
[generated staple action](YMClayTerminalGeneratedStapleResponse20261207.md).
Keep the [authoritative selected cut](../roadmaps/YMClayP408CurrentCompletionCut20261215.md).
Source attribution: Kenneth G. Wilson, Confinement of quarks,
Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445;
Martin Lüscher, Construction of a selfadjoint, strictly positive
transfer matrix for Euclidean lattice gauge theories,
DOI 10.1007/BF01614090; Vairinhos/de Forcrand,
Lattice gauge theory without link variables,
DOI 10.1007/JHEP12(2014)038, for exact link integration;
ordinary Taylor calculus and Hilbert-space orthogonal projection.
Original Bałaban, JMD, reviewer, meta-introspector and donor
provenance remains with the existing owners. New DASHI deductions:
actual coherent generated-score absorption and failure of a
universal signed covariance domination on the actual Wilson
marginal. No physical gap or external theorem adoption claimed.

## CA1. The exact classical action and its two directional scores

Use STS's defining SU(2) strong path beta/2<=s<=beta, beta>=1.
Condition on the literal complete complement Q of a deterministic
nonincident spatial-link inventory C. All original weights and
periodic closure stay in the law. For each e in C use the actual
four spatial and two temporal staples w,u and r=s w+beta u,
t=|r|, B=4s+2beta, n=r/t where t>0. Set

    d=B-t, d_s=4-w dot n, d_t=2-u dot n.

The notation d_t here denotes the temporal-coupling partial
derivative of d (not derivative with respect to the norm t).
At t=0 use one common unit n for the algebraic split; the
norm derivative is only asserted where t>0. Each term d_s,d_t
is a sum of half squared chords to the same n. Hence exactly

    d=s d_s+beta d_t,  d_s>=0, d_t>=0,
    0<=d_s<=d/s,  0<=d_t<=d/beta.                 (CA1)

This is a deterministic energy-relative budget, including rough
arrays with the stated convention. The exact normalized Haar
one-link integral is Z(t), m(t)=d log Z(t)/dt. The vacuum-subtracted
generated action is F(B,t)=log Z(B)-log Z(t). On t>0,

    partial_s F=4m(B)-(4-d_s)m(t)
               =m(t)d_s+4[m(B)-m(t)] >=0.          (CA2)

Here m(t)>=0 and m is strictly increasing (m'=Var_t(x)>0 at
each finite t); the inequality includes t=0 by continuity of
the actual generated action. It is a pointwise score sign,
not a covariance sign.

On the constant-B shape direction X of CS2,

    Xt=4d/B-d_s,  Xd=-Xt,
    X log Z(t)=m(t) Xt.                           (CA3)

Thus the directional quantum term is not a separate leading
geometric force: it is an exact scalar multiplier of the same
classical shape derivative, on the same frozen complement.
The common scale direction and both moving marks are still
retained. No temporal or spatial clock is changed.

## CA2. One coherent classical action derivative; controlled local residual

Write M=m(B), M'=m'(B). Define

    J(B,t)=M d-F(B,t)
          =int_t^B [m(B)-m(v)] dv >=0.

This is exact globally, including t=0. Consequently the actual
retained action up to deterministic scalars equals

    s U + beta U_temporal + M sum_e d_e - sum_e J_e,

where U and U_temporal are the complete untouched spatial and
temporal deficits, respectively. No new Gibbs law is substituted.
The positive local J_e does not imply a small global likelihood.

On t>=beta the STS rescaling z=t(1-x) has uniformly bounded
moments of every fixed order; m'(t)=Var_t(x)=O(t^-2) and
m''(t)=E_t[(x-m)^3]=O(t^-3). The latter identity follows by
differentiating the normalized exponential family; no
differentiation of an uncontrolled asymptotic error. Taylor on
[t,B] gives

    0<=J<=C beta^-2 d^2,
    m(t)=M-M' d+R,   |R|<=C beta^-3 d^2.

From CA2, the complete spatial score deficit of one eliminated
star has the exact split

    4M-(4-d_s)m(t)=M d_s+4M' d+e,
    e=-M' d d_s-(4-d_s)R.

Because CA1 gives d_s<=2d/beta and |4-d_s|<=4, this yields
the pointwise relative estimate

    |e|<=C beta^-3 d^2    on t>=beta.              (CA4)

In the shape channel, likewise

    m(t)Xt = M Xt + (m(t)-M)Xt,
    |(m(t)-M)Xt|<=C beta^-3 d^2    on t>=beta.      (CA5)

The factor M is the SAME for every star on this anisotropic
path. There is no separate leading shape remainder to estimate
in CA5. The already-established common-scale cancellation and
CS3's local order are consistent with this stronger explicit
coherent absorption. Since d<=sum of six incident weighted
deficits, BA93 implies ||d||_p=O_p(1). The bad event t<beta
has probability O(exp(-c beta)) from STS3. The exact residual
definitions there are bounded by constants/powers of beta:
d<=B=O(beta), d_s<=8, m<=1, M'=O(beta^-2).
The bad events thus pay their fixed-order local moments.
In particular ||e_e||_p<=C_p beta^-3 and
||J_e||_p<=C_p beta^-2, uniformly in individual e and volume.
These are not estimates on the entire extensive sum relative
to the physical denominator.

## CA3. The complete signed retained covariance, not a separate quantum bill

Let W be CS5's actual combined signed Q-measurable weight
from the original periodic placement filter, and retain both
moving-mark terms. Define the complete actual summed deficit
D_loc=sum_(e in C) d_e, S_loc=sum_(e in C) d_s,e.
These are not the BC5 physical D_j. The actual spatial score
A_Q is a deterministic scalar minus the deficit sum, hence
exactly

    Cov_s(W,A_Q)
     = -Cov_s(W, U+M S_loc+4M' D_loc)
       -Cov_s(W,sum_e e_e).                       (CA6)

The main sum U+M S_loc+4M' D_loc is precisely the spatial
partial derivative of U*s+M D_loc, on the same original
retained law, with the original score contacts still present.
This absorbs both leading scalar and directional generated
responses into a single derivative of a classical action with
a common factor. The correction 4M' D_loc is required: freezing
M when differentiating would drop the coherent strength term.
The exact action derivative of -sum J gives sum e_e with
the displayed sign, wherever the separate norm derivative
exists; the actual full generated action is smooth everywhere.

CA6 is applied only on STS6's literal separated selected-link
dependencies, or alongside the extra conditional covariance
terms if not separated. Do not identify arbitrary colour
complements with BA93's collar grid. The two conditional-mean
derivatives are the original STS6 transports, not derivatives
in a replacement classical law. In the fixed-B channel all
local generated shape terms absorb into the same M times the
classical sum plus the energy-relative residual in CA5.
No pointwise sign of these score defects implies a sign of
Cov_s(W,...) for the actual signed physical weight.

## CA4. Actual-source counterexample to a proposed universal signed shortcut

The following obstruction uses the actual compact Wilson
retained law at fixed beta,s, not a surrogate Gibbs ensemble.
It does NOT claim the physical BC5 marks obey the counterexample.

Take C a singleton, a sufficiently large nonaliased periodic
box so that a remote spatial link lies outside all six staple
dependencies. The Q marginal is smooth strictly positive on
the complete product Haar carrier, since it is an integral
of a strictly positive smooth Wilson density. Fix the six
literal distinct opposite links of TG42 to realize four
spatial staples in two conjugate pairs with real part a,
and two temporal staples in one conjugate pair with real
part c. All other legs may be identity. With n=1, choose
a,c in any sufficiently small open rectangle in (0,1) near
(1,1). These arrays are arbitrarily coherent. Exactly

    w=4a n, u=2c n,
    t=4s a+2beta c, d_s=4(1-a),
    Xt=8beta(a-c)/B.

Both maps (a,c)->(t,d_s) and (a,c)->(t,Xt) have nonzero
Jacobian determinant (8beta and -8beta respectively).
Therefore t and d_s, or t and Xt, range over a genuine
two-dimensional open set arbitrarily near the aligned array.
Gauge invariance follows because all staples transform by the
same left and right unit quaternion multiplications. These
scalar functions are smooth on t>0.

Let Y=U+4M-(4-d_s)m(t) be the exact full retained spatial
score deficit modulo constants. Choose a smooth nonnegative
gauge-invariant cutoff chi(t) supported strictly in t>0,
positive on an interval containing a sufficiently small
open coherent array as above. Such intervals can lie
arbitrarily close to B. Then Y is NOT in the span of
1,U,d_s,d in L²(chi dmu_Q). To prove this, an equality
almost everywhere would be a continuous equality throughout
the region chi>0 by full support. Vary the remote link with
its adjacent links fixed at identity, away from the staple
dependencies, to vary U without changing t,d_s,d. Its
four incident spatial plaquettes are untouched by the
singleton and their summed deficit changes nontrivially.
Thus the coefficient of U must be one. The remaining equality
would have the form

    4M-4m(t)+d_s m(t)=a0+a1 d_s+a2(B-t)

on an open set in (t,d_s). Differentiating in d_s gives
m(t)=a1 throughout an interval, contradicting strict m'>0.
The same argument with t,Xt shows that the generated shape
m(t)Xt is not in span(1,Xt,d).

Let P be the orthogonal projection onto span(1,U,d_s,d)
in L²(chi dmu_Q), and define the bounded smooth invariant
test W_bad=chi(Y-PY), extended by zero outside the regular
support. By construction on the actual normalized retained law,

    E W_bad=0,
    Cov(W_bad,U)=Cov(W_bad,d_s)=Cov(W_bad,d)=0,
    Cov(W_bad,Y)=E[chi (Y-PY)^2]>0.                (CA7)

An analogous test exists for the shape response. Adding a
constant makes W_bad nonnegative without changing any
covariances; a small centered classical perturbation can
also make the combined classical and generated covariance
signs opposite: subtract epsilon times the centered
C_main=U+M d_s+4M' d, whose variance is positive by remote-link
variation. Cov(W_bad,C_main)=0, Cov(W_bad,Y)>0, so the
classical covariance becomes strictly negative while the
generated covariance stays positive for sufficiently small
positive epsilon. There is no finite universal constant
bounding the generated covariance by the sum of absolute
classical score covariances, even on this regular support.
This proves a defect in a shortcut based solely on local
classical score comparison or common scalar multiplication.
It does not establish a quantitative lower bound for the
counterexample as beta grows and does not make W_bad a
separated fixed-smear BC5 witness. It is not a counterexample
to the Yang–Mills mass gap.

## CA5. Selected physical endpoint and source audit

Entry PR #1589 3d21e1be, 908 commits, mergeable on inspection.
#1536 884f78d4 and #1557 95620f78 are merged; #1444
b0e53e2e remains open. Targeted master source search and actual
TG143/TG177/TG142 and CS/STS audit found the same conditional
physical floor, not a supplied positive bound. Not an exhaustive
transitive review. Public context: Clay Mathematics Institute
https://www.claymath.org/millennium/yang-mills-the-maths-gap/
lists the problem unsolved. Tatsuhiro Misumi, Glueball bound
state and mass gap at weak coupling in SU(2) lattice gauge
theory on R² x T² with 't Hooft flux, arXiv:2612.00849v1
(1 December 2026), abstract reports a flux-induced free gap
and interacting binding for twisted compactification. This
does not supply the original untwisted 4D limit. The
finite-volume criterion preprint DOI
10.20944/preprints202611.1282, latest landing page dated
3 December 2026, reports a one-scale sufficient condition
and strong-coupling estimates; no claimed weak-coupling
verification along the actual selected continuum trajectory
was found in the abstract. Neither paper independently
reviewed here; no theorem imported or claim of exhaustive SOTA.

The primary target is unchanged:
    E_j >= delta_G D_j-o(D_j)
with common delta_G>0 on the actual hypothetical slow
witness along the ordered mesh/period/width limits, or an
existing sufficient direct P.408 contradiction. CA6 reduces
the number of leading generated-score contributions and CA7
rules out a false relative estimate for arbitrary tests.
It does NOT bound the actual W, its complete moving-mark
contacts or the extensive residual at the physical scale.
In particular the bounds CA4–5 cannot be multiplied by a
growing volume or raw mark cap and declared o(D_j).
The physical B2/L5.b/c estimate remains OPEN. No new
mandatory theorem, no alternate selected route, no closure
of G1 or A/C. Both Clay flags false.

## CA6. Testing and formal boundary

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
Python/SymPy
[checker](../../scripts/check_ym_collective_shape_absorption.py):
4112 exact assertions PASS; exact algebra, four six-staple
quaternion fixtures, 512 positive weighted finite projections.
First run caught a factor-of-two Jacobian typo; corrected to
-8beta, full rerun passed. Local executed Git blob
c37a4339e3395b38594eee0bca56a0ba2e6cd7d2 equals committed
checker readback at 4e5019f8. The finite projection fixtures
use m(z)=z/(1+z) to test the algebra for a strictly increasing
response, not actual SU(2) Bessel quadrature or Wilson
equilibrium. The actual-source obstruction is analytical
and uses m'=Var>0, not those surrogate fixtures.
[Lean algebra](../../Artifacts/ym-terminal-frontier/CollectiveShapeAbsorption.lean)
is source-written, no kernel replay. No CI, master mutation,
full continuous Wilson integration or independent acceptance.
