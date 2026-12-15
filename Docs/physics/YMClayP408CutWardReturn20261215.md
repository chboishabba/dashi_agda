# PM55–57 — exact cut-star Ward return, correlated prefix acquisition, coupled matching

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry 4a39b1b8,
mergeable on recheck. Reuse PM17–18, PM34–36, PM49–54, TG68 original
reflected bridge, TG162, TG177, TG139, original #1106/#1241 scalar
source. Standard Haar integration by parts, spherical Laplacian,
conditional martingale orthogonality and spectral calculus retain
prior attribution. Wilson/Luscher/Balaban, JMD, donors/reviewers
retained. New source-specific assembly of the cut-star mixed stress,
overlap-free full sign acquisition and explicit inverse scalar
matching diagnostic. No physical UV match or mass-gap claim.

## PM55. Original cut-straddling compensated stress

Use defining SU2 and the original nonaliased periodic four-dimensional
lattice, two full spatial-link cuts, and the two open half histories.
Both complete physical mark supports are strictly interior (no cut
link dependence). Each temporal plaquette lies on one side of a cut
including its fixed boundary links. A temporal link's entire star
belongs to a half plus its boundary. A spatial link off the cuts has
its six incident plaquettes in one half plus boundary. Only a spatial
link on either cut has incident plaquettes on both halves: four
spatial cut staples of weight s and one temporal staple of weight
beta in each half. No overlap of the two cut stars' temporal
neighbourhoods assumed beyond the original nonaliasing and sufficient
pads. If cuts/marks overlap, retain full contact terms instead.

For a spatial cut link q, write weighted staples r=r0+r++r-,
B=4s+2beta, and let P_q be the Euclidean tangent projection on S3.
Put rtilde_+=r0/2+r+, rtilde_-=r0/2+r-,
S_+=P_q rtilde_+, S_-=P_q rtilde_-,
X_+=B/2-q dot rtilde_+, X_-=B/2-q dot rtilde_-.
Then X=X_++X_- and the exact PM17 compensated stress is
 Q=2B X-|S_++S_-|^2
   =Q_++Q_--2 S_+ dot S_-,
 Q_+ = 2B X_+-|S_+|^2, Q_- analogous.
The half scores Q_+ and Q_- are not standalone compensated
stress stars with their own B; retain the original common B.
The cross term carries the negative sign and all components
in the common cut tangent space, not independent scalar caps.

Let c denote both original cuts, k(c)=K^L(x,y)>0 (original
half partition including half spatial cut action), pi=k^2/Z
relative to raw cut Haar measure, and f=E[V|c] in the original
real reflection convention. Conditional reflection identifies
the two tangent fields, using the same cut link variable and
orientation; no relative gauge choice across the halves is made.
Write a=E[S_+|c], b=E[V S_+|c]. The exact cross conditional product
E[V V^ref S_+ dot S_- | c]=|b|^2 and its unmarked value |a|^2.
Hence its contribution to Cov(W,Q), W=V V^ref, is
 -2 (E_pi |b|^2-D E_pi |a|^2), D=E_pi f^2.
The mark-score terms satisfy a=grad_e log k,
b=grad_e f+f a, by differentiating the actual conditional half
partition at fixed other cut links; V has no direct cut dependence.
The spatial half-weight r0/2 is necessary. In complex convention
take the real Hermitian pairings with the reflected adjoint.

There is a stronger exact cancellation BEFORE separately bounding
these terms. Let A_+ be log half weight and N=k f. Since all cut
link factors in the original Wilson action are affine in q,
grad_e A_+=S_+, Delta_e A_+=-3 q dot rtilde_+.
Put L_+=exp(-A_+) Delta_e exp(A_+)=|S_+|^2-3 q dot rtilde_+.
Then
 Q_+=(2B+3) X_+-3B/2-L_+,
 Q=(2B+3)X-3B-(L_++L_-+2 S_+ dot S_-).
The last parenthesis is exp(-A) Delta_e exp(A) on the full original
history, A=A_++A_- (log Gibbs weight). Equivalently its marked
conditional return multiplied by k^2 is Delta_e(N^2), using
Delta_e N=k E[V L_+|c] and grad_e N=k b; its unmarked return
times k^2 is Delta_e(k^2). The Haar integrals of both are zero.
Thus the complete marked and unmarked cut-star mixed returns
cancel in the integrated Ward identity, not just on a flat orbit:

 Cov(W,Q/(2B+3)) = Cov(W,X).

This also follows directly from PM17 for a single raw cut link
with Delta_e W=0 and is valid without conditional estimates,
at finite cutoff. For general faithful compact representation
use the exact PM17 identity with Lambda and d instead of 3;
the Ward cancellation remains, even when the SU2 tangent split
does not apply in that form. No bound on the resulting score
covariance follows just from this cancellation.

Sum over the spatial links at one actual cut t. With
A_sp(t) sum of normalized spatial traces at t,
A_tm(t,t+1) sum of normalized temporal plaquette traces,
sum_e X_e equals its constant incidence count minus
 4s A_sp(t)+beta A_tm(t-1,t)+beta A_tm(t,t+1)
(where the entire displayed sum of score terms is subtracted).
Each spatial plaquette has four cut edges; each incident
temporal plaquette has one spatial edge at this cut.
Thus the exact cut part of K_1 in PM18 is a LINEAR centered
score insertion with a minus sign in its covariance. Use
PM2 for the spatial slice score within its displaced blank
admission and actual temporal score kernels for the temporal
terms; do not use an unproved physical pressure cap or discard
these linear insertions. All other stars remain in the
half-local pairing of PM53. The original cross-half quadratic
stress is now paid by exact integration, not by an independent
norm bound. The complete signed collective response remains
unpaid. If a mark touches the cut, the Ward contact term
E[Delta_e W] must be retained, as PM17 specifies.

## PM56. Overlap-free correlated sign return and clearance scope

Condition on the PM34 unordered raw link pairs Q. The original
finite sign density is globally reversal-symmetric (complete
replica exchange), with the original even Walsh action and
all actual coefficients. Wd and Kd are globally odd. Reveal
the signs one at a time in any deterministic order. For the
prefix sigma field F_i, let U_i=E[Wd|Q,F_i],
V_i=E[Kd|Q,F_i]. Exact conditional martingale orthogonality yields
 E[Wd Kd|Q]=sum_i E[(U_i-U_(i-1))(V_i-V_(i-1))|Q],
because U_0=V_0=0 by global reversal. In a partial inventory
retain the initial product and final conditional covariance;
the full identity only when all signs acquired.

At each prefix define p_i=Pr(sigma_i=+1|Q,F_(i-1)),
u_i=(E[Wd|Q,F_(i-1),+]-E[Wd|Q,F_(i-1),-])/2,
v_i similarly for Kd. The contribution is exactly
 4 p_i(1-p_i) u_i v_i.
These are full future-integrated signed increments, with
p_i computed from the ACTUAL remaining sign partition.
They are not bare PM45 pivots or raw hybrid swaps in a
correlated law. No overlap double counting; no local smallness
or preserved degree claimed. On a simultaneous independent
colour at fixed exterior the suffix laws factor, but the
mark and stress conditional increments must still be taken
in their true revealed metric. A half-local acquisition
conditioned on cuts and additional exterior fields retains
its exterior product; global reversal symmetry need not hold
at fixed oriented exterior. Do not drop it. PM53 may be
applied to a literal half-local inventory with unchanged
reflected halves; the full global martingale decomposition
is not automatically such an inventory.

Stencil clearance: cut spatial stars have reach one temporal
layer; PM51 affected-star changes depend on the union of
stars sharing the exchanged plaquettes, at most two temporal
layers from the link's endpoint times. A strict margin
greater than two layers from each cut is sufficient for that
single-link increment, in the stated nonaliased nearest
plaquette geometry. Any grown support (e.g. TG162 filtering)
requires its own larger collar; the original mark width
and both pads remain.

Clearance gives exact kernel transport through blank pads,
not a relative attenuation estimate. On the SAME normalized
positive transfer, padded numerator X=K^l X0 K^r and return
J=K^l J0 K^r have HS contraction when ||K||<=1. Their
individual norm bounds do not imply an extra relative
contraction of ||J||/||X||: if J0=c X0, this ratio is |c|
for every nonzero common padding. This holds in particular
on any nonzero joint transfer eigenpair. Additional centered
spectral gap or geometric relative control would have to
be independently supplied. No assume-the-gap buffer factor.

Correction to proposed scaling: both beta^-1 log(beta)
and beta^-2 log(beta) tend to zero. PM18 crossing pays
a relative bound alpha<=K B^-p for any fixed p>0 with
K common, given PM19 s_*~1/beta and B>=2beta. No such
relative estimate on the original complete response proved.
Neither the raw PM51 bound nor the martingale partition
establishes it. The exact cut Ward simplification removes
a separate mixed quadratic cut payment, but the linear
score and full signed half return must still meet the
actual log2 last-passage contradiction (or GB3/direct P408).
L5.b/c open, no positive backward reserve assumed.

## PM57. Coupled backward scalar matching diagnostic

Use PM52's original partial tree-plus-two-heavy determinant
at natural matching scale sqrt(8)*vH with x=t^2. Call its
dimensionless potential F(x). It is
 -.00090774 x+.75 x^2
 + sum_(c=4,16) (8-cx)^2[log((8-cx)/8)-3/2]/(64 pi^2).
Keep the PM50 backward UV quartic proxy C*=.0145485287463851,
x0=.0246^2, and canonical Z=.5 comparison. This is an
inverse requirement, NOT selection of actual UV coefficients
or a measured mass fit in a forward theory.

For local source additions deltaA*x+deltaC*x^2,
if the matched coefficient is the Taylor x^2 term at x=0,
 deltaC=C*-.75,
 deltaA=-F'(x0)-2 deltaC x0.
Numerically deltaC=-.7354514712536149,
deltaA=-.5057154849828513.
If instead the backward proxy is imposed as local relaxed
curvature F_total''(x0)/2=C*, the exact linear solution is
 deltaC=C*-F''(x0)/2=-.7349529843475737,
 deltaA=-F'(x0)-2 deltaC x0=-.5057160883115235.
These are different renormalization targets due to the
higher powers in the determinant. Neither is the actual
physical pole or the full UV matching. The dimensionful
coefficient of h^2 is deltaA vH^2, or delta m^2/2 in
V=1/2 m^2 h^2 convention. No use of those values as
new source parameters. To explain them independently,
the remaining E6 gauge/fermion/bulk-boundary action,
anomaly/metric normalization, threshold and quantum
stationarity calculation is necessary. The old chosen
scalar potential and PM44 kernel do not supply that data.
No invented physical xi or matching scheme; both targets
only show what a completed calculation must test.

## Verification

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_cut_ward_return.py:
1618 checks PASS, mixed exact rational/symbolic and floating
single-link Haar quadrature. Executed blob
469a8af74cd6b7e46af044a2f64f21e566c02f33.
256 literal quaternion cut-staple split fixtures, 80 finite
reflected-half product fixtures, six continuous fixed-staple
Haar checks, same-mode padding controls, exact correlated
prefix revelation on 24 finite sign fixtures, and both scalar
inverse matching identities. No continuous full Wilson
equilibrium sampling, actual quantum UV matching, Agda/Lean
kernel verification or CI. Both Clay flags false.
