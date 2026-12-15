# GB13 — original SU(2) spatial-column centre flux payment for signed P.408

15 December 2026. Entry #1589 0040354084c859304f3da9c159b804f4cc9992e0,
mergeable on inspection. Johl Brown / DASHI, ChatGPT-assisted.
Reuse BA91–94, UniformMarkedUV §9 arbitrary-even supplement, P.355,
SY1–3/P.408, TG177 OS1–5, TG184 centre integration (distinct winding
coordinate scope), PM59–62 and GB12. Standard finite group disintegration,
Haar invariance, exponential Markov inequality and normalized density
comparison are prior mathematics. Preserve Wilson/Luscher/Balaban,
JMD, source donor and reviewer attribution. This is an actual source
reduction on the strong-spatial portion of the restoration path, not
a new uniform non-Abelian dynamical estimate or a complete L5 proof.

## 1. Literal original orbit; no independent plaquette signs

Use the original even nonaliased periodic 4D defining SU2 Wilson
law exp(beta A_tm+s A_sp) product Haar, 0<=s<=beta.
Let M be temporal lattice period, Np the number of spatial plaquettes
in one slice. The raw calibrated marks remain fixed as s varies.
For each spatial oriented edge e on the spatial torus apply z_e in
{+1,-1} to every copy of that edge at all times, leave all temporal
links fixed. The action is free, preserves Haar, and every temporal
plaquette is unchanged since both spatial edges are in the same column.
Each spatial plaquette column P acquires flux sigma_P=(delta z)_P.
The flux set I=im(delta) is the actual coboundary image, not the full
sign product; every flux has the same number of preimages |ker delta|.
Define T_P(U)=sum_t normalized real trace U_P(t), |T_P|<=M.
Then A_sp(zU)=sum_P sigma_P T_P. On the finite group orbit quotient
O the exact base law nu_0 is the pushforward of the ORIGINAL
temporal-only probability. Conditional lifts at s=0 are uniform;
disintegration uses finite group averaging on the compact Haar
carrier, not another gauge-field ensemble. At s>0 the conditional
flux probabilities are proportional to exp(s sum sigma_P T_P).
The orbit partition factor relative to nu_0 is
 (1/|I|) sum_(sigma in I) exp(s sum sigma_P T_P).
All possible constraints including winding sectors in ker delta
are preserved. Uniform lift over the relevant preimages is required
for marks not invariant under them; do not erase flat signs.

## 2. Original all-set moment pays nonmaximal fluxes on strong path

Use BA93's inherited original all-distinct anisotropic action moment:
 E_s exp(theta sum_(p in A) w_p d_p) <= exp(J_* |A|),
where d_p=1-normalized real trace, w_p=s spatial, beta temporal.
This is conditional on the stated audited original moment/calendar
admission; we do not reprove BA93 or extend donor scope here.
For one spatial P, M distinct original plaquettes in that column
satisfy M-T_P=sum_t d_(P,t). Markov gives
 Pr_s(T_P<M/2)<=exp[M(J_*-theta s/2)].
Define a GOOD orbit if some representative has every T_P>=M/2.
Its complement therefore has actual marginal probability
 B0(s)<=min(1,Np exp[M(J_*-theta s/2)]).
No independence across P is used. On a good orbit use such a
representative. Its unique maximizing FLUX is all plus, although
there can be many maximizing lifts in ker delta. In general set
 A_star(O)=max_(sigma in I) sum sigma_P T_P.
It is orbit-measurable, bounded by M Np in absolute value, and
equals sum |T_P| on good orbits. Not in general on bad/frustrated
orbits. On a good orbit a nonmaximal flux with k negative faces
has action difference <=-M k. Consequently if
 R_s(O)=sum_(sigma in I) exp(s(A_sigma-A_star))-1,
then R_s<=B1(s)=(1+exp(-s M))^Np-1 on good orbits,
and the conditional probability of nonmaximal flux <=B1.
No artificial independence used: binomial count is an upper bound
over all sign vectors, denominator at least the one maximum term.
When Np exp(-sM)<=1/2, B1<=2 Np exp(-sM).

In the fixed-physical-period mesh-first BA91/93 calendar M~p/a,
Np polynomial in 1/a, beta~log(1/a), uniformly on sqrt(beta)<=s<=beta,
B0+B1 vanish faster than any power of a. In fact any sufficiently
large FIXED lower bound s0 with theta s0/2>J_* also suffices for
this statement. No extension to s->0, growing p(a), or arbitrary
bare calibration. This is a full finite-lattice centre-column
estimate, not a local staple dominance claim.

## 3. Complete signed Q response, exact maximized-column comparison

Define nu_s^star proportional to exp(s A_star) nu_0 and lift
uniformly among all maximizing raw centre transforms on each orbit
(including any multiplicity at frustrated ties). This is an explicit
positive derived comparison, not the original measure, not a Markov
transfer or new Wilson action. Do not replace the continuous quotient
by an independent plaquette law. Write nu_s for the actual orbit
marginal. Exactly
 d nu_s^star/d nu_s = r_s/E_(nu_s) r_s,
 r_s=1/(1+R_s), 0<r_s<=1.
Put delta=B0+B1. Then E_nu_s(1-r_s)<=delta. For delta<1,
 TV(nu_s,nu_s^star)<=delta/(1-delta), by the normalized tilt
identity. Compare raw lifts first on the actual marginal and then
replace its marginal. Good orbit conditional TV <=B1; on bad
orbits <=1. Thus actual full law mu_s and maximized lift mu_s^star
satisfy
 TV(mu_s,mu_s^star)<=delta+delta/(1-delta).
This comparison allows any bounded literal marked product, without
assuming its invariance under centre or flat signs. At bad orbits
R_s can be large: the one-sided density comparison uses their
actual probability and does not multiply it by |I|.

Use original SY1/BA94 signed product F_Q (literal H/H* placements,
common period; disconnected one-point products cancel with zero-sum
coefficients). Q_j(q;s)=E_s F_Q. Keep actual mark fixed in s for
this original restoration. Let Q_j^star=E_s^star F_Q.
Then, writing B_F=||F_Q||inf,
 |Q_j-Q_j^star|<=2 B_F TV(mu_s,mu_s^star),
 partial_s Q_j=Cov_s(F_Q,A_sp),
 partial_s Q_j^star=Cov_s^star(F_Q,A_star).
The latter differentiation holds because maximizer lift independent
of s for s>0, and original temporal-only base fixed. At maximizers
A_sp=A_star. For bounded marks and action the standard three-term
covariance difference bound gives
 |partial_s Q_j-partial_s Q_j^star|
 <=6 B_F M Np TV(mu_s,mu_s^star).
Or on the SAME original law replace the score by A_star:
 |Cov_s(F_Q,A_sp)-Cov_s(E_s[F_Q|O],A_star)|
 <=4 B_F M Np delta.
The latter follows from the bound on E|A_sp-A_star|<=2M Np delta.
It retains the actual varying orbit law and conditional mark mean,
no independent outer normalization. These are absolute estimates,
but on the BA91 polynomial mark and fixed-p mesh-first calendar
both errors and their strong-interval integrals vanish faster than
any power of a. On the hypothetical backward slow witness the
fixed-p continuum D_j lower bound makes this a paid relative error
in the prescribed ordered limits, not a joint p(a) estimate.

The resulting exact surviving score is the maximized temporal
column sum on the original continuous orbit geometry, with all
continuous radial/angular/shared-staple interactions, temporal
frames, winding-compatible lifts and full normalized outer response.
It has NOT been bounded in sign or size. This reduction neither
pays the weak interval nor establishes a physical exp(-eta_G j)
upper bound on [Q_j^star]_+. No claim that the quotient generates
local interactions in temporal direction. Keep PM59/62 and GB12
scope: no all-pairs floor, no observer-completeness or extra
mandatory centre programme. B2/L5 remains open. SU2 calculation;
extension to all G not inferred (centre can be trivial and faithful
reducible rho not a single central scalar). Direct cluster estimates
remain optional alternatives, with source-native Dobrushin strong
bare coupling already known and outside isotropic beta(a)->infty.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_signed_q_column_centre.py:
9371 exact rational/integer assertions PASS, executed Git blob
5b748053b0f922a7d37ccf0be7790a9bcb0e4665.
Literal 12-edge/6-face spatial cube all 4096 signs, equal fibre
multiplicity, temporal sign cancellation, 48 exact finite weighted
orbit controls with both good and frustrated representatives,
normalized quotient/lift TV and signed covariance bounds. These
test finite algebra and incidence, not original continuous Wilson
equilibrium, the inherited moment theorem or the physical signed
quotient estimate. No formal kernel, CI or independent acceptance.
Both Clay flags false.


## GB14 — optimized fixed threshold and single full-law acceptance

15 December 2026. Entry 59582220 mergeable on inspection. Johl
Brown / DASHI, ChatGPT-assisted. Reuse GB13 and inherited BA91/93;
standard exponential Markov and elementary acceptance/mixture
identity. Original source/donor and prior mathematical attribution
unchanged. The 12-edge 6-face test cube in GB13 is the open cube
boundary, not the entire periodic spatial torus.

For any fixed 0<alpha<1 define good orbits by existence of a lift
with all T_P>=alpha M. Markov and union give
 B0<=min(1,Np exp(-M[theta s(1-alpha)-J_*])).
On a good orbit the unique maximizing flux costs a penalty
>=2 alpha M per negative face for other fluxes; hence
 B1<=(1+exp(-2 alpha s M))^Np-1.
For any fixed s0>J_*/theta (J_*>=0), choose
 alpha=(1-J_*/(theta s0))/2.
Uniformly for s>=s0, theta s(1-alpha)-J_* >=
(theta s0-J_*)/2>0 and 2 alpha s>=s0-J_*/theta>0.
This improves the sufficient fixed lower threshold of GB13
from 2 J_*/theta to J_*/theta (strict inequality; not a critical
coupling or a necessary threshold). Both errors remain
superpolynomial at fixed p with polynomial Np, M~p/a,
beta~log(1/a). At s<=J_*/theta this moment/Markov argument
does not give a positive bad-orbit exponent for any alpha>0;
no no-go for a different argument. In particular no extension
to the shrinking PM16/19 weak-spatial anchor follows.

Sharper full-law comparison: let k(O) be the number of
maximizing FLUXES (not raw transforms; each flux has the
same number of preimages), and S_s(O)=sum_sigma exp(s(A_sigma-A_*)).
Accept a raw configuration with probability
 a(U)=1_{A_sp(U)=A_*(O)}/k(O).
The exact conditional acceptance probability is 1/S_s(O)=r_s.
The accepted orbit law is the maximized quotient of GB13;
the conditional accepted raw lift is uniform among all
maximizers, with the kernel preimages preserved. Thus, with
 z=E_mu a=E_nu r_s>0, the accepted probability is exactly
 mu_s^star=a mu_s/z. If z<1 let mu_rej=(1-a)mu_s/(1-z).
The probability mixture mu_s=z mu_s^star+(1-z)mu_rej gives
 TV(mu_s,mu_s^star)<=1-z<=B0+B1, including tied frustrated
orbits (where loss is bounded by 1). At z=1 the laws coincide.
No split marginal/lift TV or denominator needed. Therefore
 |Q-Q^star|<=2 B_Q (B0+B1),
 |partial_s Q-partial_s Q^star|<=6 B_Q M Np (B0+B1).
Retain fixed original marks, same base, and all continuous
quotient terms; derivative formula only at fixed mesh and
s>0, not differentiation of a mesh-dependent bound.
For fixed p, integral of this error over [s0,beta] is
superpolynomial by BA91 and logarithmic beta. This reduces
the unprocessed lower interval for this optional centre payment
to a bounded interval [s_*,s0]; it does not pay continuous
collective response even on [s0,beta]. B2/L5 unchanged;
no compulsory centre or weak-interval programme. A direct
endpoint proof does not need the restoration interval.
1091 exact rational assertions PASS in
scripts/check_ym_centre_threshold_acceptance.py, executed blob
695c635db28c43b16fd6c8de1f99cf30d55dcda3. 96 finite weighted
orbit controls include tied maxima, equal raw preimages and
mixture, signed covariance and optimized threshold checks.
No continuous equilibrium, kernel, CI or physical gap.
Both Clay flags false.
