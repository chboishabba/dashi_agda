# PM46–48 — source SI normalization, boundary matching and gauge-orbit susceptibility

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry 408d4dae.
Reopen original SI.agda, SIMetrologyBridge, PhysicalNormalizationExact,
QuantumMetrologyTOEConvergenceExact, YMClayR445Binary369SIPhysicalScaleBIDI20261122,
check_mg06_e6_su3_trace_photon_normalization.py,
check_kk_e6_gs_photon_rank.py, original #1106/#1241 two-bifundamental
source, PM40–45 and P.98 all-set deficit moments at their stated scope.
Prior mathematics: BIPM SI brochure ninth edition (repository-pinned
revision and attribution), Buckingham dimensional normalization,
standard scalar kinetic normalization, one-loop determinant matching,
Wilson, Haar invariance, Cauchy–Schwarz, spherical cap comparison.
Preserve original Wilson/Balaban, JMD, donor/reviewer attribution.
No imported numerical fit, antigravity result or Clay promotion.

## PM46. Literal scalar kinetic normalization and SI receiver

Keep the source scalar block Chi=E33+t E21 at the restricted homogeneous
configuration. Give both bifundamentals the declared common positive
kinetic coefficient Z*vH^2 multiplying the complex trace norm, with
canonical SU2L generator T1=(E12+E21)/2 and coupling gL.
Then Tr((T1 Chi)^*(T1 Chi))=t^2/4, and the mass-square contribution for
the charged weak field in this kinetic comparison is
mW^2=Z vH^2 gL^2 t^2/2.
The real canonical amplitude h=sqrt(2Z)*vH*t gives mW^2=gL^2 h^2/4.
The same calculation holds for T2. The original high VEVs E32/E33
are SU2L singlets; no T1 mixing with other generators of the retained
even sector at this selected background (their variations occupy
different matrix coordinates or orthogonal real/imag directions).
No claim of the full interval W pole, quantum matching or independent
physical gL. The source-trace gauge owner has K=diag(1,12,12,4)
and Y norm 5/3 in the declared equal-coupling comparison; do not
replace it with Euclidean coefficient norm or infer an observed gL.
For a dimensionless potential coefficient C, vH^4 C t^4 equals
C h^4/(4Z^2). Thus lambda_SM=C/Z^2 in the convention V=lambda_SM h^4/4.
PM40 used Z=1/2, so lambda_SM=4C; the tree C=.75 means lambda_SM=3.
Changing coordinates together with the kinetic metric preserves the
physical pole; choosing a new Z without deriving it changes the action.
In a nontrivial metric the gauge mass and kinetic source must be
recomputed together. A common conversion cannot repair a mass ratio.
The measured 125.065 GeV rest energy corresponds exactly (as a decimal
central input) to 2.0037622073121e-8 J, using definition-exact e.
With exact h and c its reduced Compton length hbar*c/E is
1.57779539007158e-18 m. This is a unit conversion of a measured
input, not a predicted Higgs mass or a Yang-Mills correlation length.
The previous ~440 GeV^2 golden comparison discrepancy is not 44.
The eigenvalue perturbation of Higgs diagonal a by radion diagonal d
is |b|^2/(a-d) at nondegeneracy, sign depends on ordering;
the full minimal fixed-diagonal norm bound PM41 remains.
No claim about xi or warped theories.

## PM47. Actual scale derivative and boundary divergence through log order

At fixed vH, ell=log(mu_R/vH), the PM43 restricted heavy zero-mode
quadratic and quartic corrections A,B have exact scale derivatives
dA/dell=10/pi^2, dB/dell=-17/(2 pi^2).
The compensating heavy contribution to the running projected tree
quadratic/quartic must be their negatives at this order if all other
coefficients are fixed in this partial comparison. In the canonical
Z=1/2 convention the quartic derivative is -34/pi^2, with the
opposite matching contribution required. These are partial projected
explicit-log cancellations, NOT the full physical beta functions,
which also include running source couplings, wavefunction, other
modes and thresholds. Running stops treating these heavy modes as
active below their matched threshold. No arbitrary scale selection.

For the exact PM43 partial Robin insertion let u=mu2 denote the
dimensionless boundary quadratic parameter, p large, fixed eps>0.
The offdiagonal reference Green entries are exponentially small.
The common diagonal entry of G0 is eps/sqrt(p^2+6) up to exponential
errors. Expand G=(I-u G0)^-1 G0:
Tr G^2 = 2 eps^2/p^2 + 4 u eps^3/p^3
           +(6 u^2 eps^4-12 eps^2)/p^4+O(p^-5).
The partial quartic -9 lambda_b^2 Tr G^2 in a spherical sharp
four-momentum cutoff P thus contains
-9 lambda_b^2/(8 pi^2) times
[eps^2 P^2+4u eps^3 P+
 (6u^2 eps^4-12eps^2) log P]+O(1).
The logarithm uses a fixed dimensionless reference; P is dimensionless
in the existing comparison. This includes a linear power divergence
in addition to quadratic and logarithmic terms. These are regulator-
specific partial contributions, not the full boundary beta function.
Use high momenta only, no determinant at tachyonic t=0 low modes.
The same allowed field-dependent counterterm of PM44 is invisible to
classical background stress yet changes the Higgs Hessian. SI fixes
dimensions, not its finite coefficient. Actual UV common action,
quantum vacuum, canonically normalized gauge and Higgs poles and
independent matching still open. No added fitted physical parameter.

## PM48. Actual Wilson gauge-orbit obstruction and annealed susceptibility

In PM34 each replica has its own independent site gauge invariance.
A nonaliased side>=3 spatial-link star has central edge x->y and six
distinct length-three detours x->u_j->v_j->y (orient each detour
forward, taking inverses when needed). The 12 internal vertices
are distinct. The pair action includes two temporal weights beta
and four spatial weights s, 0<=s<=beta, B=2beta+4s.
Use a flat first replica with all star links identity, and a flat
second replica obtained by site gauges g_x=-1,g_y=1,
g_(u_j)=i,g_(v_j)=1. All actual original plaquette traces equal 1.
The central pair is (1,-1); each detour has pairs (1,i),(1,i),(1,1).
At actual reference orientations (first/second labeling), the
coefficient of central sigma_i in a pair plaquette of weight c is
exactly c*(sigma_(first detour edge)+sigma_(second detour edge)).
This follows by direct quaternion multiplication with inverses.
The twelve nonzero masks across all faces are distinct (zero weights
allowed). Their magnitudes are four beta and eight s. The largest
dominant-character margin is 2beta-(4beta+8s)=-2beta-8s.
Changing the arbitrary ordering of unordered pairs changes signs of
Walsh coefficients, not magnitudes. Thus PM45's dominance does not
follow even from exactly flat original plaquettes. The example extends
to global flat pure gauges on the finite lattice.

There is an open neighbourhood of this star with margin <=-beta
uniformly in s/beta in [0,1], by continuity and the finite number
of coefficients divided by beta. More explicitly take the star
spanning tree consisting of the central edge and the first two edges
of each detour. Gauge each replica independently to identity on
the tree. If all its original six face deficits are <=eta, the
six remaining chord quaternions are within sqrt(2eta) of identity.
Independent Haar site gauges at the 14 vertices of each replica
have a fixed positive probability of lying in sufficiently small
caps about the two target gauge assignments. Compactness and
continuity yield a probability p0>0 independent of beta,s,volume
on this near-flat event. Consequently the conditional probability
over the independent site gauges of a non-dominant star is >=p0
on that event. Under any actual admitted near-flat moment bound
yielding probability tending to one (e.g. P.355 at isotropy,
not assumed uniformly on the anisotropic interval), this gives
a positive annealed fraction in expectation of non-dominant stars.
No independent star events or large-deviation coverage inferred.
Raw-replica dominance is not invariant under separate gauge choices;
this is not a no-go for a gauge-quotiented reduction, physical
conditional cancellation, or the Yang-Mills gap.

A stronger direct estimate avoids dominant coefficients entirely.
For the two actual original central quaternions q,r at their realized
orientations, let S_q,S_r be their weighted six unit staples, and
C=sum_p c_p(d_p(q)+d_p(r)), d_p=1-ReTr(U_p)/2.
Write S_q=B q+e_q, S_r=B r+e_r. Weighted Cauchy gives
||e_q||^2<=2B C_q, ||e_r||^2<=2B C_r and
||e_q-e_r||<=2 sqrt(B C). At the realized exterior sign orientations
the single-site field up to central ordering sign is
h=(q-r) dot (S_q-S_r)/2. Therefore for R=||q-r||,
 |h-B R^2/2|<=R sqrt(B C).
This is a pointwise estimate for the actual conditional field,
not an independent surrogate.

Averaging independent replica gauge transformations at an endpoint
of the central link makes q and r independently Haar distributed;
C is unchanged since all original plaquette deficits are gauge
invariant. The chord R has density (2/pi) R^2 sqrt(1-R^2/4) on [0,2].
The single-site susceptibility sech^2 h is ordering invariant.
For B>=1, on R<=B^-1/2, |h|<=1/2+sqrt C and the cap probability
is at least sqrt(3)/(3 pi) B^-3/2.
For R>=4 sqrt(C/B), h>=B R^2/4, so sech^2 h<=4 exp(-B R^2/2).
The small-radius cap is bounded by (2/(3pi))*64 C^(3/2) B^-3/2
(even when radius exceeds 2, it remains an upper bound).
Integrating the tail against the Haar chord density gives

 sqrt(3)/(3pi) sech^2(1/2+sqrt C) B^-3/2
 <= E_gauge[sech^2 h]
 <= [128 C^(3/2)/(3pi)+2^(5/2)/sqrt(pi)] B^-3/2.

These estimates apply to every original fixed pair configuration
with that C after actual gauge averaging. Under an admitted
uniform bound on E C^(3/2), and positive probability C<=C0,
the original annealed local susceptibility is Theta(B^-3/2).
Those hypotheses follow from the inherited isotropic P.355
weighted moment at its scope; no assertion that it holds
on all anisotropic s. In the flat-star case C=0, the bounds
hold without a probabilistic hypothesis and direct quadrature
shows B^(3/2) times the mean tends numerically toward .6826.
This averaging does not add a new physical Markov kernel
or reweight the original pair law. Gauge invariance allows
averaging inside the full original integral, but the observable
increments F1,K1 are correlated with h; do not multiply an
unweighted susceptibility mean by their unproved moments.
In particular PM42 local covariance still includes F1 K1.
At beta~log(1/a) the susceptibility alone is only a power of
log, not a per-physical-volume summable error. The exterior
collective term also remains. This refutes a proposed general
uniform exponential/dominant-star suppression on the raw
carrier and redirects the forward/backward cut toward genuine
gauge-quotient curvature response and its signed physical
denominator, not another absolute per-link estimate.
No physical L5 reserve proved. Both Clay flags false.

## Verification

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python
scripts/check_ym_si_gauge_orbit.py:
434 checks PASS (mixed exact symbolic/rational and floating quadrature).
Executed Git blob 8db5c073e8c17a9146f7d7b5d0934de3b1893601.
Exact source generator/metric identity, scale derivatives,
Robin expansion, actual flat quaternion detour and signed
coefficients, 128 quaternion staple-pair algebra fixtures,
Haar cap and six flat-orbit numerical susceptibility tests.
SymPy did not evaluate the direct chord normalization integral;
used the equivalent elementary trigonometric substitution.
The quadrature is not a directed enclosure or continuous Wilson
equilibrium sample. No physical quantum UV matching, Lean/Agda
kernel verification, CI, master mutation or independent acceptance.
