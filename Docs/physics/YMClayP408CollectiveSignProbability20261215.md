# Statistical collective sign covariance and rooted affinity acquisition

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 dd827878ea080e083b49d1fe5ef4b1d74778efd7.
Reuse P.84 P.372–374 (YMClayTerminalHorizontalLikelihood20261208.md,
actual branch blob cc8169e3c49d791dfd4b90f85b4c263fbb995e46), P.23
(YMClayTerminalConditionalPairOverlap20261207.md), P.32, TG177 OS1–5,
TG184–186, FP1–5, RP1–6 and TG143/P.408. Cross-pollinate
DASHI.Information.PNFCentredCovarianceExact, PNFStandardisedCovarianceExact,
PNFFiniteGramPositiveExact, BalabanCommutingProjectionMartingaleExact and
Docs/PNFMarchenkoPasturRoadmap2026-11-09.md. These are existing finite
algebra/authority surfaces, not a proof that the Wilson ensemble is iid
or that a statistical sample covariance has physical transfer meaning.
Standard law of total covariance, conditional expectation, Hellinger/
Bhattacharyya affinity and Cauchy–Schwarz; conditional augmentation
provenance Liu, Wong, Kong, DOI 10.1093/biomet/81.1.27 as in P.23.
Wilson DOI 10.1103/PhysRevD.10.2445. New DASHI application: use the
existing fixed-J collective score bound BEFORE expanding the sign
reaction, and sequential affinity upper payment for a genuine same
carrier involution. Preserve donor/JMD/reviewer and SourceAttributionPolicy
scopes. No independent terminal criterion or physical mass-gap proof.

## SPG1. Conditional variance pays the complete sign reaction

On the original normalized law let Q be the admitted deterministic
retained sigma field, A_k the actual real normalized horizontal score
for a compatible deterministic direction k in P.372, and O any finer
sigma field containing Q. Define a_k=A_k-E[A_k|Q]. Then pointwise in Q,

 E[Var(A_k|O)|Q] = E[a_k^2|Q] - E[(E[A_k|O]-E[A_k|Q])^2|Q]
                 <= E[a_k^2|Q].

For a vector A the same identity is Loewner by every linear combination.
It does not require commuting unrelated projections, block independence
or a separate sum over off-diagonal pairs. At any fixed admitted J and
p>=1, P.372 gives ||a_k||_(2p)<=C_(J,p) g L^4 ||k||_2,
g=beta^-1/2, L=1+log(1/g), on its actual fixed-order halo and frame
hypotheses. Conditional Jensen therefore gives

 ||E[Var(A_k|O)|Q]||_p <= C_(J,p)^2 g^2 L^8 ||k||_2^2.

The mixed k,l reaction follows by conditional Cauchy and Holder:
||E[Cov(A_k,A_l|O)|Q]||_p <= C^2 g^2 L^8 ||k||_2 ||l||_2.
No number-of-blocks factor. For Q-measurable signed physical weight
Phi/D the contraction costs at most its L^(p') norm times this cap.
The score and its physical clock must be the same as in P.84; no
assertion for an arbitrary derivative of the full smooth toron chart,
growing J, adaptive direction or replacement Gaussian score.

To attach a sign integration, choose a measurable Q-preserving
involution on an admitted symmetric chart (identity outside); O
contains Q, the chart indicator and its unordered orbit. If conditional
densities on the two sheets relative to the same symmetric reference are
proportional to exp(-Re +/- Ro), their conditional probabilities are
(1 +/- t)/2 with t=-tanh Ro after orienting the representative.
Let A^+, A^- be the actual complete score values. Then

 Cov(A_k,A_l|O)=sech^2(Ro) (A_k^+-A_k^-)(A_l^+-A_l^-)/4

on the chart, zero on singleton orbits. In particular if the full
aligned score's odd part is D_k Ro, the FP1 connected reaction is
minus this covariance, including every cross-block term. The
reference derivative is even only for an actual symmetric reference
in common fixed coordinates; any chart amplitude/Jacobian score
must be retained. The chart enters with its original mass, not a
separately normalized chart probability. No assertion that TG185's
global transverse chart is such a Q-fibre, or that its odd derivative
has P.372's admitted actual horizontal representation. This
identification and the physical relative weight remain to be proved.
For the P.84 scores themselves the full orbit covariance bound is
unconditional in the choice of finer field O on their stated scope.

## SPG2. Harmonic overlap of the two sign laws

On any genuine common symmetric chart reference gamma, let p be the
normalized chart density and q=p composed with the sign involution.
Let A=int sqrt(p q) d gamma, H=int 2 p q/(p+q) d gamma
(zero where both vanish). Then for the actual normalized chart law

 E_p[sech^2(Ro)] = H,       A^2 <= H <= A <= 1.

The identity uses invariance and averages p and q, with
p/q=exp(-2 Ro). The upper inequality is the harmonic-geometric
mean inequality; the lower is Cauchy applied to
sqrt(pq)=sqrt(2pq/(p+q))*sqrt((p+q)/2).
For even nonnegative f, E_p[sech^2(Ro) f] is the corresponding
weighted harmonic overlap. For arbitrary f>=0,
E_p[sech^2(Ro) f] <= H^(1-1/r) ||f||_(L^r(p)), r>1.
In particular f=(D_k Ro)^2 gives the entire contracted sign reaction
without taking absolute values of individual block pairs.
If mu_e denotes the normalized even density exp(-Re) against gamma,
A=Z_e/Z=1/E_mu_e cosh(Ro). This is an exact identity, not a claim
about the original-law moments of the even midpoint law. Small
likelihood displacement in P.84 by itself need not make A small;
identical laws have A=H=1. No assumed CLT or independent odd terms.

## SPG3. Rooted sequential affinity upper bound with adaptive prefixes

For two positive normalized laws P,Q' on the SAME finite sequence
carrier (or probability kernels with common dominating reference),
factor their densities along a deterministic rooted revelation into
conditional kernels p_i(.|prefix), q_i(.|prefix).
Set h_i(prefix)=int sqrt(p_i q_i), 0<h_i<=1, and define the normalized
midpoint transition r_i=sqrt(p_i q_i)/h_i. Its product law R is an
auxiliary law, not the Wilson law. The exact Hellinger identity is

 A(P,Q')=E_R prod_i h_i(prefix).

Let Good be the event that at least m of the conditional affinities
along a path are <=rho<1. Then int_Good sqrt(dP dQ') <=rho^m,
because every other factor <=1 and R is normalized. On Bad use
original-law Cauchy, not an assumed moment on R:

 A(P,Q') <= rho^m + sqrt(P(Bad) Q'(Bad)).

This works for history-dependent conditional likelihoods and overlapping
rooted shells, without an independence or stationarity premise.
Use a single deterministic filtration, not different conditionings
on the two sides. When Q' is the original sign-reflected chart law,
Q'(Bad)=P(sign^{-1} Bad), and every original-law bound must be checked
for that actual event. If P,Q' are chart normalized, multiply the
resulting marked reaction by the actual chart mass on returning to the
original law. An affinity estimate on a projected law is an upper
bound on full affinity by conditional Cauchy, but the projected
conditional kernels must actually be acquired. The previous all-set
rough plaquette estimate alone supplies no lower count of
distinguishable smooth sign rows; identical laws are an immediate
countercontrol. A raw-link inversion inventory cannot be equated
with TG185's fast transverse sign map without a source-coordinate
identity.

## SPG4. BIDI and residual quantitative requirement

Forward: actual P.84 fixed-J conditional centered score, plus genuine
original chart sign orbit and all normalized moving marks.
Shared: complete conditional reaction is a positive sub-Gram of the
original conditional score Gram (SPG1); alternatively it is paid
by a weighted harmonic overlap if actual sequential affinities and
bad event bounds are acquired (SPG2–3). Backward: existing
TG177/TG143/P.408 signed physical denominator, not a new terminal.
No factorization of log cosh(sum R_o,B). No iid MP spectral edge
assumed; a coherent rank-one Gram can have unit diagonal and norm n.
The fixed-J conditional estimate is not uniform renormalized
physical-scale collective control. Need actual common source
alignment of smooth directions, physical relative norms, full
chart complement/Jacobian, and uniform connected good-region
interaction including both moving marks and the kinetic reserve.
No inference of strict margin from upper score bounds. B2/L5 and
both Clay flags remain open/false; no new group coverage.

## SPG5. Executed finite controls

scripts/check_ym_collective_sign_probability.js: 16,320 exact
rational/integer assertions in available JS runtime (16,256 original
nontrivial assertions plus 64 separately replayed replacement
matrix/eigenvector assertions); final source blob
37fc8614d8aee83d7618e8acaae1098f356cc981 fetched byte-identical.
Tests: nonuniform sign pairs, conditional total variance for four
linear combinations, harmonic-affinity inequalities, weighted
reaction, adaptive conditional likelihood tree and good/bad
affinity budget, coherent rank-one matrix. Initial checker used
trivial rank controls; replaced and separately executed the actual
matrix tests. No full replay of amended file as a single invocation,
no continuous Wilson integration, Lean/Agda kernel verification,
CI, independent acceptance or master mutation.
