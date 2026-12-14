# Direct original signed restoration: temporal-anchor shell jets

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 e04d540e9a1b9e1d270d700a24d67cb9fe4e23d6.
Use the authoritative YMClayP408CurrentCompletionCut20261215.md,
BA66, BA91–94 (YMClayP408ContinuousBlockWeld20261211.md),
TG95/TG96 (YMClayP408RetainedBridgeAmplification20261210.md),
TG177 OS1–5 (YMClayP408OuterShellResummation20261214.md),
TG143 TB1–3 and original P.408. Wilson DOI 10.1103/PhysRevD.10.2445;
Lüscher DOI 10.1007/BF01614090. Ordinary Haar convolution,
minorization, Markov bridge factorization, holomorphic Cauchy
estimates and conditional expectation are prior mathematics.
New DASHI calculation: deterministic complete-link-history shell
anchor and all fixed labeled spatial-score jets on the original
temporal-only law, retaining closing holonomy. Keep original
Bałaban, donor, JMD, meta-introspector/reviewer provenance
under Docs/SourceAttributionPolicy.md. No new compulsory
criterion or claim of physical attenuation.

## AS1. Actual conditional law at the temporal-only endpoint

Use the actual compact connected group and faithful unitary
representation with normalized trace, original periodic lattice
with spatial size and time period polynomial in 1/a at each
fixed physical period p, beta=O(log(1/a)) on the BA91 calendar.
Let T be ALL raw temporal links. At s=0 condition on T.
Each spatial link e has its complete time history, independent
of other spatial link histories conditional on T, because
each temporal plaquette belongs to exactly one such history.
The temporal gauge change at fixed T is a product Haar
bijection, making each spatial history a central Markov
convolution chain with an actual twisted closing step.
Choose the gauge seam in a blank arc; the twist on e is
tau_e(x)=h_tail x h_head^{-1} (up to orientation convention).
It preserves Haar. The normalized central convolution kernel
k_beta is exp(-beta d)/z_beta. Its scalar factors cancel in
the conditional normalizers, not in an independently chosen
thermal partition. T retains its actual original marginal law,
including every twist-dependent spatial-chain normalization.
This is a conditional change of coordinates, not a removal of
the temporal holonomy or a claim of independent T.

BA66 gives m=ceil(sqrt(beta)), inf k_beta^{*m}>=delta_beta
with delta_beta=exp(-C_G sqrt(beta)) after weakening the constant,
and ||k_beta||_infty<=C_G beta^(dim G/2). By writing
k_beta^{*m}=delta_beta+(1-delta_beta)q with q a probability
density and using bilateral Haar convolution,

 ||k_beta^{*n}-1||_infty
 <= (1+||k_beta||_infty)(1-delta_beta)^floor((n-1)/m)
 =: epsilon_n.

For fixed physical gap c>0, n>=c/a this is O(a^K) for
every K, uniformly in transported endpoints. Indeed
(n/m)delta_beta grows faster than every power of log(1/a).
No uniform isotropic convolution factorization imported.

## AS2. Uniform actual two-window comparison

For disjoint nonwrapping time intervals I,J on the same
periodic history, both gaps g1,g2 between the intervals
at least c/a, fix the above gauge seam in one gap.
For one spatial link the conditional joint I,J window law
given T has density relative to the product of two open
stationary Haar-start convolution chains

   k_beta^{*g1}(x_Iend^{-1} x_Jstart)
   k_beta^{*g2}(x_Jend^{-1} tau_e(x_Istart))
   / Z_e(T),

where the assignment of the twist to the second gap is by
the seam choice; orientations may be reversed consistently.
Here Z_e(T)=int k_beta^{*N}(x^{-1} tau_e(x)) dH(x).
The two gap factors follow by integrating every intermediate
link with Haar, the denominator is the original one-link
conditional partition. With eps=epsilon_min(g1,g2) and
eps<1/2, Z_e in [1-eps,1+eps]. Thus the density is between
(1-eps)^2/(1+eps) and (1+eps)^2/(1-eps).
For M spatial links conditional independence gives the
same bounds to power M. Equivalently the joint density
ratio differs from one by at most Delta=exp(C M eps)-1,
for an absolute C, hence superpolynomial at fixed p.
Reference law = actual T marginal times two independent
open stationary window ensembles in the T-aligned frames.
It is an auxiliary comparison ONLY at s=0, not a different
partition or an independent-temporal approximation at beta.
Literal gauge-invariant marks and spatial plaquette scores
whose time supports lie within one window become functions
of that window independent of T after alignment. Include
both endpoints of every temporal plaquette/path in its
window; no crossing of the seam by a marked insertion.

## AS3. Uniform projection of complete spatial histories

For deterministic S of spatial links, set Q_S=sigma(T,
all complete raw spatial histories of e in S).
T is included, so Q_S is the same information after the
T-dependent alignment. For bounded literal gauge-invariant
F,G supported in the separated windows, at s=0 their
conditional predictors under Q_S depend only on T and
the selected link histories restricted to their respective
windows. This is because unselected complete histories
are independent of selected ones conditional on T.
Consequently one may compare the two predictors on the
finite window carrier with Q= sigma(T, selected windows),
without silently throwing away conditioning information.

Under the auxiliary product-window law the two predictors
depend only on the corresponding selected window, not T,
and are independent. Their covariance is exactly zero.
The density ratio of AS2 bounds the marginal ratio and
the conditional ratio (divide two quantities in
[1-Delta,1+Delta]), uniformly in the selected values.
For Delta<1/2 each predictor differs from the corresponding
reference conditional predictor by <=4 Delta times its
sup norm. Comparing product and mean terms under the
actual Q marginal then gives

 |Cov_0(E[F|Q_S],E[G|Q_S])|
 <= C Delta ||F||_infty ||G||_infty

with an absolute C, uniformly for every deterministic S.
No count of possible subsets multiplies this bound.
This is stronger than a full-anchor cancellation in this
particular compatible history filtration; it is not
asserted for arbitrary nonlinear retained fields or
conditioning only SOME temporal links. It also holds for
S empty (conditioning T) and all spatial links (full law).
Use actual BA91 polynomial fixed-smear caps; separate
real/imaginary parts with the literal reflected adjoint.
The comparison is for separated cross pairings, not
unseparated diagonal variances.

## AS4. All fixed labeled spatial-score jets

Let n>=1 fixed. Select n literal bounded spatial normalized
trace plaquette insertions A_i, with possible repeated
labels/locations and |A_i|<=1. Start with fixed disjoint
mark time supports I_F,I_G with both physical blanks
positive. Among the n score times choose a gap between
successive occupied times in each of the two blank arcs,
each of length at least (blank length)/(n+1) minus two
lattice steps. These define two enlarged windows, each
containing one mark and its allotted score insertions,
separated on both sides by macroscopic gaps at fixed
n,p. No count of score tuples is hidden in the per-tuple
window estimate. Apply AS2 with c depending on n,p.

For complex labeled parameters z=(z_1,...,z_n) put
V=sum_i z_i A_i, base law mu_0, and Q=Q_S. The actual
normalized projected covariance has the analytic expression

 R_Q(z) = [ E_0( Z_F Z_G / Z_Q ) ] / Z
               - E_0(F exp V) E_0(G exp V)/Z^2,

 Z_F=E_0(F exp V|Q), Z_G analogous,
 Z_Q=E_0(exp V|Q), Z=E_0 exp V.

For real z this is exactly the covariance of the two
moving normalized conditional means under the tilted
original law. It includes BOTH moving marks and the
actual marginal likelihood. Because the tilt uses only
the two windows, the Q conditional integrals may be
computed using T and the selected window variables:
unselected histories at the base are independent of
selected complete histories given T. This also applies
to the reference conditional integrals.

On |z_i|<=1/(8n), |V|<=1/8, |exp V-1|<=exp(1/8)-1<1/4.
All conditional/global denominators of BOTH laws have
modulus >=3/4. By AS2–3 and boundedness, each conditional
moment, global moment and marginal density comparison
is O(Delta) with the relevant mark sup caps. Subtract
the displayed rational expression using these denominator
lower bounds. This gives uniformly on that complex polydisc

 |R_Q(z)-R_ref(z)| <= C Delta ||F||_infty ||G||_infty.

Under the auxiliary law, the tilt factors across the
two windows and does not involve T in the aligned
coordinates. Conditional expectations on the two
selected windows therefore still factor, for complex
as well as real z (the denominators are nonzero).
R_ref(z)=0 exactly. Cauchy's integral formula in the
n labeled variables gives

 |partial_1 ... partial_n R_Q(0)|
 <= C (8n)^n Delta ||F||_infty ||G||_infty.

This argument needs no complex analytic continuation
in the original group fields. The bounded finite-cutoff
tilt is analytic in the finite list of couplings only.
n=0 is AS3. To recover d_s^n at zero for the full
spatial Wilson restoration sA, sum over the n labeled
plaquette insertions, including repetitions. There are
at most polynomially many for each FIXED n. Consequently
for every fixed n and K,

 sup_(deterministic S) |d_s^n Cov_s(E_s[F|Q_S],
                  E_s[G|Q_S])|_(s=0) = O_(n,K,p,F,G,Ggroup)(a^K).

The sup refers to the deterministic complete-history
inventory only, not all random Q. F,G are fixed raw
calibrated marks throughout restoration, as BA93.
No estimate for n growing with mesh or p. This includes
the original full covariance when S is the whole inventory.

## AS5. Direct consequence for TG177 and exact limitation

Take the deterministic filtration Q_0 trivial,
Q_1=sigma(T), and subsequently add complete spatial
histories in deterministic blocks. All fields are fixed
as s changes. For a centered cross-pairing filter T_filter
encoded by symmetric off-diagonal entries (each actual
literal pair separated as above), the signed innovation
shell value is the difference of its two projected
covariances. By AS3–4 its signed value and every fixed
derivative at zero is superpolynomial. Any deterministic
subset of shells has polynomial count; their signed
sum and fixed derivatives at zero are paid. Thus OS5
on these compatible history filtrations has, in the
ordered inner limit, the exact upper/negative credit

 int_0^beta sum_(k in I) R'_k(s) ds
     = Tr(T_filter Gamma_I(beta)) - o(a^K)

where the last signed error is bounded in absolute
value by O(a^K) for each K (equivalently +O(a^K)).
Do NOT replace the signed beta endpoint by its positive
part prematurely; the separate PSD anchor
Tr(T_- Gamma_I(0)) need not be small. The improvement
is that the *signed* anchor is paid without separately
bounding it by a PSD variance. For a finite signed
filter any pair-specific seam/window coordinates are
only evaluation devices; the actual filtration is
defined in raw links and does not change.

At each fixed p this vanishes before the late period
limit and so is also paid relative to the positive
hypothetical witness denominator D_j at its ordered
scope. The full-history endpoint can be used directly
(no private conditional remainder when Q is full);
if using BA93/TG95 to omit private history, only use
the result for compatible literal fields and do not
assume an arbitrary augmented grid preserves the
BA93 collar factorization. The original BA94 complete
anchor and private response stay paid on their
already-admitted scope. This new calculation does
not displace the selected retained-grid route.

Crucially the fixed-order jet result is NOT a continuation
to s=beta. For example a family of positive two-point
Gibbs laws with P_s(1)=exp(sM)/(exp(beta M)+exp(sM))
has every fixed derivative at 0 exponentially small
in beta M (up to fixed powers of M), but P_beta(1)=1/2.
Uniform fixed-order smallness at zero, even to all fixed
orders, does not give a uniform Taylor radius or
summable Taylor bound on the restoration interval.
TG96 weak interval, TG170 massless singlet, TG177 slow
positive transfer and Maxwell controls retained.
The actual complete interacting isotropic signed
endpoint/collective margin remains open. This is
partial payment inside L5.a and a precise scope
restriction on a weak-anchor Taylor strategy.
No new mandatory gate. L5.b/c and both Clay flags
unchanged; source/field/group and acceptance scope
as in the controlling cut.

## AS6. Executed evidence and formal boundary

Available JavaScript runtime, exact BigInt rationals:
- scripts/check_ym_temporal_anchor_shell.js: 915 assertions,
  actual finite twisted Z2 product-chain window marginals,
  exact two-gap likelihood, conditional history projections,
  shell telescoping and slow-transfer controls; committed
  blob 8040b08669f632ff6779c0160e1b87e46eeb03a2.
- scripts/check_ym_temporal_anchor_jets.js: 3168 assertions,
  labeled squarefree jet algebra, exact conditional
  denominator inversion, factorized zero jets and
  perturbed finite controls through order three;
  blob 908244639c06add5f2ed2e4012cb0ff08c452f7d.

Both committed blobs fetched byte-identical to executed
source. Total 4083 exact assertions. The first is a
finite twisted-group comparator, the second a finite
probability algebra comparator, not numerical or
continuous Wilson integration. Lean source written for
scalar density/anchor arithmetic only, no kernel replay,
CI, master mutation or independent acceptance.

## AS7. Growing-order anchor payment and exact remaining strong return

The proof of AS4 is quantitative in n, not just pointwise.
Fix 0<gamma<1/2 and N_a=floor(a^(-gamma)) in fixed reference
length units (use a dimensionless mesh). At fixed physical
p and fixed mark windows, each of the two blank arcs has
length at least c_p/a. For every n<=N_a the largest gap
on each arc has length at least c'_p a^(-1+gamma)
for sufficiently small a; subtracting two lattice steps
does not change this assertion. The AS1 exponential
minorization therefore gives, uniformly in these n,

    eps <= exp(-a^(-1+gamma+o(1))).

Here beta=O(log(1/a)), m=ceil(sqrt(beta)) and
delta_beta=exp(-C_G sqrt(beta)) imply m^-1 delta_beta
=a^(o(1)) (or bounded below by this order if beta bounded).
The prefactor 1+||k_beta||_infty is polynomial in beta.
The constants in the AS2 two-window density comparison
and AS4 small-complex-polydisc rational comparison are
absolute: ||exp V-1||<=1/4 and denominators >=3/4
hold with the radius 1/(8n), even for varying n.
No local cumulant constants of uncontrolled order enter.

Let P_a be the number of spatial plaquettes. M, P_a
and fixed raw mark caps grow at most polynomially in
1/a on the actual fixed-p source calendar. Consequently
the derivative bound after summing labels is

    |R_Q^(n)(0)| <= C B_F B_G (8n P_a)^n Delta_n,

where Delta_n<=exp(C M eps_n)-1 and n=0 uses AS3.
For 0<=n<=N_a the logarithm of every prefactor on the
right is O(a^(-gamma) log(1/a)). Choose any
gamma<xi<1-gamma. The negative logarithm of Delta_n
dominates a^(-xi) by a factor tending to infinity.
Thus for sufficiently fine mesh, uniformly for n<=N_a
and deterministic S,

    |R_Q^(n)(0)| <= exp(-a^(-xi)).

In particular the finite Taylor polynomial
sum_(n<=N_a) beta^n R_Q^(n)(0)/n! is superpolynomially
small: its absolute bound is exp(beta-a^(-xi)).
The same holds for finite signed separated filters and
deterministic polynomial-count shell subsets, after
weakening xi within the stated interval if needed.
There is no assertion of an analytic disk reaching beta.
The original full real interpolation is smooth at every
finite cutoff. Its exact Taylor formula with integral
remainder therefore yields

    R_Q(beta) =
      sum_(n<=N_a) beta^n R_Q^(n)(0)/n!
      + (1/N_a!) int_0^beta (beta-s)^(N_a)
                              R_Q^(N_a+1)(s) ds.

In the mesh-first limit the complete endpoint equals
the high-order interacting return in this exact sense,
not a truncation of it. The proof does not estimate that
remainder. A proof based on finitely many perturbative
score insertions, or even this growing number, cannot
supply the missing relative sign merely from their
smallness. This is a direct limitation on a particular
restoration proof strategy, not a new compulsory high-order
criterion: direct original P.408/BC5 remains primary.
No uniformity in simultaneous p(a) or shrinking mark blanks.
No new physical positive margin or Clay flag promotion.
