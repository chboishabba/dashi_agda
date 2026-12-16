# P.26 — actual retained strata, signed generated interaction and mark normalization obstruction

7 December 2026. Johl Brown / DASHI, JMD/meta-introspector provenance separately retained. Entry #1557 f73b8d4d437d53c8265e75b09f4168c94bb3348b, base c67d5d0e. Rechecked #1536 4a6e4cca, #1444 9e51dfa5, #1559 df9a5729, #1567 c2d3a77a, #1291 e637a9a2 metadata; reopened actual P.17–18, P.24–25, slab §25 and all-depth §56, ledger §36/57 (not an exhaustive transitive audit of all branches). Retain original Wilson/Lüscher/Bałaban and Paper 0 signed gradient midpoint attribution, BBLR v7 (Bhattacharjee, Bhattacharya, Lockwood, Romanov), https://hexagonmath.org/2610.00341v7. Classical Dobrushin comparison and coupling, conditional variance, Haar gauge fixing, log-partition differentiation and Markov bridge conditioning are prior art; see Dobrushin, The description of a random field by means of conditional probabilities and conditions of its regularity (1968), and Rebeschini & van Handel, Comparison Theorems for Gibbs Measures, J Stat Phys 157 (2014), 234–281. The actual periodic retained stratum construction, quantitative incidence comparison and explicit obstructions below are DASHI's source-specific application. The later Bhattacharjee, Lockwood, Romanov, Sessford et al. single-scale criterion v3 (doi:10.20944/preprints202611.1282.v3, November 2026) still states the uniform physical-box thermal pressure as a premise; reviewed abstracts/release pages, not imported as a proof. No external theorem or reviewed A/C scope promoted.

## 1. Actual induced interaction graph, with bounded physical block degree

Use the final retained raw-link separator S of P.25 on original periodic base axes of lengths L_i>=n, with at least two plane positions in each axis and maximal gap d>=2 (take the P.25 n_0/12 choice for d). For each axis partition its bases into singleton retained planes and open intervals between consecutive planes, including the possibly short wrap interval; discard empty intervals. Define a stratum as a product of four such sets with at least one singleton-plane factor. Group all four outgoing raw-link coordinates at each base in the same stratum. These are disjoint blocks A_i partitioning S. Every stratum lies in a box of side <=d+1 in original base units (use this conservative bound), and every closed cell contains at most 3^4-1=80 strata. A stratum with k plane coordinates belongs to at most 2^k<=16 closed cells. Original plaquette bases x,x+e_i,x+e_j lie together in at least one closed cell: in each axis choose the closed interval containing the adjacent pair if present, otherwise any containing the singleton. Assign every retained-only original factor to one such cell without duplication. Each generated cell factor Z_B of P.24–25 has actual retained neighbour support contained in that closed cell. It follows that a factor shares a stratum with at most 16*79=1264 distinct other strata. A factor may have many microscopic coordinates but the degree of this physical block graph does not grow as a->0. This is an actual statement about the induced original measure, not a small-interaction estimate.

Gauge invariance of each generated factor follows by applying the original arbitrary site gauge to all its variables and changing integration variables for the eliminated links (Haar invariant). Consider its retained-edge support graph, including endpoints even when they lie outside the retained base set. Any leaf edge can be dropped from that factor exactly: rotate the leaf vertex alone to send its edge value to identity, leaving all other retained edge values in that factor fixed. Iterate until no leaves remain; this removes gauge-tree appendages without estimating their weights. If an entire component is a tree the factor is constant on that component. This does NOT remove every graph bridge. A bridge joining two cyclic components can carry their relative holonomy orientations. Explicit compact-group counterexample: SU(2), a=c=diag(i,-i), with bridge b. The invariant Re tr(a b c b^-1) equals -2 for b=I and +2 for b=[[0,1],[-1,0]]. Under independent vertex gauges g,h, a->gag^-1, b->gbh^-1, c->hch^-1, so this is genuinely gauge invariant. Thus forest gauge fixing of a bridge must simultaneously transport the cycles, not erase its value with other coordinates held fixed. This is also why endpoint coherence cannot be used to erase intermediate nonabelian orientation. Actual P.25 factors, their leaf reductions and joint gauge-covariant charts preserve physical tests; no separate ghost modes introduced.

## 2. Physical-scale retained cube comparison on actual stratum refreshes

On the literal induced law mu_S let E_i be conditional projection onto all retained variables outside A_i, and L_str=sum_i(I-E_i), rate one per block. For a cube V of side n let P_V^S condition on retained variables outside V. If A_i subset V, ||f-E_i f||²<=||f-P_V^S f||² by inclusion of sigma fields. Let K bound the number of whole strata contained in any V. For the actual plane spacing d except the one short seam gap, an n-side cyclic interval meets at most ceil(n/d)+2 plane positions, and at most that many plus two open intervals; the conservative

    K=(2 ceil(n/d)+7)^4

bounds the four-dimensional tag combinations. For n<=L_i and n>d each stratum is contained in at least (n-d)^4 cube translates by the enclosing-box incidence argument P.80. Summing the preceding individual comparisons with the actual number bound gives

    E_n^{mu_S}(f) >= ((n-d)/n)^4 K^-1 <f,L_str f>.       (P.93)

Unlike summing arbitrarily many microscopic one-link variances, K is bounded independently of a when n/d stays bounded (choose d=floor(n_0/12), n=n_J as in P.25 for sufficiently large n_0). No independence between strata assumed. If a uniform stratum refresh gap g_*>0 were proved, P.93 and P.92 would give actual original fixed-physical cube BP with floor >=(1/16) min(1,((n-d)/n)^4 g_*/K). The reduced g_* is the still-unproved interacting physical margin. This geometry allows estimates on entire face/junction blocks, not per-microscopic-link row sums.

## 3. Exact signed generated-factor cross response and why the naive proof fails

For two distinct strata i,j and the other retained values fixed, denote by s_00,s_10,s_01,s_11 the four configurations formed by two choices of each stratum. Write the actual induced log density (up to its single constant) as sum_gamma log Z_gamma over generated cell factors and original retained-only factors. Define

    Xi_gamma=log Z_gamma(s_11)+log Z_gamma(s_00)
                 -log Z_gamma(s_10)-log Z_gamma(s_01).

Only factors sharing both strata contribute. For each actual generated cell factor, let S_ab(U) be the original negative log weight at s_ab on the same eliminated compact Haar carrier. Interpolate the four literal actions bilinearly:

    S(u,v)=(1-u)(1-v)S_00+u(1-v)S_10+(1-u)v S_01+uv S_11.

The positive conditional integral Z(u,v)=int exp(-S(u,v)) dH has exactly those corner partitions. Finite-cutoff compactness justifies differentiation and gives

    Xi_gamma=int_[0,1]^2 [-E_uv(partial_uv S)
                   +Cov_uv(partial_u S,partial_v S)] du dv.   (P.94)

The mixed direct derivative involves only original rows meeting both changed strata, since rows depending on at most one of the two choices cancel. All cross-component interior response is the actual signed conditional covariance of the first scores on this same cell. The formula includes arbitrary rough boundary values and the original factor multiplicities; no smooth global coordinate chart or quadratic truncation. This connects the existing §36/56 generated score and §57 incoming connected cochain constructions to the actual physical separator blocks. Fixed-J bounds cannot be substituted at growing physical depth. This interpolation of positive conditional weights is not a new continuum theory.

Let Theta_ij be the supremum of |sum_gamma Xi_gamma| over the original four boundary choices. It is the oscillation bound of the log conditional likelihood ratio for the update of stratum i when only j changes. The ordinary conditional TV comparison gives

    c_ij <= tanh(Theta_ij/4).                               (P.95)

For completeness, if p/q in [l,h], E_q(p/q)=1, the convex chord bound for |p/q-1| gives TV<= (h-1)(1-l)/(h-l). Maximize this with h/l<=exp Theta and l<=1<=h; the result is (exp(Theta/2)-1)/(exp(Theta/2)+1). Both conditional densities use the actual common product Haar, with normalization constants cancelling in the oscillation. The bound is about a FULL stratum update, not a local gradient.

A sufficient source estimate for g_* is q=sup_i sum_(j!=i) tanh(Theta_ij/4)<1 uniformly. To see this, couple rate-one heat-bath block processes by common clocks and maximal conditional couplings. On update i the mismatch probability is bounded by sum_j c_ij times the other mismatch indicators (change differing blocks one by one), hence the vector of mismatch probabilities satisfies D_i'<=-D_i+sum_j c_ij D_j. Its maximum decays <=exp[-(1-q)t]. For every bounded test, telescope over differing blocks to bound its semigroup oscillation by sum_i osc_i(f) exp[-(1-q)t]. At fixed finite cutoff the prefactor is finite; invariance bounds the centered L2 norm by it. By positivity of the spectral measure of the self-adjoint heat-bath semigroup, an exponent for every bounded test implies no spectral mass below 1-q (a nonzero lower band would contradict the large-t bound). Bounded functions are dense in L2, so g_*>=1-q. This proof uses no uniform bound on the oscillation prefactor, and no discrete spin-space restriction. It remains a sufficient comparison; gauge-invariant sector may have a margin even when raw TV rows fail.

Crucial actual obstruction: replacing Theta_ij by sum_gamma sup |Xi_gamma| is NOT a viable generic weak-coupling proof on these raw strata. On the coarse grid choose an original retained-only plaquette with base on at least three distinct plane coordinates, directions along two of those axes, each preceding a gap of length>=2. All three bases remain on the third plane; the two shifted bases belong to different open strata, also distinct from the initial stratum. Hold the other two link variables fixed at identity, and vary one original link in the initial stratum and one in a shifted stratum. For any nonidentity representation image g, choose identity and g or g^-1 according to the plaquette orientation. Two corners have plaquette identity and two corners have deficit s(g)>0. Its individual log factor cross-ratio has magnitude 2 beta s(g). This can be done for each of the two shifted strata. Thus the absolute factorwise certificate row is at least 2 tanh(beta s(g)/2), which tends to two as beta->infinity. No argument claiming a positive 1-q from that absolute certificate can succeed on this layout. This is NOT a lower bound on the actual mixed cross-ratio after summing the signed generated terms, nor on the true TV coefficient, nor a proof of failure of BP. It is a source-specific obstruction to the naive comparison. The required next estimate is the signed combined cross response in (P.94), after exact gauge-covariant regrouping or larger block updates, OR the original physical §25 relative excitation-response/direct P.45 producer. Do not add a Dobrushin prerequisite to every route. In particular direct retained-only Wilson factors cannot be silently replaced by small generated couplings.

## 4. Exact short-slab marked normalization, and a genuine obstruction to automatic transport

P.24's normalized temporally localized mark is a separate source estimate. On the actual finite positive symmetric Wilson transfer P normalized by its Perron eigenvalue, take a marked interval of s>0 steps with kernel A(x,y) (actual transfer with the mark, not a pointwise field), and remaining blank arc t>0, period L=s+t. Conditional on all exterior links, the exact mark representative depends only on the two complete boundary slices (with endpoint convention as P.17):

    F_rep(x,y)=A(x,y)/P^s(x,y).

The unmarked kernel is strictly positive. Its Euclidean square norm in the actual periodic law is

    ||F_rep||²_{L2(mu_L)}
      = (1/Z_L) int |A(x,y)|² P^t(y,x)/P^s(x,y) dxdy.      (P.96)

This follows directly from the normalized joint boundary density P^s(x,y)P^t(y,x)/Z_L and is valid for complex marks. The norm can therefore be compared to the reflected shorter-period square C_ref=||A||_HS²/Z_(2s) by the exact identity

    ||F_rep||² = C_ref * (Z_(2s)/Z_L)
                     * E_nu_A[P^t/P^s],                 (P.97)

where nu_A is probability with density |A|²/||A||_HS², if A!=0. No shorter-period convergence or uniform ratio bound is supplied. If s=t the ratio is exactly one and P.23/P.24 site reflection is recovered, but two separated short slabs cannot both be antipodal halves of the same period. Equation (P.97) identifies the actual weighted heat-kernel/pressure factor, not an unweighted trace gap. The original P.18 same-period spectral method remains preferable if it avoids this ratio.

Counterexample to inferring this norm comparison from a transfer gap alone: take tensor products of D independent two-state transfers P=[[3/4,1/4],[1/4,3/4]], eigenvalues 1,1/2. The product has the same strictly positive centered gap for every D. For s=1,t=3 take A supported on pairs differing in every coordinate, with value one there (an actual finite bounded endpoint mark A/P, though not a fixed local continuum word). P^3 off-diagonal is 7/16, Z_2 per coordinate=5/4, Z_4=17/16. Then the ratio of squared norms in P.97 is (35/17)^D. Scaling A can normalize the reflected shorter-period square to one without altering this ratio. Thus a cutoff-independent transfer gap and that reflected norm alone do not pay the normalized short-slab comparison. This comparator is not a Yang–Mills counterexample and does not refute a more specialized local calibrated word theorem. The actual marked weighted ratio or direct growing-period signed decrement remains open. Do not insert an unproved Euclidean norm into P.66 or claim the thermal pressure follows from a transfer gap.

## 5. Remaining source obligations and acceptance

P.25 exact nested separator ascent is retained. This tranche concretely fixes the block factor scopes, incidence and source-level signed interaction formula and eliminates a false absolute comparison strategy. It does not supply a tuned positive g_*, actual signed midpoint slope chi or a uniform short-slab mark bound. Next: use original generated signed scores on joint cell factors with gauge transport and multiplicities, test actual cancellations and retained neutral modes before taking absolute values; seek a genuinely positive physical margin on one route only. Stationary §25/P.23/P.25 remains alternative with selected-actor order; P.18/P.45 remains direct periodic target. Reviewed A/C witness retained at assessed scope, OPE replay/native correspondence and exact kernel acceptance separate.

Local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_separator_strata.py: 275394 exact Fraction/integer checks PASS; executed git hash-object 4125aacab3f332bf97a4815497c95154333db219. Tests cover actual periodic 4D strata and plaquette incidence, S3 relative holonomy orientation (not continuous SU2 integration), finite nonproduct spin block conditional comparison, exact TV ratio inequality, direct factor sign counterexample and gapped tensor mark normalization obstruction. No actual continuous Wilson quadrature or tuned mixing constants; no Agda/Lean binary present. Existing Agda Schur owner scalar multiplication and mixed-corner proof body written, no new postulates, kernel unexecuted. No CI/merge/master change, both Clay flags false.


## 15 December — consolidated same-period marked norm disposition

Entry #1589 c3721446c3f4e0103895c31592d9e3dc8ffe24a4, 930 commits,
mergeable at entry. Reuse P.96–97 above, P.22 P.64–66
(YMClayTerminalCubeSplitPhysicalSupport20261207.md), P.66 P.291–294
(YMClayTerminalSelectedPhysicalTraceBand20261208.md), P.67 P.295–299
(YMClayTerminalPhysicalBoundaryInnovation20261208.md), P.77 P.342–345
(YMClayTerminalMassShellAnnulus20261208.md), TG140 OD1–5 and TG143.
Standard conditional expectation, compact transfer, positive spectral
calculus and elementary covariance inequalities are prior mathematics.
Retain Wilson/Luscher/Balaban, JMD, donor, meta-introspector and
reviewer provenance. The same-period identity and calibrated
countercontrol below refine the OPTIONAL physical-cube mark interface;
they are not a claim of new Wilson attenuation.

### A. Raw Euclidean norm is not an automatic UV consequence

The pinned October review
yang-mills-group/YM@55ba9fc36293b3f4d52c6b1f813169a0be76ee98,
submissions/openai-20261028/checks/AcceptanceSpec.lean LeadingTrace,
CombinedAcceptance.lean leading_trace, supplies on its selected
trace actor the positive leading short-distance coefficient

    K_2(x) ||x||^8 log(1/||x||)^2 -> 3 dim(G)/pi^4

(with the equivalent donor uvLog convention). It does not assert a
classical Euclidean composite second moment; its phase/OS pairing is
on zero-diagonal tests. Reuse P.291's actual positive-energy
noncollapse and P.344's matched UV gapped/gapless controls. Do not
infer a common low-energy floor from the positive lattice scale probe.

For nonzero nonnegative smooth compactly supported spatial phi, the
separated sharp-time scalar trace covariance, on the actor where the
above leading law holds, is

    C_phi(t)=int phi(x)phi(y) K_2(t,x-y) dxdy

with any constant one-point subtraction retained. Let
w(z)=int phi(x)phi(x+z) dx. It is continuous and w(0)>0. For
0<t sufficiently small and |z|<=t, w(z)>=w(0)/2, the Euclidean
distance lies in [t,sqrt(2)t], and the leading law bounds K_2 below
by c t^-8 log(1/t)^-2. The volume of this spatial ball is of
order t^3. All other sufficiently small separations have positive
K_2; away from zero the separated continuous kernel is bounded on the
fixed compact integration domain. Thus

    C_phi(t) >= c_phi t^-5 log(1/t)^-2 - C_phi,0 -> infinity.

At ANY finite cutoff, for a literal translation-covariant raw
Euclidean mark h_a centered on the original law, Cauchy gives
|Cov(h_a,theta_t h_a)|<=Var(h_a) (theta_t is a time translation here,
not site reflection). Consequently a family matching the selected
sharp-time separated covariance for each fixed t>0 cannot have a
uniform Euclidean L2 norm. More precisely the ordered limsup of its
variance dominates C_phi(t) for each fixed t, hence is infinite.
This statement requires the actual SAME-actor separated sharp-time
smear correspondence. A selected-phase leading law is not by itself
a uniform lower bound on the phase-averaged UV coefficient, and
the original zero-diagonal distribution theorem does not automatically
admit a sharp-time readout. Do not assert divergence for all time-
smeared path words, all raw contact extensions, or every averaged
law from this argument. It rules out silently inserting the uniform
classical sharp-time norm from the reviewed leading law or OS norm.

On a separately admitted stationary reversible Markov transfer
P, the time-padded one-slice prediction g=P^d(h-Eh) has
||g||_2^2=<h0,P^(2d)h0> and
<g,P^k g>=<h0,P^(k+2d)h0>. Therefore its bounded norm can be
paid by the actual separated stationary moment at a fixed positive
physical padding, with a fixed shift of the correlation that
does not change an exponential rate. This is not identification of
the stationary law with the selected periodic order. P.295 already
gives a bounded short EXTERIOR strip predictor on the actual periodic
law, but it only preserves pairings with tests measurable in that
strip; P.299 retains the joint near/far innovation. Neither licenses
a replacement in all distant pairings.

### B. Exact same-period short-INTERIOR norm identity

Keep the original positive symmetric transfer K and reference measure,
the original marked interval kernel B of length l, all literal
positive pads, and one full period N>2l. Z=Tr K^N. Let

    k=K^l,  J=K^(N-2l),  f(x,y)=B(x,y)/k(x,y),
    M=||f||^2_(original two-endpoint law)
      = Z^-1 int |B(x,y)|² K^(N-l)(x,y)/k(x,y) dm(x)dm(y),
    C=Tr(B* B J)/Z.

B* is the Hermitian adjoint, not pointwise conjugation. C is the
actual nonnegative separated reflected pairing with two length-l
marked intervals and remaining blank arc N-2l. If a width-zero
mark lies strictly inside both literal padded intervals, both
physical blank gaps are positive even at their common join.
Complex and nonsymmetric B are allowed with conjugation on the
reflected factor. Work on the actual three-pin marginal

    d pi(x,y,z)=k(x,y) k(x,z) J(y,z) dm(x)dm(y)dm(z)/Z.

It is normalized by the same original partition, since
int k(x,y) k(x,z) dm(x)=K^(2l)(y,z); integrate J.
Its (x,y) and (x,z) marginals equal the original short-interior
endpoint law because K^(N-l)=J K^l and K is symmetric.
Therefore exactly

    M = C + I,     I = (1/2) E_pi |f(x,y)-f(x,z)|².     (P96.1)

Indeed the two squared terms give M and the cross pairing gives
Re Tr(B* B J)/Z=C. J is a positive self-adjoint operator; its
kernel is positive on the admitted source. At N=2l the same
identity is interpreted with z=y and I=0, recovering P.293's
site-reflection norm. For N>2l the two outer pins are NOT independent
conditional draws; their joint law includes J.

This is an actual same-period alternative to the P.97 shorter-
partition ratio. The missing payment on this OPTIONAL route is the
norm of the joint endpoint innovation I, on the original calibrated
marks. Neither the complete reflected Gram nor suppression of
a remote-only conditional mean implies I=o(C). A uniform absolute
M bound could be sufficient for P.66; it need not be relative to
a vanishing D_j. If using a witness-relative reduction instead,
its actual relative error must be paid. No new mandatory gate.

### C. Stronger physical-clock countercontrol, including a translated difference

The existing P.97 tensor endpoint test and P.299 two-state joint
seam test remain valid. The following single fixed finite
multiplication shape, with polynomial calibration, has an explicit
mesh-first then late-period limit; it strengthens the negative
control against replacing a short-interior norm by a constant
multiple of its same-period reflected pairing. It is NOT a Wilson
model, not evidence against Yang-Mills mass generation, and not a
counterexample to a uniform ABSOLUTE short-slab mark bound.

Let a=1/(4n), n>=3; use orthonormal vectors j,u,v,w on four states,
respectively the sign arrays (1,1,1,1), (1,1,-1,-1), (1,-1,1,-1),
(1,-1,-1,1), each divided by 2. Set

    c=(1-a²)/(1+a²), s=2a/(1+a²),
    u_a=c u+s v, v_a=c v-s u,
    P_a=jj*+(1-4a)u_a u_a*+(1/4)(v_a v_a*+ww*).

It is symmetric stochastic positive definite. In fact
P_a=(1/4)I+(3/4)jj*+(3/4-4a)u_a u_a*;
the absolute offdiagonal product of u_a coordinates is at most
(1+4a)/4, and (3/4-4a)(1+4a)<3/4.
All entries are positive. Tensor with the two-state stochastic
S_a having eigenvalues 1, 1-a, stationary uniform, slow sign z.
The complete transfer K_a=P_a tensor S_a has strictly positive
entries and a common positive absolute gap in physical units:
-log(1-a)/a>=1. Its vacuum is unique. Use the literal multiplication
H_a=diag(1,-1,-1,1)/a tensor diag(1,-1). Its first factor has
vacuum matrix element only in the fast w channel, and slow-slow
diagonal matrix element 2cs/a -> 4; its second factor couples
the stationary and slow sign states. The raw shape is fixed,
calibration only 1/a. The first-factor true stationary autocorrelation
at k steps is (1/4)^k/a². No stationary slow matrix element of the
full multiplication survives from the vacuum at positive physical
times.

Take d=b=n, l=2d+b=3n, N=4np, p>=2 integer. Use the full signed
translated difference H_a at d and d+b; its literal interval
kernel is

    B_a=K_a^d H_a K_a^(d+b) - K_a^(d+b) H_a K_a^d.

It is skew, has zero mean on the full period, and positive pads.
The signed difference removes equal-energy diagonal terms of the
COMPLETE transfer; the second factor supplies a nonzero energy
difference between the surviving thermally excited pairs.
At fixed physical p, first take a->0. Let tau=b_phys=1/4,
L=2tau+b_phys=3/4, and set

    r1=exp(-4L), q1=exp(-4p),
    r2=exp(-L), q2=exp(-p),
    A=exp(-tau)(1-exp(-b_phys)).

All fast contributions to B_a vanish after its positive pads,
despite the polynomial calibration. The first-factor insertion
in either placement tends to 4 r1 uu*. The second-factor signed
difference tends to plus/minus A times the skew matrix with
offdiagonal entries +/-1. Thus the full limiting B is their
nonzero tensor product. The unmarked physical powers at positive
time t converge to jj*+exp(-4t)uu* and to the corresponding
two-state projection sum with exp(-t). At t=L both limiting
kernels are entrywise strictly positive, so the literal finite
sum for M passes to the limit at each fixed p. Evaluate P96.1
without exchanging the prescribed limits:

    M_phys(p)=M1 M2,
    M1=16 r1² (1-q1)/[(1-r1²)(1+q1)],
    M2=2 A² (1-exp(-(p-L)))/[(1-r2)(1+q2)],
    C_phys(p)=C1 C2,
    C1=16 q1/(1+q1),
    C2=A² (1+exp(-(p-2L)))/(1+q2).

The expression for C follows from the trace with B*B; the
expression for M follows by summing the two signs of endpoint
products separately in each factor. Both are positive at every
fixed admitted p. Now p->infinity: M_phys tends to a strictly
positive constant, whereas C_phys is asymptotic to
16 A² exp(-4p). In particular no fixed constant multiplier
M<=c C in the ordered tails follows from positive transfer,
a common positive physical absolute gap, a fixed multiplication
shape with polynomial calibration, positive padded translated
differences, nonzero fixed-period reflected Gram, or the removal
of exact equal-energy static terms. The same-period norm mismatch
is literally I of P96.1. At p=2 the analytic inner limits are
M=0.00280882115, C=0.000225321833 (rounded); at p=8 they are
M=0.00446780637, C=6.02037122e-15, ratio about 7.42e11.
This is an adverse inference control, not a soft physical witness
of the original interacting Wilson theory.

### D. Consolidated BIDI disposition and testing

Forward: P.22's physical-cube finite-speed estimate is supplied
conditional on actual tuned BP and admitted normalized marks;
P.66–67 supply bounded reflected and exterior predictions;
P.77 supplies the full Lorentz annulus reduction, and P.344–345
already prove UV/finite-shell test insufficiency. PM10–16 supply
the original nonlinear Ward response, moving mark and regularized
receiver, and full weak-spatial interval, not a strong-path
collective sign. Backward: TB2–3 need ONE uniform per-G spectral
margin on the actual hypothetical sufficiently slow witness, or
a sufficient original P.408 alternative. Neither the optional
cube BP nor its short-interior mark comparison has been proved
at full physical scope. Do not count either as an extra required
theorem if the original L5 producer is supplied. P96.1 changes
no original source, clock, density, word or receiver.

Rechecked pinned CombinedAcceptance/LeadingTrace/MassLimit source
scope, current portfolio #1567 e3ea16c4 (Pass90 still leaves
the signed stress open), merged #1536/#1557 and open #1444
at the audited metadata scope. No verified new nonperturbative
weak-coupling donor found in these inspected sources. The new
December finite-volume criterion
https://www.preprints.org/manuscript/202611.1282 explicitly leaves
the weak-coupling inequality open in its release abstract. No
full new proof audit of that donor, no adoption/promotion.
Use existing original direct P.408 signed continuous neutral
interaction on the actual selected carrier; stop counting
additional optional norm or spectral algebra as dynamical closure.

Executed local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
Python/SymPy [checker](../../scripts/check_ym_periodic_norm_innovation.py):
290 exact rational assertions, eight floating mesh diagnostics PASS.
Executed blob 48acc5e22c758fabe6baabf82fba0f7cff042c88.
Analytical ordered limits, UV bound and continuous three-pin
disintegration are not certified by floating diagnostics.
Replayed prior local PM14–15 and PM16 checkers: 4683 and 49926
exact assertions, hashes 3fb3baed71e6099b05892edaed93d09c8c96794f
and bccad372b1cf3059ff1a97b4fdbdab1e83c8ea66 respectively.
No new formal kernel claims or scalar facade, no Lean/Agda
executable, CI, master mutation or independent acceptance.
B2/L5 remains OPEN; both Clay flags false.
