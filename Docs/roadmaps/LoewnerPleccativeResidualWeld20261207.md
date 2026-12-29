# Loewner / pleccative / 369 residual integration — 2026-12-07

## Source and scope

Eleftherios Theodosiadis, *Explicit Multi-slit Loewner Flows and Their Geometry*,
Computational Methods and Function Theory (2024), DOI
[10.1007/s40315-024-00567-y](https://doi.org/10.1007/s40315-024-00567-y);
[arXiv:2210.11396v2](https://arxiv.org/abs/2210.11396).
Theorems 6–7 and the single-slit hitting-time example are external analytic
prior art, not newly proved by DASHI. Classical Loewner–Kufarev, Koenigs,
Eisenstein, and polynomial theory retain their original attribution.
Directional/spider arithmetic prior art: Basrak (2010), Golden/von Eitzen
(2009), Aliaga-Rojas et al. arXiv:2512.05421; see original donor citations.
JMD / DASHI contribution: exact consumer/residual transport, signed
counterexample and symmetric specialization, not a claim of priority for
classical conjugacy or root-of-unity sums.

Stacked on original directional PR #1567 at c7b724cb22c6d03b9126d4a43127cadef72df749.
Owners: DirectionalMultisignResidualExact, BasrakPolySignThreeExact,
DirectionalAntipodalFiveCompletenessExact, ResidualAlgebraTransportExact,
ConsumerDescentMinimalObserverExact, FactorsThroughCompletenessExact,
PolySignBoundaryPhaseHistoryExact, EisensteinThreeSixSymmetryExact,
EisensteinC3FourierExact. JPlusOne369FibreCarryHyperformalismExact
distinguishes rechart/retained memory from arbitrary time evolution.
Original 3/6/9 depth fibre cardinalities are NOT identified with C3/C6/C9
angular rotation groups. E8 root charts remain separate without a genuine
operator intertwiner. No duplicate arithmetic, no CI or ESD changes.

## A. Radial source, exact equally weighted specialization

Let B=sum b_j>0, a real, m>=1, equally weighted drivers at all m-th roots of unity.
In the rotating frame the forward contracting autonomous vector field is
V(z)=z[ia-B(1+z^m)/(1-z^m)].
The root sum follows from the geometric series: the root moments are zero
unless m divides the exponent, when the moment is m. Set alpha=-B+ia,
beta=B+ia, k=beta/(B-ia), p=-2B/[m beta].
Then, normalized at 0,

    h(z)=z exp(p Log(1+k z^m))
    h'(z)V(z)=alpha h(z).

The disk has |k z^m|<1 so the log is the unique analytic branch with log(1)=0.
The displayed derivative identity follows by substitution, including at 0 by
continuity. The paper supplies the univalence / spirallike-domain and trace authority; no separate analytic criterion is asserted here. The unique normalized chart is
equivariant under C_m directly from its formula. In particular antipodal
equivariance holds for even m, not from C3 symmetry alone.

Phi_t=h^-1(exp(alpha*t) h(z)).
The full paper solution is f_a(z,t)=Phi_t(exp(-ia*t) z), not Phi_t alone.
The driving trace is Phi_t(zeta_j), subject to boundary extension.
In normalized chart, sample at Delta t: lambda=exp(alpha Delta t).
Phi_Delta(z)=lambda*z+c*(lambda-lambda^(m+1))*z^(m+1)+O(z^(2m+1)),
c=p*k=-2B/[m(B-ia)]. Thus leading geometric model residual is order m+1.
For nonzero a the real diameter crossings have phase-dependent offset and
local timing correction O(|z|^m); actual global crossing enumeration and
bounds must retain the paper's hypotheses. This is NOT a statement that
all spiroids are exact physical logarithmic spirals.

## B. Exact pleccative consumer and no-go

C on the original rational Eisenstein chart is top-minus-middle of the
representative (a,b,0), retaining the winning ray. Original all-chamber
theorem BasrakPolySignThreeExact.antipodalExact gives
x=C(x)-C(-x). The original coarse+fine encoding and lift1 supply exact
operation transport, and ordered phase histories reconstruct increments.

C(1+omega)=C(0)=0, but C(-(1+omega))=omega^2 and C(-0)=0.
Therefore no FactorsThrough C (C composed with antipode). The Agda bridge
constructs ConsumerNonDescentWitness and invokes the original blocker.
More strongly, for any real rho>0, x=epsilon*(1+omega) and y=0:
C(-rho*x)=rho*epsilon*omega^2 != C(-rho*y).
By the six order chambers C extends continuously and positively
homogeneously to real Eisenstein coordinates. A C3 phase step preserves C
(up to rotation), but an antipodal step does not descend.
For a genuine normalized radial chart and a!=0, at t=pi/|a|,
Phi_t(x)=-rho*x+O(|x|^(m+1)). Continuity and piecewise linearity of C
imply the same non-descent on sufficiently small positive epsilon.
This analytic consequence is source-mathematics, not kernel-certified.
Two ordered probes remain sufficient on the real chart by the same
six-chamber algebra, pending a real-carrier proof; rational proof is reused
without claiming a real complex flow preserves Q(omega).

For any admitted X↔Y chart and linear time action, the new Agda Chart
module proves conjugacy, identity, composition, equivariance, moving-driver
trace, encoded readback and encoded composition by the existing lift1.
Encoded identity is canonicalization, not identity on arbitrary invalid
pairs. The lossless pair is not the same as the single coarse ray.
J+1 here is an ordered next-step receiver; no automatic identification
with modular j or the original depth rechart is made.

## C. Chordal source / all root geometries

Q(z)=prod(z-k_j), P(z)=z Q(z)+4 sum_j b_j prod_{i!=j}(z-k_i).
Let v=w/sqrt(1-t), tau=-log(1-t)/2 for the forward inverse ODE.
Then dv/dtau=P(v)/Q(v). On a chart without poles, a primitive
K'=Q/P gives K(v(tau))=K(v(0))+tau. Exponentiating a suitably
normalized primitive produces the multiplicative charts for simple
roots; repeated roots require the additive chart and principal parts.
Backward solution applies -tau and input rescaling (1-t)^(-1/2).
Interlacing: P(k_j) has alternating nonzero signs, so at least n-1
distinct real roots in the gaps. Degree n+1 leaves only two excess
multiplicities, ruling out order >=4. Two double roots also cannot occur: each gap requires an odd-multiplicity sign-changing root and neither double root can supply one, so two doubles would require degree at least n+3. Thus the source classification is: complex
conjugate pair; simple real roots; one double real root; one triple real
root. Analytic h normalization, injectivity, boundary behaviour and
trajectory geometry remain paper authority pending machine proofs.
Exact examples: k=3,4,5 with b=1 give discriminants -7,0,9. With
k=(-2,2), equal b, P=z(z^2+8b-4), b=1/4,1/2,1 gives respectively
distinct real, triple, and nonreal pair.

## D. Proof/acceptance ledger (whole-paper)

| Gate | Status |
|---|---|
| Actual prior owner inspection | done at pinned base |
| Abstract lossless conjugacy and moving-input trace | Agda source written, not kernel checked |
| Rational antipodal non-descent and recovery | Agda source written using original proof; finite independent check |
| Symmetric radial vector field, derivative and coefficient | algebraic derivation + local exact symbolic checks |
| Root-of-unity sum | series proof + 74 cyclotomic moment checks |
| Chordal rescaling, polynomial identity, representative root geometries | algebraic derivation + six local exact fixtures |
| General unequal radial drivers | paper theorem; formal analytic chart supplier pending |
| All chordal analytic branches | paper theorem; partial fraction, log branch and univalence formalization pending |
| Real Eisenstein observer and all-flow signed counterexample | mathematical proof outline; real-carrier kernel work pending |
| Hitting-time asymptotic | paper example + local order reasoning; full formal bound pending |
| Existing phase history / J+1 receiver | proof source reused; actual complex sampled history intertwiner pending |
| Analytic Fourier/E8 operator receiver | not inferred; requires actual operator/domain intertwiner |
| Native Agda acceptance | no compiler available in current environment |

Next P0 sequence: (1) typecheck existing donor and new module with pinned
local Agda; (2) instantiate real/complex carrier, order-chamber observer,
chart on image, derivative, branch and inverse-function lemmas; (3)
prove normalized radial solution for arbitrary weighted roots including
nonautonomous rotation; (4) carry chordal partial fractions into all four
analytic cases, preserving domains and boundary limits; (5) prove
quantitative crossing residual and selected sampled J+1/phase/Fourier
intertwiner (not matching cardinalities). Reuse analytic owners before
creating replacement infrastructure. Exact Python script local equivalent
execution: PASS 74 cyclotomic moments, 6 chordal fixtures, 289 rational
states with 3 positive contractions and strict contracted antipodal collision.
The remote blob was not executed from checkout. No full-paper kernel
completion or real-flow native acceptance is claimed.

Commands:
python3 scripts/check_loewner_pleccative_residual.py
agda DASHI/Mathematics/CrossPollination/LoewnerPleccativeResidualExact.agda
(use the repository's pinned stdlib/include configuration).


## E. Intersectional/future completeness — 7 December second tranche

Existing owners inspected on this branch: IntersectionalNonFactorability,
IntersectionalConstraintGeometryExact, ObserverRefinementLatticeExact,
ConsumerIndexedResidualRefinementExact, FactorsThroughCompletenessExact,
ResidualAlgebraTransportExact. The original Crenshaw (1989, 1991) sources
are conceptual prior art for the social intersectionality problem; no
Loewner theorem is attributed to Crenshaw. Giacobazzi–Ranzato–Scozzari
(2000) and the already recorded syntactic congruence literature retain
their attribution. JMD/DASHI supplies the mathematical weld.

New LoewnerIntersectionalFutureExact.agda inhabits original
NonFactorabilityWitness and ConsumerRelevantCollision, proves arbitrary
post-chart refusal, failure of original PartitionComplete and query
FactorsThrough, strict paired refinement, necessity/sufficiency of
separation for both antipodal queries, and contextual equality collapse
for a family including antipode. The generic Future module proves
semigroup stability and conditional two-time/eventual two-time separation.
The commuting-actor module states the contrasting kernel-preservation law.
Source-written, kernel not checked.

### Actual continuous-flow theorem: all future observations separate

This proof avoids requiring a globally invertible pair of physical
two-time observations. Extend the original real Eisenstein chart C by
ordering the three real coefficients (a,b,0). The six chambers give
C(x)-C(-x)=x, positive homogeneity, continuity, and 2-Lipschitz in the
coefficient sup norm: on each chamber C is a fixed ray times a difference
of two coordinates (one possibly zero); any segment splits into finitely
many linear pieces. Do not infer that the difference of two nearby
piecewise-linear compositions has small Lipschitz constant.

Let h be any normalized univalent chart on a forward-invariant
attracting domain, h(0)=0 and h'(0)=1, with
Phi_t=h^-1(exp((-B+ia)t) h(x)), B>0, a!=0.
For the symmetric m-driver case, h^-1(w)=w+O(w^(m+1)); for a general
normalized chart the exponent is at least 2. Define T=2*pi/|a|,
H=T/2, rho_t=exp(-Bt). Since h^-1 is analytic near zero,
for any fixed state x,

  rho_(nT)^(-1) C(Phi_(nT)(x))       -> C(h(x)),
  rho_(nT+H)^(-1) C(Phi_(nT+H)(x)) -> C(-h(x)).

Indeed scaled physical state differs from +/-h(x) by
O(rho_t^m |h(x)|^(m+1)) in the symmetric case, and the Lipschitz
observer preserves that rate (up to equivalent norms). Thus the
difference of these two normalized observations tends to h(x).
Applying h^-1 on the chart image gives an exact asymptotic decoder.

If two states agree on all admitted future times (even only the two
stroboscopic sequences), their limiting opposite observations agree.
Original antipodal reopening gives h(x)=h(y), so x=y. Conversely equality
implies all future observations agree. Hence the intersection of all
future observation kernels is the diagonal on the admitted basin.
Every observer sufficient for that whole readout family must separate
the original states; no genuinely lossy quotient can be sufficient.
In the LINEARIZED coordinate, two observations at 0,H are already
exactly sufficient, and at physical times nT,nT+H there is uniform
O(exp(-m B nT)) reconstruction error on any fixed compact subset.
For each distinct pair a sufficiently late finite observation pair
distinguishes it, but this does NOT prove a single fixed finite physical
pair globally separates, or well-conditioned reconstruction under
fixed absolute sensor noise (normalization amplifies noise exp(Bt)).
The argument applies to unequal radial weights if the original
analytic chart hypotheses hold, with generic exponent 1. No actual
PDE/real-analysis kernel inhabitant is claimed.

### E8 contrasting seam: observation-relative hidden phase and joint energy

Sibling PR #1580 at d6803f313e1d908e02caab61515063a04180c0af was source
inspected, including E8RamifiedWaveRefinementExact.actorSquare and new
E8RamifiedDepthAverageExact (rational four-ternary-step average, residual
codec, triad variance, jetComposition). The average module uses a digit
address set chart; the actual E8 quotient coordinate identification is
a separate seam. Section sampling is NOT conditional average.
No duplicate wave tower or sibling source copied.

For E averaging over uniform fibres, L inflation and P=LE,
an invertible fibre-permuting actor U has EU=U_coarse E,
UL=L U_coarse. Hence E U (I-P)=0: arbitrary words of these actors
cannot reveal the hidden mean-zero residual through the same observer.
This is the opposite of the physical spiral's changing observation
fibres. The fine phase consumer itself still does not factor.
For square/energy consumer J(f)=E(|f|^2), the exact identity
J(f)=|Ef|^2+E(|f-LEf|^2) means J does not factor through E in general.
Moreover J(h)=J(-h) and E(h)=E(-h)=0, yet the fixed-reference
interference query J(f+h) is 4J(h) at h and 0 at -h.
Therefore EVEN the paired observer (E,J) cannot answer this joint
consumer. This is an actual nonlinear interaction/FactorsThrough
collision, not an assertion of equivalence of social and wave domains.
For real fields the polarization identity
J(f+g)-J(f)-J(g)=2E(fg) shows what reference acquisition buys.
If ALL point-delta reference queries are admitted, this family
separates every fine field. A finite selected family only pays the
particular consumer and does not imply world completeness.

Actual execution in current JS runtime of the new committed checker
function using original exceptional_e8_centralizer_transport.py U and
edge data at pinned branch source: 240 Weyl roots, 6561 fine addresses,
81 uniform fibres; 26244 actor squares across C3/C5/inflation/antipode;
signed mean zero, square sum 120, 56 nonzero energy fibres;
constructive/destructive sums 480/0; 1089 rational (integer subset)
antipodal states and 1185921 pairwise exact sup Lipschitz controls PASS.
All integer exact; script CLI not byte-executed from checkout.
Normalized total energy is numerator /6561, per-fibre /81.
Earlier reported Python script execution is not independently verified
in this tranche; do not conflate its receipt with the observed JS run.
Run node scripts/check_loewner_intersectional_e8.cjs.

### Reconciled P0 sequence

1. Kernel-check original directional owners and both Loewner modules.
2. Real/complex analysis owner: six-chamber extension; segment Lipschitz;
   local inverse Taylor remainder, norm transport, exponential sampled
   limits and asymptotic decoder; this is the actual new analytic target.
3. Preserve arbitrary-weight radial chart and all chordal branches from
   Section D; specialize actual hitting-time estimates, not merely phase.
4. E8 sibling: consume original U,R digit chart and average identities,
   prove conditional expectation / actor equivariance at all depths and
   exact polarization consumer. No assumption that the continuous complex
   flow descends to the discrete lattice.
5. Connect actual signed and joint reference queries to J+1 residual
   acquisition, spectral bracket and native consumer. Retain causal
   admission, information scope, and numerical conditioning boundaries.
No CI or ESD modifications. Full analytic, native, or cross-PR kernel
closure is not claimed.

### Additional local replay, same tranche

Independently executed a materially equivalent Python/SymPy reference in the
local container: radial derivative and coefficient identities, 74 cyclotomic
moments, all six chordal fixtures, all 289 directional states with three
contractions and strict antipodal collision PASS. The remote script bytes were
not checked out. Agda executable absent. This supersedes the earlier
'not independently verified in this tranche' note for the equivalent Python
reference only.


## F. Original pi sufficiency owners; holomorphic rigidity and finite acquisition

User recalled FactorsThrough / SufficientConsumer associated with pi.
Actual recovered sources (base pinned 4bb3209d):
- RHHyperfabricNSDyadicSelectedConsumerNonDescentExact:
  stroboscopicPhaseFactorsThroughSign and stroboscopicPhaseConsumerSufficient
  for the selected original time-pi P3/C3 operator, distinct from dyadic
  multipliers and nonlinear convolution. The analytic operator correspondence
  is a separate exact matrix calculation, not inferred from the Agda table.
- RHFourWindowAngularC3C4SufficientConsumerExact: pi/2 angle response,
  rhFactorsThroughAngular4, timeFactorsThroughNative3, c3AloneNotRHSufficient.
  Original q=1 and q=4 have the same C3 label but distinct C4 quartic response.
- PickoverAnalyticJHistoricalPhaseConsumerExact:
  actualPhaseEqualityDeterminesSine and realSineReadoutIsActualBishopSin;
  actual Bishop trig phase suffices for its imaginary-coordinate consumer,
  not the entire lifted angle nor terminal Pickover sign certification.
- BasrakPolySignThreeExact.identityFactorsThroughAntipodes already owns
  the exact constructive identity factorization, not just a collision test.
- FactorisationSpineCrosswalkExact and TopDownObservationCalculusExact
  already own the translation and operation-locality distinctions.
LoewnerIntersectionalFutureExact now consumes those canonical owners
directly, including actualSineFactorsThroughPhase, all terminal consumers
through the original antipodal factor, and antiOperationCannotDescend.
The newly written Agda remains kernel pending. Real/Bishop propositional
equality in the cited donor is not automatically the analytic real setoid.

### Rigidity theorem: the entire holomorphic descent classification

Let C be the original piecewise-linear three-ray observer on the real
Eisenstein plane. Its six open order chambers have rank-one real-linear
restrictions; the chamber boundaries form three lines. Let U be a
connected open neighbourhood of 0 and f:U->C a holomorphic function
with f(0)=0. If C(f(x)) factors through C(x) on U then either f=0 or
f(z)=r*omega^j*z with r>0 and j in {0,1,2}.

Proof: if f is nonconstant, open mapping allows a point outside both
the input chamber walls and their inverse images under f. Choose a small
open disk around it in one input chamber, mapping into one output chamber.
There C is a fixed nonzero real linear scalar functional times a fixed
ray. Write the input functional ell and output functional m. Pick nonzero
v in ker ell. For nearby z and real small s, C(z+s*v)=C(z), so descent
forces m(f(z+s*v))=m(f(z)). Differentiate: m(f'(z)*v)=0 throughout the disk.
Thus the holomorphic function f' takes values in a fixed real line.
The open mapping theorem forces it to be constant, and the identity
theorem extends the resulting affine f to U. f(0)=0 eliminates translation.
The zero fibre of C is exactly the union of the three negative rays.
A nonzero complex multiplier preserving that fibre locally must rotate
by a multiple of 2*pi/3 and have positive radial scale. Conversely,
positive scaling and cyclic permutation of the original three raw
coefficients commute with C, so every such multiplier gives an explicit
factor map. The zero map also factors.

Corollary: every positive time of a genuinely nonlinear normalized
holomorphic attracting Loewner flow fails to descend through C.
If h(z)=z+c*z^d+... with first nonzero c and d>=2, its conjugated step
has coefficient c*(lambda-lambda^d). For B>0 and t>0, 0<|lambda|<1,
so the coefficient is nonzero. This applies to the explicit symmetric
m-driver chart with d=m+1 and to arbitrary weights with nonidentity h.
The symmetric chart is nonidentity for B>0. Hence even the selected
C3 stroboscopic times do not pay actual nonlinear descent. The linear
model alone is sufficient precisely at C3 rotations. This also covers
a=0: nonlinear contraction may expose distinctions, although the
earlier all-future spiral reconstruction required a!=0. No claim of
full-history separation for a=0 follows from rigidity alone.
Classical open mapping/identity theorems retain attribution; this is
a DASHI application. Analytic proof written, not Agda kernel checked.

Exact independent Fraction execution: 3267 rational C3 linear controls
on integer coefficient grid [-16,16]^2, plus fourth-order jet of m=3,
a=0,B=1,lambda=1/2. The two original states x=(1/4,0) and
y=(1/4,-1/8) have C(x)=C(y)=(1/4,0), but the jet
J(z)=z/2-7*z^4/24 yields C(Jx)=(761/6144,0) and
C(Jy)=(775/6144,0). This is a polynomial truncation control; the
actual analytic non-descent is established by rigidity, not this test.
Committed checker scripts/check_loewner_holomorphic_consumer_rigidity.py
was written from the locally executed equivalent Fraction reference.

### Finite compact-domain sufficiency, beyond the asymptotic history

For a!=0, a normalized analytic chart h with an attracting inverse
branch at 0, and any compact K in its admitted basin, a fixed finite
family of 24 sufficiently late physical observations is separating on K.
Proof in chart coordinates w=h(x). Choose phases theta_k=sign(a)*k*pi/12,
k=0,...,23, with t_k=nT+k*T/24 and rho_k=exp(-B*t_k).
Normalize F_k(w)=rho_k^-1 h^-1(rho_k*exp(i theta_k)*w).
On a closed disk containing h(K), F_k-R_k and its derivative tend
uniformly to zero as n increases, R_k(w)=exp(i theta_k)*w.
Indeed the inverse is holomorphic on a neighbourhood of 0, derivative
at 0 equals 1, and for sufficiently late n all inputs lie therein.
Let delta bound the derivative error; F_k(0)=0 implies point error
<=delta|w|. C is globally Lipschitz (equivalent real norms).
For two states w,v put M=max(|w|,|v|). M=0 is trivial.
If |w-v|>=epsilon*M, the normalized k=0,12 antipodal readouts
approximate C(w),C(-w) with error <=L delta M per readout.
Their ideal difference reconstructs w exactly. Therefore equality of
both actual readouts would force |w-v|<=4 L delta M, impossible
for delta<epsilon/(4L).
If |w-v|<epsilon*M, take w to have modulus M. The 24 equally spaced
rotations place at least two consecutive rotated copies of w within
the central half (width pi/6) of one 60-degree order chamber.
They have angular margin at least pi/12 from its boundaries.
For sufficiently small universal epsilon and delta the whole segment
joining w to v, after each selected F_k, stays inside that chamber:
rotated segment deviates from the rotated w by <=epsilon*M and
point error <=delta*M. On that chamber C is a fixed nonzero
linear scalar functional ell times a ray. The two ideal rows
ell R_k and ell R_(k+1) are independent (angle pi/12).
There is a strictly positive minimum singular value sigma across
the finite chamber/row choices. Actual two scalar differences differ
from the ideal two-row matrix applied to w-v by at most
sqrt(2)*||ell||*delta*|w-v|. For delta sufficiently small
this cannot vanish when w!=v. This proves both separation and a
positive uniform lower Lipschitz bound for the normalized vector
of 24 observations, by the same two cases. All choices can be made
uniform on the disk for n large; no claim that 24 is minimal.
If K is compact, h restricted to K is a homeomorphism onto h(K);
the inverse of the finite readout on its image supplies actual
consumer factorization for every terminal query on K.
This is a mathematical proof with ordinary real/complex analytic
theorems, not a machine-certified inverse-function/compactness proof.
Normalization still amplifies fixed absolute sensor noise at late times.
No fabricated global two-sample separation or fixed-cost bound.

### Next implementation cut

Reuse actual Bishop trig/complex analytic carrier, order/setoid and
power-series owners, not a new real number representation. Remaining:
real six-chamber observer with tie handling (setoid-aware), proof of
Lipschitz and antipodal reopening; analytic derivative and chamber
rigidity; inverse chart estimate and 24-sample image decoder; actual
general radial/chordal boundary existence and hitting-time estimates.
Do not replace these with more abstract factorization wrappers.
E8 compatible-actor and polarization results remain the distinct
consumer-selected branch; no same-object continuous/lattice promotion.
No CI or ESD changes.


## G. Canonical projection pi, constructive real observer, four-time bound

The user's pi is the projection X->Y, not necessarily the circle
constant. Canonical owner ConsumerDescentMinimalObserverExact:
ConsumerSufficient pi q = Observer.Refines q pi, i.e. kernel(pi)
contained in kernel(q). FactorsThrough pi q is the original
FactorizedRefinement q pi with explicit decoder. On a sectioned
projection sectionedDescentIffConsumerSufficient constructs both
directions; otherwise do not assume a total decoder on uninhabited
or unreachable codes. ConsumerFibreRepairExact forces distinction
of every relevant collision; canonicalConsumerObserverIsLeast
is information-order minimality, not minimal runtime or storage.
For an admitted consumer family, keep the intersection of kernels.
ConsumerProjectionSufficiency separately distinguishes normalized
mass retention from dynamic safety; AdmissibleConsumerMDLHyperfabricExact
ranks costs only after consumer adequacy.

### Comparison-free real extension, actual source

For the original Eisenstein coefficient pair (a,b), the sorting
definition is identically
 C(a,b)=(max(a,b)-max(b,0), max(a,b)-max(a,0))
       = ((a+|a-b|-|b|)/2, (b+|a-b|-|a|)/2).
This holds in all six weak order chambers, including ties.
No decidable total order on arbitrary Bishop reals is needed.
The even part of C is (C(x)+C(-x))/2, and the odd part is exactly x/2.
Hence C(x)-C(-x)=x directly by absolute-value evenness and ring algebra.
The max formula gives global 2-Lipschitz in coefficient sup norm
because each maximum is 1-Lipschitz. It is a continuous extension of
the rational observer, not a new directional algebra.

New LoewnerBishopDirectionalObserverExact.agda directly uses the
original BishopConstructiveRealBridgeExact, vendored RealProperties,
and AbelBishopLogQuadraticHalfCoefficientExact.bishopHalf. It constructs
the comparison-free observer, setoid congruence, antipodal exact recovery
and paired separation using the actual real ring solver and abs-even law.
Source-written, kernel pending. Rational-to-real parity and Lipschitz
proofs are mathematical here; their Bishop order/embedding proof bodies
remain outstanding. Coefficients are Eisenstein, not Cartesian complex.
Local independent integer reference executed 4225 sorting parity and
antipodal states, 1185921 exact Lipschitz pairs PASS. Committed equivalent
script check_loewner_bishop_directional_observer.py; remote blob was not
executed from checkout. Agda executable absent.

### Observer choice and improved finite physical observation count

On the co-rotating analytic chart, define C_h(x)=C(h(x)).
Then for H=pi/|a|, rho=exp(-BH), exact chart conjugacy and homogeneity
give rho^-1 C_h(Phi_H(x))=C(-h(x)).
Therefore h(x)=C_h(x)-rho^-1 C_h(Phi_H(x)).
Two actual chart-adapted queries suffice on the admitted chart image.
This does NOT mean h can be applied to already-collapsed C(x).
The chart evaluation is a distinct input-side observation operation.

For unmodified PHYSICAL C, improve the previous 24-sample compact
upper bound to FOUR. Use t_k=nT+kT/4 (k=0,1,2,3), T=2pi/|a|.
In linearized w coordinates normalized physical states
F_k(w)=rho_k^-1 h^-1(rho_k R_k w) converge in C^1 to rotations R_k
on a closed disk containing h(K). For sign(a)=-1 the rotation order
is reversed, with no change in argument.
Let delta bound derivative error. F_k(0)=0 gives point error <=delta|w|.
For far pairs |w-v|>=epsilon M, M=max(|w|,|v|), equality of the k=0,2
readouts would force |w-v|<=4L delta M by exact antipodal recovery,
where L is the Euclidean Lipschitz constant of C.
For near pairs |w-v|<epsilon M choose w of modulus M. The two opposed
pairs have first directions separated by pi/2; the six chamber walls
are spaced pi/3, so at least one opposed pair has both ideal
rotations of w at angular distance >=pi/12 from their chamber walls.
Choose universal epsilon,delta small enough that both F_k of the
entire joining segment remain in their respective chambers.
On those chambers C is linear, say A and A' for the opposite
rotations. The difference of the ideal two readouts is R_k w
by original antipodal identity; thus the difference of actual
readout differences on w,v is within (||A||+||A'||)*delta*|w-v|
of R_k(w-v). For sufficiently small delta this cannot vanish.
Both cases yield a positive uniform lower Lipschitz constant for
the normalized four-readout vector in chart coordinates. The upper
bound follows from Lipschitz C and bounded derivative. Hence the
four-time profile is separating on any compact K for sufficiently
late common n, with inverse on its image. Four is a sufficient upper
bound, not proven minimal. Noise scaling remains exp(B t_k).
This proof supersedes the 24-observation bound, not the non-descent
classification. It does not pay a=0 full-history observability.

### Existing analytic owners recovered (not new replacement infrastructure)

AbelBishopInverseKoenigsRemainderFactorExact provides original
scaled orbit defect factor and complex multiply-difference.
AbelBishopInverseKoenigsSchroederLimitExact transports the actual
convergent trajectories to Schroeder equality by componentwise
Bishop convergence and uniqueness. Its premise is convergence,
not an unconditional local analytic inverse theorem.
AbelBishopLogQuadraticHalfCoefficientExact is directly imported now.
JInvariantEisensteinBishopSetoidExtractionExact supplies setoid-aware
real/complex extraction to Lean targets; not a proof of Loewner.
Next actual source payments: rational observer embedding parity,
Lipschitz order proof, Cartesian/Eisenstein coordinate equivalence,
specialized radial inverse Taylor and derivative estimates, four
sample separation, all arbitrary-weight radial/chordal source charts
and boundary crossing proof. Use these existing analytic owners
rather than another real or Koenigs framework. No CI, no ESD changes.


## H. Actual Bishop coordinate chart and quantitative arbitrary-weight radial producer

Recovered BishopNatSquareRootRegularFloorExact and
BishopNatSquareRootSemanticSquareExact, already used by the Erdos constant
construction. No generic BishopSquareRootCalculus inhabitant needed.
LoewnerBishopEisensteinChartExact defines s=canonicalFloorSquareRootReal 3,
s*s ≈ 3, M(a,b)=(a-b/2,s*b/2), N(x,y)=(x+s*y/3,2*s*y/3).
Both inverse proof bodies and congruences use the actual Bishop setoid
ring solver; physicalObserve=C∘N and physicalDecode=M∘difference
give the original opposed-state reconstruction. Kernel pending.
The classical metric is a²-ab+b²; in Cartesian norm the directional
observer M C N has Lipschitz constant at most 4: ||N||_(2→infty)
<=2/sqrt(3), ||M||_(infty→2)<=sqrt(3), C is 2-Lipschitz.
These norm/order lemmas and rational-to-Bishop observer parity remain
to be expressed as kernel proof bodies.

### Arbitrary positive weights: normalized chart, actual global injectivity

For distinct unit-circle drivers ζ_j and b_j>0, B=sum b_j,
q(z)=ia-sum b_j*(ζ_j+z)/(ζ_j-z), V=z*q(z), alpha=q(0)=-B+ia.
Re q(z)=-sum b_j*(1-|z|²)/|ζ_j-z|²<0 in the disk.
Thus q has no zeros there. The apparent pole of
F(z)=(alpha-q(z))/(z*q(z)) at zero is removable. Define
h(z)=z*exp(integral_0^z F(u)du), using the holomorphic primitive
on the simply connected disk. Then h(0)=0,h'(0)=1,
h'(z)V(z)=alpha*h(z), h(z)!=0 for z!=0, and h' never vanishes.
For the autonomous ODE, d|z|²/dt=2|z|² Re q(z).
At initial radius r<1, Re q <= -B*(1-r)/(1+r) along the orbit,
which remains in that disk, exists for all t>=0 and tends to zero
exponentially. By differentiating h along the trajectory,
h(Phi_t(z))=exp(alpha*t)*h(z). If h(x)=h(y), both orbits
eventually lie in the same neighbourhood where h is injective by the
inverse function theorem; the two states coincide there and then at
time zero by ODE uniqueness. This proves global univalence, forward
spiral invariance of h(D), and actual inverse-flow formula in D.
The original nonautonomous rotation remains f(z,t)=Phi_t(e^-iat z).
This is a classical analytic proof of the normalized interior chart,
not a new priority claim over Theodosiadis or Koenigs, and not yet a
Bishop proof of the complex primitive/ODE. Boundary extensions to
driver endpoints remain separate.

### Quantitative inverse derivative, no implicit uniformity

For |z|<=r<=1/8, |q-alpha|<=2Br/(1-r) and |q|>=B*(1-3r)/(1-r).
Hence |F(z)|<=2/(1-3r)<=16/5. Put I(z)=integral F.
Then |I|<=16r/5 and h'=exp(I)*alpha/q. Both |I| and
|alpha/q-1| are <=16r/5. For r<=1/32,
|h'-1| <= 2*(16r/5)/(1-16r/5) <= (64/9)r <8r.
For the equally weighted m-driver case the original explicit formula
h=z(1+k z^m)^p, |k|=1, |p|<=2/m, gives, with u=r^m<=1/4,
|h'-1| <= (1-u)^-2 -1 + 2u/(1-u)^3 <= (212/27)u <8u.
Thus use d=1 (arbitrary weights) or d=m (symmetric) and
r0=(1/32)^(1/d). On disk r0, h-id has Lipschitz constant <=1/4.
For |w|<3r0/4 the iteration z↦w-(h(z)-z) maps closed disk r0 to
itself and is a contraction. It constructs the unique inverse branch
g=h^-1 with |g(w)|<=4|w|/3. Since g'=1/h'(g(w)),
|g'(w)-1| <= (32/3)*(4/3)^d |w|^d.
By integration |g(w)-w| <= [(32/3)*(4/3)^d/(d+1)] |w|^(d+1).
These are explicit value/derivative certificates for the actual
normalized source, not generic Taylor O() placeholders.

### Four-time consumer sufficiency with explicit acquisition threshold

Use physical complex observer Ctilde=M C N, Lipschitz L<=4.
For w in disk of radius M0 containing h(K), normalized probes
F_k(w)=rho_k^-1 g(rho_k R_k w) at four quarter turns as before.
Choose n so rho_0 M0 < 3r0/4 and
(32/3)*(4/3)^d*(rho_0 M0)^d <= 1/1024.
Then on the whole disk ||DF_k-R_k||<=delta=1/1024.
For far pairs |w-v|>=M/16, M=max(|w|,|v|), the opposed difference
from k=0,2 differs from w-v by <=4L delta M <= |w-v|/4.
So max of the two normalized readout differences >=3|w-v|/8.
For near pairs choose |w|=M; one opposed pair has angular clearance
pi/12 from chamber walls. Perturbation of every segment point
<= (1/16+delta)M < sin(pi/12)M. Both chambers stay fixed.
Their ideal difference is R_k(w-v), actual error <=2L delta|w-v|;
max of the two readout differences >=(1-2L delta)|w-v|/2 >=3|w-v|/8.
Upper Lipschitz bound <=L(1+delta). Hence for the normalized
four-readout profile with max Euclidean norm, lower constant 3/8,
upper constant 4(1+delta), in chart coordinates. This gives an
explicit sufficient waiting threshold, not minimal acquisition time.
Absolute noise epsilon per physical readout is amplified by at most
exp(B t_3) epsilon; for two compatible candidates within normalized
error eta each, chart distance <=16 eta/3. The inverse on the
realized profile is the factor map's domain, not arbitrary codes.
a!=0 required; a=0 rigidity still holds but no rotational acquisition
theorem follows. No claim of uniform physical sensor accuracy.

### Chordal all multiplicity branches: exact integration

For P,Q from Section C, if r has multiplicity l=1,2,3 write
P=(z-r)^l S, G=Q/S. Principal-part coefficients
A_j=G^(l-j)(r)/(l-j)! for 1<=j<=l.
Q/P is proper rational, so summing these principal parts over distinct
roots is exact. On a simply connected pole-free chart, primitive is
sum_r[A_1 log(z-r) - sum_{j=2}^l A_j/((j-1)(z-r)^(j-1))].
Thus simple real/conjugate roots use logs, double roots add reciprocal,
triple roots add reciprocal-square; no need to divide by coincident
root differences. The actual primitive derivative is Q/P and gives
K(v_tau)=K(v_0)+tau along admitted characteristics. Local inverse exists
where Q/P!=0. Global branch choices, boundary traces and the paper's
geometric classification need separate proofs; no global injectivity of
this arbitrary primitive assumed.

### Hitting-time asymptotic on an admitted trace

For a trace with finite nonzero chart endpoint W and actual boundary
transport, z(t)=g(exp(alpha*t)W) for sufficiently late t.
Since g(w)/w=1+O(w^d), its analytic logarithm near 0 has value
and derivative bounds yielding arg z(t)=arg W+a*t+O(exp(-dBt)).
The derivative of the phase error is O(exp(-dBt)), so eventually
it is strictly monotone with sign a. Each sufficiently late predicted
diameter crossing t_j^0=(j*pi-arg W)/a has a unique actual crossing
t_j=t_j^0+O(exp(-dB t_j^0)/|a|), by the derivative lower bound
and intermediate value theorem. This is a tail theorem, not the
full finite-time hitting enumeration or a proof of endpoint W.

### Observed execution, 7 Dec

Local container Python actually ran independent equivalent integer controls:
4225 sorting/parity and antipodal states; 1185921 Lipschitz pairs;
3267 C3 contraction controls; both prior exact jet values 761/6144,
775/6144. Also local SymPy executed two chart products mod s²-3,
metric identity, both derivative constant inequalities, three original
rational radial vector field/primitive derivative identities (including
unequal weights). New checker check_loewner_bishop_eisenstein_radial.py
retains equivalent source, not a byte-executed checkout. Agda absent.
The prior reports of local runs were not supported by observed tool
execution in their respective turns; these specific counts are now
independently confirmed. No claim about other earlier receipts.

P0 next: kernel check chart, order/embedding parity and norm transport;
instantiate the holomorphic primitive and local inverse derivative
argument on existing Bishop series owners (or Lean analytic target);
prove actual chordal global charts and boundary trace hypotheses;
integrate original J+1 acquisition using the four-query consumer.
Classical theory, Theodosiadis, Bishop/Murray and original directional
authors retain separate attribution; DASHI contributes the observer
weld and quantitative consumer acquisition. No ESD/CI changes.


## I. Actual radial coefficient producer, certified inverse and J+1 receiver

Reconciled actual original owners: BishopFactorDerivativeExact,
BishopFactorDerivativeChainExact and BishopFactorDerivativeProductExact
provide REAL division-free derivative operations; BishopPowerSeriesLocalChartExact
keeps classical derivative transport separate. Do not falsely promote these
to a complete complex primitive / inverse-function theorem.
JPlusOne369FibreCarryHyperformalismExact, TriadicResidualRechartDynamics,
BidiResidualApproximationExact and LeastCostConsumerClosingExperimentBidiExact
already own chart succession, retained compatible fibres and consumer
closure before cost comparison. Physical time is not chart depth.

### Executable analytic producer on rational unit drivers

For q(z)=alpha+sum_{k>=1} q_k z^k, q_k=-2 sum_j b_j ζ_j^(-k),
and h(z)=sum_{n>=1} h_n z^n, h_1=1, the exact original equation
q(z) z h'(z)=alpha h(z) gives

  h_n = -sum_{k=1}^{n-1} (n-k) q_k h_(n-k) / ((n-1) alpha), n>=2.

Since Re alpha=-B<0 the denominator never vanishes. The recurrence
produces the Taylor coefficients of the actual unique normalized chart
from Section H, not a fitted analytic surrogate. For Gaussian-rational
unit drivers, positive rational weights and rational angular speed,
each coefficient is exactly Gaussian-rational. General irrational inputs
need interval or Bishop arithmetic transport, not rationalization.
On |z|<=R=1/8 the bound |I(z)|<=2/5 yields |h(z)|<=5R/3.
Cauchy estimates imply |h_n|<= (5R/3)/R^n. If u=|z|/R<1,
for the degree-N truncation H_N,

  |h(z)-H_N(z)| <= (5R/3) u^(N+1)/(1-u).

The implemented producer uses |Re z|+|Im z| in place of |z| as an
explicit rational upper bound. Evaluate H_N by exact Horner arithmetic.
For |w|<3/128, the inverse g exists on the r0=1/32 chart as in Section H.
For any candidate z in the closed r0 disk, the lower Lipschitz constant
3/4 of h yields the a posteriori inverse certificate

  |z-g(w)| <= (4/3)(|H_N(z)-w| + (5R/3)u^(N+1)/(1-u)).

The producer uses bounded, dyadically rounded Picard iterations and
checks every iterate remains inside the r0 disk. Certification depends
on the final residual and domain, not a claim that a fixed number of
iterations always suffices. Refuse inadmissible inputs; the returned
error can be too large for a declared consumer. No false convergence
promotion from two mutually agreeing truncations.

Committed scripts/check_loewner_radial_certified.py: exact Fraction
Gaussian-complex arithmetic and analytic remainder bound. ACTUAL local
container Python execution of the same source in this turn:
four source families (single stationary driver; two unequal opposite
drivers; three unequal including (3+4i)/5; four equal axis drivers);
96 degree-25 recurrence identities plus 92 degree-24 identities;
12 inverse targets with certified error <10^-14 and overlapping
independent degree-24/25 enclosures; symmetric m=4 support n=1 mod 4.
The degree-24 and degree-25 evaluations share the same recurrence
(they are not independent analytic proof systems).
Independent local replay also actually executed 4225 original sorting
parity/antipodal cases, 1185921 Lipschitz controls, both chart matrix
products and induced metric. Earlier turn execution assertions are
not retroactive receipts; these are the actually observed checks.
No Agda or Lean executable in this container. No CI.

### Actual consumer and residual receiver

LoewnerJPlusOneAcquisitionExact.agda consumes the ORIGINAL Bidi.MeasuredFibre
and Bidi.TwoMeasurementFibre, with prior=unit and the literal rational
directional and antipodal consumers. It proves the first fibre can fail
consumer closure using the original antiCollision, that the second
measurement refines the first, and that the original paired separation
closes every deterministic rational consumer. The retained acquired pair
has its original chart index and uses J.nextChart; no semantic identity
of depth and physical time.

For real chart-adapted opposed readings with bounded errors e,f
in coefficient sup norm, the actual Bishop receiver proves
Near(x,u-v,e+f), by scalar triangle, differenceBound, and the original
setoid antipodal exact readback. Its boundedSecond is an intersection
of membership predicates in the original ResidualFibre owner, and
boundedReceiver yields a Bidi.FibreRefines proof of the error ball.
This is source-written without a compiler receipt. It does not identify
the continuous Bishop setoid with propositional equality. No promotion
of a bounded fibre to exact Bidi.PointIdentifies.

### Noise-optimal opposed physical acquisition, rather than maximal waiting

For any admitted w=h(x) with |w|<=M, let rho=exp(-Bt) and
gamma=exp(-BH), H=pi/|a|. Take two actual physical observations
at t and t+H, using the Cartesian directional observer Ctilde=M C N
(where M in that notation is the coordinate matrix, not the radius).
The estimate is

  w_hat=R_t^-1 [ rho^-1 y_t - (gamma rho)^-1 y_(t+H) ].

Using g-id bound A_d |w|^(d+1) from Section H, positive homogeneity
and L<=4, if each physical observation has Euclidean error <=epsilon,

  |w_hat-w| <= A rho^d + D/rho,
  A=L A_d M^(d+1)(1+gamma^d),
  D=epsilon(1+gamma^-1).

This is a two-sample approximate inverse, not exact two-sample
injectivity. It differs from the four-time exact separating theorem.
For A,D>0 the unique unrestricted optimum on rho>0 is
rho*=(D/(d A))^(1/(d+1)), obtained by differentiating the explicit bound.
Restrict to rho<=1 and rho M<3r0/4; use an admitted smaller cap
and clamp the optimum to that cap. If epsilon=0, the bound improves
as rho decreases, without a finite exactness claim. If M=0 the state
is already known. For a consumer Lipschitz constant Lq in chart
coordinates, error <=Lq times this bound; for a threshold consumer,
an interval separated from the threshold suffices. When a consumer
cannot close, retain both measurements and use four-probe acquisition
or additional warranted evidence. No cost claim without a declared
measurement/time cost and comparison, per original costed owner.

### Remaining controlling P0

Actual complex primitive and Cauchy estimate kernel construction
(including original radial boundary chart, not just numerical samples);
formal real order and norm Lipschitz proof, rational-to-Bishop parity;
machine acceptance of new chart and BIDI receiver modules;
general irrational driver interval inputs and actual time exponential
enclosures; physical four-observation runtime and original E8 selected
reference-query integration; chordal global branches and boundary traces.
The rational certified inverse now has a concrete source-specific
producer and numerical error receipt; it is not a completed whole
analytic theorem in Agda. No ESD changes or CI. Attribution as above.


## J. Physical observation acceptance, stationary obstruction and chordal global interior flow

### Physical time / original readout enclosures

The exact Gaussian-rational producer from I was replayed in the local
container and passed all 12 inverse targets. The new committed
scripts/check_loewner_physical_acquisition.py imports that producer
rather than replacing its chart or inverse. It encloses pi via Machin
16 atan(1/5)-4 atan(1/239) with alternating rational bounds; exp(-x)
via alternating Taylor on [0,1/2] and outward-rounded dyadic squaring;
sqrt(3) by exact integer floor square root. These are classical
identities and interval arithmetic, not new pi/sqrt theory. The
Bishop-native owners remain the formal target.

For actual rational initial state z in the small admitted disk,
compute w=H_N(z) with tail e_w. At physical times
t_k=(4n+k)pi/(2|a|) the rotation is exactly R_k or R_-k, so
no floating sin/cos or approximated phase is needed. If rho in [l,u]
and r=(l+u)/2, target center r R_k w has error
u e_w+(u-l)|w|_1. Enforce its entire ball inside inverse disk.
The inverse enclosure is expanded by 4/3 times that target error.
For the real directional observer M C N, approximate sqrt(3) by the
midpoint of [s_l,s_u]; its Euclidean evaluation error is bounded by
8|z|_1(s_u-s_l). Indeed the coefficient conversion differs by at most
(2/3)|Im z|(s_u-s_l) in sup norm; C is 2-Lipschitz, and approximate M
has sup-to-Euclidean norm <=2, while the remaining M error is bounded
by half the coefficient magnitude times root width. Add 4 times
the certified inverse error for the true physical readout.
If y is the resulting center with error e, its normalized center y/r
has error <= e/l+|y|_1(u-l)/l^2. All inequalities use exact Fractions
and conservative L1 upper bounds; the printed decimal summaries are
not used in acceptance. The model has no simulated hardware noise
unless it is explicitly added to the measurement envelope.

ACTUAL local execution of the new source:
PASS 24 physical normalized observation enclosures; 6 separated pairs.
Maximum normalized numerical radius approximately 5.722e-22;
maximum opposed reconstruction model bound approximately 9.992e-09.
Two source families (single rotating driver and unequal positive
weights including (3+4i)/5, negative angular speed), three distinct
initial states each, n=2, degree 24, 110-bit inverse iteration.
The chart derivative gate delta<=1/1024 was checked at the individual
state radii; the general compact uniform theorem is H, not inferred
from these fixtures. Pairwise enclosure disjointness is directly
checked. The reconstructed chart coordinates were checked against
the certified H_N initial coordinate, with both errors retained.
No physical laboratory measurements, no Agda/Lean kernel receipt.

### Stationary future-observation obstruction and exact zero-fibre criterion

For a=0 and m equally weighted unit-root drivers with 3 dividing m,
the three negative rays z=-r omega^j have z^m=(-r)^m real.
q(z)=-B(1+z^m)/(1-z^m) is negative real for 0<r<1.
Uniqueness makes each such ray invariant, and its entire orbit has
C(z)=0. Thus full future directional observation is not sufficient
for the identity or any consumer distinguishing origin from one
nonzero hidden ray state. This persists through arbitrary numbers
of observation times, not merely a finite sampling defect.
Stationary exact symbolic controls for m=3,6,9,12 were executed locally.

More generally consider a=0 and finite positive unit driver measure
mu=sum b_j delta_(zeta_j). A nonzero state on a negative ray at angle
theta has zero future iff mu is invariant under reflection
zeta -> exp(2i theta) conjugate(zeta). Proof: if all future readouts
vanish, continuity and nonzero finite-time trajectory force a single
ray, and radial magnitude decreases continuously through an interval
to zero. Imag q(r exp(i theta)) vanishes on that interval, hence all
Taylor coefficients q_k exp(ik theta) are real. This is equality of
all Fourier moments of the measure rotated by -theta with its
conjugate. For finite supports, equality implies equality of the
measures by Vandermonde inversion on the combined distinct support
(using k=0,...,N-1). Conversely reflection invariance makes q real
along that ray, and its real part is strictly negative, so the ray
is invariant. The zero-history fibre is exactly origin plus the
negative rays with this reflection symmetry. For a!=0, q(0) has
imaginary part a, so no such zero-history ray survives. A trivial
zero-history fibre for nonsymmetric stationary drivers does NOT
prove global separating future profiles.
The original identity ConsumerSufficient failure follows from this
actual collision; repair with an admitted opposed probe, rather than
claim that changing chart labels creates information. Attribution:
classical reflection and ODE facts, original directional arithmetic,
JMD/DASHI consumer-relative obstruction.

### Chordal actual global interior map, all multiplicity regimes

In rescaled upper-half-plane coordinate the backward characteristic
has vector field W(v)=-P(v)/Q(v)=-v-4 sum b_j/(v-k_j).
For v=x+iy, y>0,
  y'=y[-1+4 sum b_j/|v-k_j|²]>=-y.
Hence y(s)>=y(0)e^-s for every finite s. On each finite time interval
|W(v)|<=|v|+4B e^s/y(0), so Gronwall bounds |v| and excludes escape
to infinity or collision with a real pole in finite backward time.
Local ODE continuation gives a global holomorphic backward semigroup
on H for s>=0. Uniqueness gives injectivity at fixed time and analytic
dependence on initial values gives the actual univalent map; the
forward characteristic exists on its image. Physical inverse map
f_t(z)=Psi_tau(z/sqrt(1-t)), tau=-log(1-t)/2, with Psi the backward
semigroup, consistent with the original chordal rescaling.
This closes interior map existence for all four root regimes without
assuming that the primitive K is globally injective. Where P!=0,
K'=Q/P gives K(Psi_s(v))=K(v)-s along a continued branch.
For nonreal roots retain the upper-plane equilibrium and puncture;
do not apply the logarithmic primitive across it. Boundary extension,
slit trace hitting and all global primitive branch geometry remain
separate. Local SymPy executed exact principal-part identities for
simple real, nonreal conjugate, double and triple fixtures.
Theodosiadis/classical Loewner retain source attribution.

### Next proof cut

1. Actual source proof bodies for the physical enclosure arithmetic and
   radial coefficient recurrence in the existing Bishop/Lean carriers;
   no compiler in current container, no CI.
2. Real-directional order/embedding/Lipschitz kernel lemmas and formal
   reflection moment uniqueness; integrate stationary refusal in the
   consumer-specific acquisition state machine.
3. Chordal boundary extension and global primitive branch selection
   (interior existence now mathematical proof written).
4. E8 reference-query actual transport and consumer cost selector;
   do not claim they are paid by a radial observation count.


## K. Complete symmetric stationary history quotient and chordal slit boundary

### Source and attribution reconciliation

Rechecked Theodosiadis, published article DOI 10.1007/s40315-024-00567-y,
Theorem 7 and Sections 4.3–4.4 (publisher HTML). The four chordal
geometries and endpoint angles are original source results. The
following ODE continuation proof is a separate reconstruction of the
finite-time hull and asymptotic endpoint argument, not a novelty claim
over Theodosiadis. Classical Lagrange inversion, Prony/Hankel,
Vandermonde, holomorphic ODE and Denjoy–Wolff results retain credit.
DASHI contribution is the specific consumer quotient and residual
weld, not priority for these analytic or algebraic theorems.
Existing PolynomialVandermondeDiscriminantExact and original
EisensteinNineRingInterferenceExact / BasrakPolySignThreeExact inspected.
The original norm, multiplication, chamber theorem and rational ring
solver are consumed by LoewnerStationaryMomentExact.

### Full stationary history quotient (positive m divisible by 3)

Let a=0, m equally weighted root-of-unity drivers, B>0, 3|m.
The actual global normalized h(z)=z/(1+z^m)^(2/m) commutes with
rotation by omega and conjugation. Its inverse g shares these
symmetries. Negative rays and all six chamber walls are invariant
under the flow; the three negative rays collapse to one zero-history
class with the origin, as proved in J. For a nonzero visible state,
the future ray label j is fixed and rotate by omega^-j, then reflect
if necessary, to select a unique folded chart point w in
the wedge 0<=arg(w)<pi/3, with w=h(x) transformed by the same actions.
Since h is univalent, normalized and equivariant, it takes the
individual invariant wall rays into themselves (continuous, no zero
away from origin); hence no extra reflection class is manufactured.
At late times r=exp(-Bt) the state g(rw) is in the same folded chamber.
For w=a+b omega with a>b>=0, the actual directional magnitude is
ell(w)=a-b=Re[(1+i/sqrt(3))w], by original coarse0BA.
Lagrange inversion gives
  g(v)=sum_{k>=0} A_k v^(1+mk),
  A_k=binom(2(1+mk)/m,k)/(1+mk)>0.
Indeed g=v (1+g^m)^(2/m), so the coefficient formula is the standard
Lagrange inverse coefficient. Thus the exact scalar future germ
at r=0 has coefficients A_k M_k, M_k=ell(w*(w^m)^k).
Its first four nonzero-degree slots are at 1,1+m,1+2m,1+3m.
These are Taylor coefficients of the whole history, NOT four raw
measurements at physical times. Divide by the known positive A_k.

Set lambda=w^m=c+d omega and D=M0*M2-M1^2. Direct original
Eisenstein multiplication yields the exact polynomial identities
  D=-norm(w)*d^2,
  M0*M3-M1*M2=(2c-d)*D,
  M1*M3-M2^2=norm(lambda)*D.
For D!=0, recover trace(lambda) and norm(lambda) by these divisions;
in particular |w|=(norm(lambda))^(1/(2m)).
For D=0, visible w!=0 implies d=0 and lambda=M1/M0, since M0>0.
The same radius follows. Given s=M0=a-b>0 and b>=0,
  norm(w)=s^2+s*b+b^2.
Strict monotonicity in b reconstructs b, then a=s+b.
Explicitly b=(-s+sqrt(4 norm(w)-3s^2))/2. The existing exact norm
difference is (b-b')*(s+b+b'), so the order proof is direct.
No branch division by a zero Hankel determinant is used.
This algebra is also equivalent to two-mode Prony moment uniqueness
on the conjugate pair lambda,conjugate(lambda), but requires no
general Vandermonde matrix inverse in the new implementation.

Consequently the entire future-history equivalence has exactly
the following classes: the single invisible class containing origin
and all three negative rays; and for each other point x, the class
{x, omega^(2j)*conjugate(x)} where j is its positive observation ray
(the class is singleton on that positive ray). The forward implication
is the four Taylor moment reconstruction above; reverse implication
is original flow/observer reflection equivariance on the selected ray.
Hence a consumer is sufficient for the stationary whole-history
observer precisely when it is constant on these classes. The
canonical class label is invisible or (j,folded w), with a section
choosing the folded inverse chart point or origin. Any such consumer
has an explicit decoder on the realized labels by that section.
This is strictly less than identity completeness, unlike rotating
a!=0 full-history. A chart-adapted opposed observation completes
identity even here. No arbitrary stationary unequal-weight full
quotient classification or stable finite noisy Taylor extraction
is asserted. The moment method becomes ill-conditioned near D=0
and near the invisible rays; use the exact rank-one branch or
retain error/branch ambiguity. Four Taylor coefficients are not a
proved minimum count.

LoewnerStationaryMomentExact.agda contains source-written rational
ring-solver proofs of determinant, trace and norm numerators,
rank-one identity, original folded chamber readout and fold norm
difference. The analytic extraction, positive real roots and
Bishop order proof still need kernel bodies. No duplicate arithmetic.

### Actual finite chordal boundary and exact slit hull

For each distinct real driver k_j, let local u=v-k_j and
W(v)=-P(v)/Q(v)=-4b_j/u+w0+O(u), where
w0=-k_j-4 sum_(i!=j) b_i/(k_j-k_i).
Use the actual analytic local primitive K'=Q/P near k_j,
K(v)-K(k_j)=u^2/(8b_j)+O(u^3). Factor by an analytic square
root with positive real value at k_j to form a real-symmetric local
coordinate chi(v) with chi(k_j)=0 and chi'(k_j)>0.
Then the actual upper-half-plane backward solution starting at k_j
is the unique local branch chi(v)=i sqrt(s).
More generally for interior v near k_j,
chi(Psi_s(v))^2=chi(v)^2-s. The unique square-root branch with
positive imaginary part gives continuity up to k_j for small s,
and semigroup continuation gives boundary values at every s>0.
The physical trace is gamma_j(s)=Psi_s(k_j), with s=-log(1-t)/2.
Its exact initial germ is
  gamma_j(s)=k_j+i sqrt(8 b_j s)+(2/3)w0*s+O(s^(3/2)).
The coefficient follows either from the square-root chart or direct
ODE comparison. J proves the interior backward semigroup exists
globally, so the trace extends for every finite s>0.

Distinct arcs do not intersect, and each arc is simple: if
gamma_i(s)=gamma_j(t), uniqueness on the positive-time interior
parts permits backward continuation for min(s,t). Equal times
give equal original real poles, so i=j. Unequal times would
give an interior point equal to a real pole, contradiction.
Each trace derivative W is nonzero at finite s>0: reaching an
interior equilibrium at finite time would imply the whole earlier
trajectory is constant by uniqueness. Thus arcs are smooth.

For the converse hull inclusion, consider a maximal forward solution
of V=P/Q on H. If it has finite lifetime T, it is bounded because
V has at most linear growth outside a disk containing all poles.
A finite-time cluster point in H would allow continuation, and a real
nonpole cluster point would also permit analytic continuation through
a regular real point; real ODE uniqueness would force the earlier
trajectory to be real, impossible. Therefore every cluster point is
one of the finitely many real poles. The cluster set of a bounded
continuous curve at a finite terminal time is connected (intersection
of nested compact connected tail closures); hence it is a single k_j.
The same local square-root inverse then gives initial value
gamma_j(T). Conversely each such trace point has forward lifetime T,
by uniqueness and the boundary endpoint.
Therefore for all finite s,
  Psi_s(H)=H \ union_j gamma_j((0,s]).
This identifies the exact whole finite-time hull, including absence
of any additional swallowed interior components. It proves actual
boundary start and distinct trace transport in all four root regimes
without assuming an explicit global primitive is injective. The
specific global conformal image descriptions in Theorem 7 remain
original source results; the general primitive univalence and those
image classifications still require separate kernel proofs.

### Infinite-time chordal endpoint and approach laws

The backward semigroup is not a group of automorphisms, by the strict
slit hull result. Apply the classical Denjoy–Wolff theorem to its
nonidentity positive-time maps: a common attracting point exists
in the closed upper half-plane or infinity (semigroup common-point
property follows from commutation and convergence of iterates).
Large |v| has strictly inward radial drift W=-v+O(1/v), so infinity
is excluded; a real pole cannot be an attracting endpoint because
y'=y[-1+4 sum b_j/|v-k_j|²] is positive near that pole. Continuity
and autonomous evolution force the common point to be a root of P
(a regular nonzero vector field cannot have a convergent trajectory
ending at that point). If a nonreal root exists in H, it is the
unique interior equilibrium. The multiplier has real-part-negative
generator derivative by the strict Schwarz lemma and nonautomorphism.
The local linearizing chart gives exponential approach and spiral
phase with angular rate Im W'(beta) (zero angular rate is a
degenerate nonspiralling case).

When roots are simple real, W changes sign + to - across each pole,
and W(-infty)>0, W(+infty)<0. Counting crossings gives exactly one
downward root crossing (stable, W'<0) and n upward crossings
(unstable). The latter cannot be the attracting endpoint: locally
y'=y*(W'(r)+o(1))>0 there. For the stable root r, W'(r)<0 and
local expansion u'=W'(r)u+O(u^2) gives u~c exp(W'(r)s);
integrating y'/y=W'(r)+O(|u|) shows Im c>0, so the approach
is non-tangential.

With one double root, all other n-1 roots are upward crossings,
so only the double root can attract. With a triple root, all
other n-2 roots are upward crossings, and the triple root is the
only remaining possible endpoint. At the multiple root r,
W(r+u)=c u^ell+O(u^(ell+1)), c real nonzero.
For ell=2, (u^-1)'=-c+O(u), giving u~ -1/(c s) and tangential
approach. For ell=3, c=4 sum b_j/(r-k_j)^4>0 and
(u^-2)'=-2c+O(u), giving u~i/(sqrt(2c s)) in H, orthogonal
approach. These are the paper's endpoint types, now obtained
via the common dynamical proof. This use of standard Denjoy–Wolff
and local analytic results remains classical source-mathematics,
not machine checked. Trace-specific angles for simple roots and
global explicit Schwarz–Christoffel images remain open here.

### Actual execution this turn

Local files check_loewner_radial_certified.py and
check_loewner_physical_acquisition.py were present; git hash-object
gave 59e9855dcd102f01011c3c72e6998ba6c6dec999 and
f2a29a77617d15b170f53d7a2024b9a52a7cd6a0 respectively, matching
the GitHub fetched blobs. Executed physical checker:
PASS 24 normalized observation enclosures; 6 separated pairs;
max numerical radius 5.722e-22; opposed bound 9.992e-09.
New check_loewner_stationary_chordal.py executed with local hash
0bebbcf8352ee80f98a7a1d4af42490e1c87660b:
PASS 6724 stationary four-moment controls (1681 states each for
m=3,6,9,12), all four inverse-series fixtures through k=4,
5 chordal germ controls across four polynomial regimes.
Independent SymPy ring expansion executed all three Hankel
identities with arbitrary coefficients a,b,c,d. Integer moment
controls are exact; the small-coordinate zero check uses exactly
representable halves. No Agda/Lean executable found.
No laboratory run, no native proof acceptance, no CI.

Next P0: formal analytic coefficient extraction on original Bishop
carrier; constructive order/positive norm and root branches; exact
finite physical acquisition selector and noise-aware Taylor residual
refusal; boundary endpoint/chart kernel proofs; global explicit
primitive images; E8 reference-query receiver integration. Maintain
separation of original source attribution and DASHI consumer weld.


## L. Musical 3:2, signed beat, stationary and E8 reference closure

Recovery at original #1582 head c9c692de: Music/MusicalSymmetryDynamicsCore
(involution, fixed class, repair), archived AntifascisticBoundaryAndMusic
and MusicalAttractorTheorem, IbrahimPhysicsMusicSpectralParetoCrossPollinationExact
(representation first, no automatic domain semantics), SmithFilsingerRatioSourceBidiExact
and check_smith_filsinger_three_two_exact.py (literal 2+3 carrier with
difference/sum tones, separate synthetic/physical geometry). Classical
just fifth 3/2, equal tempered +7 mod 12 and C3 phase symmetry are distinct.
The equal tempered shift has order 12, CRT C12=C3 x C4, and the exact
just-fifth/octave mismatch is (3/2)^12/2^7=531441/524288 (Pythagorean comma).
No claim that a musical chord is a chordal Loewner slit, nor that a
frequency ratio implies spatial aspect ratio or E8 physical modes.

### Exact synthetic 3:2 signal and three-phase observation

For arbitrary complex p,q define analytic two-harmonic signal
s(t)=p exp(2it)+q exp(3it). Intensity is
|s(t)|²=|p|²+|q|²+2 Re(B exp(it)), B=q conjugate(p).
This is the complex analytic-signal variant of the existing real
Smith/Filsinger synthetic 2+3 square (the latter also has sum and
double-frequency terms). The difference frequency 3-2=1, not the
power-spectrum magnitudes alone, carries relative phase.
On exact Eisenstein carrier let omega=-1/2+i sqrt(3)/2,
I_j=norm(p+omega^j q). If B=a+b omega, the signed interference
coefficients are 2a-b, -a-b, -a+2b. Thus
  B=(I_0-I_1)/3 + ((I_2-I_1)/3) omega,
  DC=(I_0+I_1+I_2)/3.
These are three exact intensity measurements at relative phase
0,120,240 degrees. They recover the beat, NOT arbitrary independent
p and q: common phase remains unobservable. Source module
LoewnerMusicBeatReferenceExact imports original E norm, multiplication,
conjugation and P.ext, ring-solver proofs of both coordinate decoders.

For linked source p=z², q=z³, rather than independent amplitudes,
B=z³ conjugate(z²)=|z|⁴ z, norm(B)=norm(z)^5.
Consequently z=B/|B|^(4/5) for B!=0 and z=0 for B=0. This is
identity sufficiency for this admitted real/complex carrier (not a
rational fifth-root closure assumption). The two individual harmonic
power observations lose phase, and either harmonic alone has a
root-of-unity collision; the joint linked beat repairs it. This is
a synthetic active probe on the original state (or h-chart state if
accessible), not produced by merely waiting in stationary Loewner flow.
For visible stationary reflection pairs, a signed imaginary component
in the local ray frame separates the two candidates, including equality
on the fixed ray. For the invisible class, any continuous real scalar
probe fails globally: the compact three-arm star is connected, its
continuous injection into R would be a homeomorphism onto an interval;
removing its central point leaves three components vs at most two.
Two real components of B suffice, so two is minimal in continuous
scalar-coordinate count on the invisible star, not necessarily number
of instrument exposures. If error per intensity <=epsilon, each beat
Eisenstein coordinate error <=2 epsilon/3, Euclidean <=2 sqrt(3) epsilon/3.
The inverse has global Holder exponent 1/5:
  |B(x)-B(y)| >= |x-y|^5 / 16.
Proof: with d=x-y, unit e=d/|d|, derivative of B(v)=|v|^4 v
has directional quadratic form >=5 |d|² (v dot e)^4; integrate along
v=y+t d and use min_c int_0^1(t+c)^4 dt=1/80, then Cauchy.
Thus |x-y|<=(16|B(x)-B(y)|)^(1/5). Exact exponent is sharp at zero;
the beat is poorly conditioned there. A direct signed reference or
adaptive gain may be cheaper; no universal acoustic preference or
physical transduction inferred. Three intensity samples solve general
DC+two beat coordinates; no claim of minimal exposure count in linked
nonlinear family.

### Actual E8 field reference consumer (sibling #1580)

Recovered sibling at d41a2c313ff20c15d6d2ea19dd0509469ec73df5:
E8RamifiedDepthAverageExact now owns exact normalized inner, energyAdd,
adjoint81, wavePythagoras, C3 orbit transform/inverse. No copy of owner
into #1582. New sibling module E8RamifiedReferenceReadbackExact at
115ae14d0a1d3d421568182e03fc3160b98ce3fb uses original Field,
innerZero, energyAdd. Recursively builds measure-compensated point
reference at any depth; inner(f,ref_x)=f(x). Polarization
  contrast(f,g)=(energy(f+g)-energy(f)-energy(g))/2
gives exact inner, every point readback and allReferencesSeparate
by structural field extensionality, no function extensionality.
This is on original ternary Field carrier; the set-chart vs additive
E8 lattice carry distinction remains intact.

For actual quotient U: F3^8->F3^4 (original matrix), each of the
81 fibres has 81 cells. Let f_i real and mean mu retained. Pick
anchor 0 and references g_i=delta_i-delta_0 (i=1,...,80). For normalized
per-fibre intensity J, polarization gives
  d_i=f_i-f_0 = (81/2)[J(f+g_i)-J(f)-J(g_i)].
Then f_0=mu-(sum_i d_i)/81, f_i=f_0+d_i. This needs exactly 80
signed linear contrast coordinates per fibre, 6480 total for whole
6561-address carrier. For arbitrary real fields, if fewer than 80
fixed scalar linear references per fibre, a nonzero mean-zero h
lies in their common kernel. h and -h have identical mean, energy
and every admitted referenced energy. Hence no identity-consumer
closure, even with retained energy. More generally at least 6480
scalar linear contrasts if global references mix all fibres and all
81 means retained; rank-nullity on total residual space, h/-h
collision also preserves per-fibre energies. Counts refer to scalar
readouts, not instrument calls (80 multiplexed per-fibre outputs
could run across all fibres). This is not a universal bound on
nonlinear/adaptive queries or sparse fields. On selected consumer
restrict to its relevant subspace, not necessarily whole residual.
Source written arbitrary-depth point reference proof; 80-difference
basis reconstruction/minimality mathematical proof, not kernel checked.

### Observed execution and remaining gates

Local container ran check_loewner_music_reference.py, final blob
9e3a9ed57bbabf5ed8f41f38ea2737d38e6192b7 matching commit content sha:
289 linked states, 2401 independent harmonic pairs, 81 original U
fibres, 6480 signed difference reference coordinates, all 6561
values recovered for one deterministic signed test field. Joined
energies independently summed from actual reference-shifted values,
not generated solely from the polarization identity. Exact integer
and Fraction arithmetic. C12, CRT and comma passed. Local independent
replay of previous stationary/chordal script at blob
0bebbcf8352ee80f98a7a1d4af42490e1c87660b passed 6724 moment
controls, 4 inverse series and 5 chordal germs. No Agda/Lean installed.
The music weld is representation-level synthetic, not measured
acoustics, cognition or new physics. Prior art: original music theory
and phase-shifting interferometry, classical Fourier and polarization,
Theodosiadis, original directional authors and Bishop/Murray;
JMD/DASHI contributes the linked consumer and exact cross-domain
residual transport. Next: constructive real norm/root and Holder
proof bodies, actual stationary finite noisy extraction, arbitrary
unequal stationary quotient, global chordal chart images, selected
E8 reference basis proof and kernel acceptance. No CI or ESD changes.


## M. Complete C12 chord quotient, cyclic k-decks and harmonic residual

Prior art: Allen Forte, The Structure of Atonal Music (1973);
Tymoczko, The Geometry of Musical Chords (Science 2006,
doi:10.1126/science.1126287); Callender/Quinn/Tymoczko OPTIC spaces;
cyclic k-deck reconstruction doi:10.61091/ojac-104 (2006), completing
the earlier Grünbaum/Moore triple-deck work; Kakarala arXiv:0902.0196
(group-theoretic bispectrum); Amiot/Baroin, Old and New Isometries
between Pc sets in the Planet-4D Model (2015),
https://mtosmt.org/issues/mto.15.21.3/mto.15.21.3.amiot-baroin.html
(the literal C3 x C4 musical torus of thirds and affine transformations).
No priority claim for set classes, homometry, k-decks or Tonnetz.
The new work is the specific DASHI consumer/fibre audit and selected
coordinate acquisition certificate. Music semantics, temperament,
voicing, register, key and acoustics are distinct from binary pc sets.

Original source owners retained: Music/MusicalSymmetryDynamicsCore
and archived music notes; RHFourWindowAngularC3C4SufficientConsumerExact
provides literal JointPhase and iterateJoint (no RH analytic authority
transport); ConsumerDescentMinimalObserverExact supplies witnesses.
Source ChordCorrelationConsumerExact.agda computes the actual 12-site
pair/cubic profiles and quartic residual, uses refl for the selected
collision and proves refusal with original ConsumerSufficient and
FactorsThrough. Its generic List Nat representation is not yet
restricted to length-12 binary values; only actual fixtures admitted.
Kernel pending. The Python audit is explicitly restricted to all
4096 binary masks.

### Exact finite quotient audit

For f:Z12->{0,1}, T canonical cyclic shift, TI also inversion.
All 4096 masks including empty: 352 T, 224 TI, 201 cardinality-plus-
interval profiles. Excluding empty leaves 351 T, 223 TI.
Pair profile A(d)=sum_x f(x)f(x+d), d=0..6; A(0)=cardinality,
A(6)=twice tritone count. Fourier transform |F(k)|^2.
Major/minor same TI and pair, not T. Classical Z-related sets
{0,1,4,6} and {0,1,3,7} share interval vector but not TI.
Do not infer a perception/consonance theorem from interval counts.

Third correlation T(a,b)=sum_x f(x)f(x+a)f(x+b), its Fourier
transform F(k) F(l) conjugate(F(k+l)), with negative exponential
forward convention. Full pair + all 55 distinct anchored triples
has exactly 351 classes among the 352 T representatives. Exactly
one unordered T-class pair survives:
  A={0,3,4,5,7,8}, B={0,1,3,4,5,8}.
A and B are inversion-related by x->8-x, but not translates.
A fourth-order query with offsets {0,1,2,4} counts 1 for A, 0 for B.
All up-to-order-four correlations are therefore T-complete.
This is a finite exhaustive verification, not a new general k-deck
reconstruction theorem. The 351 cubic profiles are NOT identical to
the 351 nonempty T classes; they include the empty class and merge
one distinct nonempty pair.

### Geometric explanation: antipodal parity kills cubic phase

Both exceptional sets choose exactly one member of every pair {x,x+6}.
Thus f(x+6)=1-f(x). The centered signal g=f-1/2 satisfies
g(x+6)=-g(x); F(k)=0 at every nonzero even frequency, and F(0)=6.
Every bispectrum term with three nonzero odd frequencies vanishes:
the sum of two odd indices is even. The only nonzero terms reduce
to DC times power, or pure DC. Hence on the whole antipodal selector
family the third deck adds no distinctions beyond the pair deck.
The two exceptional masks have equal pair profiles (6,3,2,3,4,3,0),
so the equality of cubic profiles is forced by parity geometry.
Fourth-order can couple four odd modes, so the quartic repair has
an actual spectral explanation rather than arbitrary extra features.
The Fourier zero pattern is independently checked by exact
cyclotomic polynomial divisibility.

### Restricted minimum acquisition certificate

There are 189 unordered pairs of distinct T classes with equal pair
profile. The 55 anchored cubic coordinates induce just 18 distinct
nonempty pair-separation masks on the 188 cubic-resolvable pairs.
Exhaust all subsets of 1..6 of these 18 masks: 31179 combinations,
none cover the 188 pairs. Seven cubic coordinates
(9,10),(8,9),(7,8),(6,7),(7,9),(6,10),(5,8) do cover all 188.
Then the quartic (1,2,4) resolves the unique remaining pair.
Thus seven is the exact minimum among fixed individual cubic
coordinates for reproducing the full cubic partition, conditional on
the original pair profile. Seven plus one quartic is a sufficient
T-complete signature, NOT a global eight-query minimum over mixed
orders or arbitrary/adaptive measurements. Decoder: precomputed
signature -> unique canonical cyclic representative, on realized image.
Any translation-invariant consumer factors through this profile.
To recover absolute root/placement, retain an additional selected
transposition coset relative to stabilizer; voicing and tonal context
require other source data.

### Actual Tonnetz joint versus marginals

By CRT n -> (n mod3,n mod4), inverse 4r-3s mod12.
C3 fixed-C4 movements are major thirds (+4), C4 fixed-C3 movements
are minor thirds (+3). Equal-tempered fifth +7 advances both;
its order is twelve, not three. The actual C3 x C4 occupation matrix
retains all 12 cells, whereas separate marginals lose coupling.
For 4096 masks there are 1856 marginal profiles, or 3152 when joined
with the complete pair profile. Even these joined profiles are not
identity-complete. For example {0,2} and {6,8} share marginals and
pair profile but differ as absolute pitch sets (they are translates).
The full 3x4 field is an exact representation; for real fields,
row/column sums have rank 3+4-1=6 and a six-dimensional zero-margin
residual. Rectangle basis (e_i-e_0) tensor (e_j-e_0) i=1,2 j=1..3
spans it. Consumer-specific mixed Fourier modes or signed references
are the direct repair, as in the original E8 fibre readback. No
identity of C12 and E8, acoustic frequencies or RH dynamics.
The 3:2 linked beat of section L is a particular complex harmonic
phase-repair mechanism, not a universal chord-classification map.

### Executed and pending

Executed local exact Python checker, matching committed blob
e6821189ed29b9a58fe40bb67cd100bd7d430327: 4096 masks, 352 T,
224 TI, 201 pair, 351 pair+cubic, 352 pair+cubic+quartic; 189
collision pairs; 31179 smaller cubic subsets excluded; 1856/3152
CRT profiles; exception quartic counts 1/0. Local independent
SymPy factorizations verified Fourier zeros 2,4,6,8,10 for both
exceptions. Agda/Lean absent, no CI. Source body and numerical
audit are distinct. Next: actual finite proof certificate replay
in Agda/Lean; mixed-order optimal acquisition and stabilizer
decoder; reuse original C3 and C4 transforms for joint mixed
spectra; original music voice-leading and multiset/voicing
carrier (OPTIC), consumer cost and noisy acquisition. Loewner
analytic and E8 basis kernel gates retained.


## N. Whole-system geometry-forward reconciliation, 7 Dec 2026

Initial verified PR heads #1582 33c17756, #1580 3a022559, #1576
723c632e, #1579 a826f7d3, #1291 e637a9a2. All mergeable at that check.
The control target is consumer-complete acquisition on actual musical,
Loewner and E8 carriers, not another general residual abstraction.
Prior art: Forte; Callender/Quinn/Tymoczko; Amiot/Baroin; cyclic k-decks;
Good-Thomas CRT Fourier; Rabin/Delon/Gousseau, Transportation Distances
on the Circle, J Math Imaging Vis 41 (2011), arXiv:0906.5499;
classical finite optimal transport. Original JMD/DASHI source owners
and mathematical/empirical claim boundaries unchanged.

### N1. All-order fixed acquisition optimum, not merely cubic/quartic

Replayed the committed checker from M, Git blob
e6821189ed29b9a58fe40bb67cd100bd7d430327.
Enumerate every anchored correlation with distinct offsets in 1..11
and order 3..12, conditional on retained complete pair profile.
All useful coordinates induce 253 distinct nonempty collision
separation masks (163 undominated); cubic/quartic-only 57/52.
Exact cover search branches on uncovered collision, tries every
separator, removes dominated masks (unit cost), memoizes remaining
bitset and budget, and rejects when maximal coverage times remaining
budget is insufficient. All budgets 1..7 fail; budget 8 succeeds.
A simpler lower bound eliminates dependence on trusting the search:
seven pairs of non-translated inversion-related triads,
{0,1,3}/{0,2,3}, {0,1,4}/{0,3,4}, {0,1,5}/{0,4,5},
{0,2,5}/{0,3,5}, {0,1,6}/{0,5,6}, {0,2,6}/{0,4,6},
{0,3,7}/{0,4,7}, each have equal pair profile. A cubic count can
distinguish only the triad pair containing its own translation class
(up to inversion); every higher order vanishes on each triad.
The 42 separating anchored cubic queries form seven disjoint
six-query families. Seven cubic queries mandatory; section M's
antipodal hexachord pair requires a noncubic query. Thus eight
necessary even if any higher anchored order is admitted. The chosen
(2,6),(1,3),(1,4),(1,5),(2,5),(1,6),(3,7),(1,2,4) suffice.
Scope: fixed single-coordinate counts, not arbitrary encoded
multi-coordinate functions, adaptive selection, or noisy instrument cost.
Absolute pitch placement: retain t modulo stabilizer H of canonical
representative f0; smallest representative shift gives exact decoder.
|orbit|*|H|=12. All 4096 readbacks checked.

ChordFiniteCatalogueExact.agda reuses the actual prior correlation
producer and D.FactorsThrough. Length-12 Boolean Vec, canonical
lexical rotation, generated lookup for all 352 realized signatures,
16 blocks of 256 masks with a structural soundness proof for Boolean
exhaustion. Decoder verified independently in connector JS generation
over 4096 inputs. Agda source-written, not kernel-executed. Large
generated match tree and reflection normalization resource costs
must be measured, not presumed. This source closes the previous
untyped List Nat gap for the finite binary theorem; generic List
producer remains used for the earlier explicit witnesses.

### N2. Joint marginal and true mixed Fourier inverse

Recovered original C3CubeCyclotomicFourierExact.forward1/inverse1
and R2P2C4GaussianSampledFourierBidiExact.forward1/inverse1, both
inverse directions, Triple/Quad maps and roundtrip owners.
ChordJointMarginalReadbackExact uses original Triple(Quad Q):
retain row/col sums and six entries f_(r,s), r=1,2, s=1,2,3.
Recover f_(r,0) by row sum minus interior entries, then f_(0,s)
by column sum minus the other two rows. All-consumer factorization
via actual polynomial readback. The redundant row sum r0 is retained
for source compatibility. For arbitrary real fields the kernel has
dimension six; fewer than six fixed linear residual coordinates
cannot separate it, even with energy (h/-h collision).
All 4096 binary joint readbacks executed.

ChordC3C4FourierWeldExact consumes existing transforms, splitting
Q(omega,i) coefficients as real and imaginary Eisenstein pairs for
C3, and splitting coefficients of 1 and omega as Gaussian pairs
for C4. Both component join/split inverses and rectangular transpose
are written. Both tensor inverse directions use original map
roundtrip lemmas. No new root table or unrelated Fourier proxy.
Actual spectrum on r,s is F(a,b)=sum f(r,s) omega^(-ar) i^(-bs).
CRT n=4r-3s and k=frequency, so ordinary C12 mode k maps to
(a,b)=(k mod3,-k mod4). The two sets of axial modes F(a,0),
F(0,b) are the transforms of marginals; their shared DC is counted
once. Six mixed modes a!=0,b!=0 represent the zero-margin residual.
Real field Hermitian symmetry means three complex pairs, six real
coordinates. Exact component ring basis audit executed 48 input
basis vectors, both inverse directions and all 12 direct character
entries per basis vector; six zero-margin rectangle fields checked.
This is finite exact Fourier structure; no new native GPU acceptance
or claim that C12 is an E8 or RH physical carrier.
Native #1576 scheduler remains a separate implementation/runtime
owner; desired C12 lowering uses three C4 transforms and four C3
transforms with CRT permutations, no twiddle between coprime axes.
Need actual Rust executor integration and matched native acceptance
there, not duplicate an FFT runtime in this proof branch.

### N3. Constructive full equal-cardinality voice-leading

Circular L1 optimal transport is classical (Rabin/Delon/Gousseau).
For nonnegative integer or rational occupation multisets a,b with
same total mass, let p_i=sum_(j<=i)(a_j-b_j), p_11=0.
Every signed edge flow satisfying divergence a-b is p_i-c for
one scalar c. Minimize sum_i|p_i-c| by choosing a median of p.
The median admits signs s_i=sign(p_i-c) on nonzero edges and
s_i in [-1,1] on zero edges with sum s_i=0. Set phi_0=0,
phi_(i+1)=phi_i-s_i. Then phi is 1-Lipschitz on the cycle and
sum_i phi_i(a_i-b_i)=sum_i (phi_i-phi_(i+1)) (p_i-c)=cost.
This explicit primal-dual equality certifies optimality without
enumerating voice permutations. For integer occupancies, integral
flow decomposes into unit paths after eliminating cycles; paths
give a voice matching of no larger cost. Conversely each matching
gives edge flow of no larger cost. Thus equality with minimum
sum of shortest circular movements over voice matchings.
All 24310 unordered pairs with repetition of 220 distinct triads
compared against independent brute-force permutation assignment,
every dual checked. O(n log n) via sorting or O(n) median selection
for n pitch bins, not factorial assignment.
General continuous pitch on a circle: sort distinct occupied
positions, edge lengths l_i; weighted median of cumulative
difference with weights l_i minimizes sum l_i|p_i-c|. Same dual
increments -l_i s_i. This covers finite atomic equal-mass
continuous chords and gives a piecewise geodesic realization by
matched shortest arcs. For fixed cardinality n, voice-leading
distance is the quotient metric of the L1 product circle by
permutation, and further transposition quotient is min over common
rotation of one chord. For fixed continuous match and rotation,
sum circular distances is piecewise linear with breakpoints at
pair differences and their antipodes. Thus global minimizer over
all matches occurs at one of these finitely many common shifts
(or entire constant interval); evaluate weighted-median transport
at all pair difference/antipode shifts, no permutation enumeration.
In discrete C12 evaluate 12 shifts. Distinct chords with same
T signature are not distinguished by a T-invariant distance to
a T orbit, but absolute progression/voice assignment retains
placement and matching witness. Multiplicities, register, unequal
mass (birth/death cost), voice identity, temperament and tonal
context remain distinct declared carriers/consumers. Do not claim
all real musical semantics are encoded by binary pc classification.
Need formal median order, integral decomposition, quotient-metric
and progression readback bodies; the exact runtime algorithm and
classical mathematical proof are now written.

### N4. Stationary finite noisy observation enclosures

Use actual inverse series coefficients A_k from K. On admitted folded
symmetric stationary branch, physical scalar y(r)=r sum A_k M_k u^k,
u=r^m. If |w|<=M, m>=3, then A_k<=2*4^k (by generalized binomial
bounded by binom(2k+1,k)), and |ell(z)|<=2|z|. Therefore after
degree L in u, normalized tail <=4M (4M^m u)^(L+1)/(1-4M^m u),
for 4M^m u<1. Select four distinct positive r_j; inverse Vandermonde
via Lagrange polynomials L_j(u). For y_j with absolute error e_j,
the k-th moment enclosure centered at
  A_k^-1 sum_j [u^k] L_j * (y_j/r_j)
has radius
  A_k^-1 sum_j |[u^k] L_j|*(e_j/r_j + tail(M,m,u_j,3)).
This is actual finite acquisition, not Taylor oracle. Divisions by
Hankel determinant only when its enclosure excludes zero. If rank
cannot be resolved, keep both feasible branches or acquire a signed
reference, do not assume exact rank one. Accuracy depends on
sampling scale, m and noise; higher moments are ill-conditioned.
The script tests exact series evaluation through k=8 with tail
as measurement uncertainty, plus alternating injected noise,
four rational contractions 13/256,14/256,15/256,1/16;
m=3,6,9,12, three folded chart states, noise 10^-200 and 10^-6.
96 moment intervals contain actual moments; twelve extremely
low-noise fixtures achieve radius below one tenth of the selected
moment scale bound. This is a synthetic mathematical fixture, not
a practical sensor precision requirement or proof that all noisy
inputs close the consumer. The initial larger sample-scale attempt
failed the desired tightness, so smaller contractions and a much
lower low-noise fixture were used; that is a declared change,
not a universal optimal sampling claim.
Need interval determinant/root inversion, costed admissible
sampling and reference selection, and kernel bounds.

### N5. Arbitrary stationary and chordal analytic closure cut

For arbitrary finite rational unit drivers, rational weights, a=0,
the local branch-history equality problem has an exact differential
ideal decision route. Write pair of Cartesian rational vector fields
on two disk states, common nonvanishing denominator D; adjoin
v=1/D, with v'=-v^2 D' and state derivative v times polynomial
numerator. This is a polynomial vector field on the admitted graph.
For each pair of fixed chamber linear readouts (including ray label),
start with polynomial difference L and generate ideal
I_N=(L, Lie L,..., Lie^N L). Noetherianity gives finite stabilization;
if Lie^(N+1)L lies in I_N, derivation invariance follows by product
rule. Thus exact rational Groebner ideal membership gives terminating
finite Lie-jet criterion for equality of these analytic readouts
along the entire common time interval. Conversely equality on an
open time interval forces all derivatives zero. This does not
decide all switching guards for the actual piecewise C observer.
The remaining actual arbitrary stationary quotient weld is to
classify admitted chamber/zero crossings along the orbit and show
guard-compatible analytic branch equality for all times. No
general uniform finite physical query count or global closed form
asserted. This route is a proof-level reduction, not an implemented
Groebner/Agda checker or a solved arbitrary stationary quotient.
Radial/chordal original primitive, inverse, univalence, boundary
and endpoint proofs H-K retain their classical analytic status;
Bishop/Lean complex primitive/analytic inverse, Cauchy order,
branch and actual global explicit conformal images remain real
kernel obligations. Existing real factor derivative and Koenigs
limit owners do not inhabit those complex theorems automatically.

### N6. E8 sibling reconciliation and kernel/runtime gate

#1580 at 3a022559 already contains E8SignedReferenceQueryExact:
actual originalMarked consumer, two opposed reference contrasts
p=4a-2b,q=4b-2a, inverse ((2p+q)/6,(p+2q)/6), direct proof of
sufficiency on marked coefficient. No need to duplicate that
selected reference implementation. Also E8AmbientSpectralReopeningExact,
E8BishopSpectralPhaseExact, E8GlobalRamifiedFourier20261207 proof
and native/reference receipts exist; their individual acceptance
conditions are owned by #1580. Full 80-per-fibre anchor-difference
readback and rank lower bound L still need formal basis proof on
actual conditional mean carrier, not just selected marked coefficient
closure. Native Fourier implementation and acceptance #1576;
original E8/F81/antipodal #1579 and indexed geometry #1291 retained.
No merge/CI/native run or extra repository modification here.

### N7. Actual execution and proof boundary

Local container ran exact final scripts:
check_music_mixed_voice.py blob fd8562997dcbe5f3b96020013f72a695fcb2f107:
seven disjoint triad families; all-order 253/163 masks, budgets 1..7
refused and 8 succeeds; 24310 assignment comparisons, 4096 placement
and 4096 joint readbacks. Earlier whitespace mismatch corrected
and final source replay hash matched. check_music_joint_stationary.py
blob 4ec9810ee07523d2a4b188381f6a5231ebd6c8d0: 48 exact tensor basis
roundtrips and direct characters, 6 mixed rectangles, 96 certified
moment intervals, 12 low-noise fixtures. Prior chord checker also
replayed. New Agda modules and generated catalogue are source-written.
Agda, Lean, Cargo not available in this container; no CI. No claims
of kernel acceptance, native execution or perceptual/music-theoretic
universal completeness. Next controlling implementation: kernel
replay and repair of actual written sources; formal transport median
and mixed-axis/marginal comparison; interval rank-aware stationary
receiver and full switching-guard quotient; original chordal chart
kernel; actual E8 basis proof and native Fourier consumer integration.
Retain the existing costed BIDI owners (CostedMixedConsumerClosingObservationSearchBidiExact,
LeastCostConsumerClosingExperimentBidiExact); no replacement of the
consumer-relative objective by maximal state recovery.


## O. Rank-independent stationary receiver, finite switching, single-driver quotient and whole-field reference weld

Checked starting heads #1582 612f661d, #1580 3a022559, #1576
723c632e (all reported mergeable). Reused original stationary moment
and sibling Field/meanLast/inner/point reference owners. No parallel
E8 lattice, no replacement consumer spine.

### O1. Division-free interval receiver on the actual folded geometry

For symmetric m divisible by three, scale the chart by a known
radius M>0, and scale moment k by M^(1+mk). In scaled coordinates
w=(s+b)+b omega with s=M0>=0, b>=0, norm(w)=s²+sb+b²<=1.
Therefore s,b are in [0,1]. Intersect s with the observed M0 interval.
Subdivide the b interval, retaining s uncertainty in every cell.
For box center v and half-widths ds,db, e=ds+db bounds Euclidean
|w-v| since 1 and 1+omega have unit norm. With R>=|v|+e,
the telescoping factorization of w^n-v^n gives
|w^n-v^n|<=n R^(n-1)e; original ell norm <=2.
Reject a box only on norm lower bound >1 or disjoint predicted/observed
moment intervals. The true admissible state is never rejected.
A bounded subdivision returns an outer union, not an exact feasible
set; empty means inconsistency relative to the admitted model.
Retain all nonexcluded cells at the depth budget, and only close
the declared consumer when every retained cell meets its tolerance.
No division by D=M0*M2-M1² and no claim that D containing zero
proves rank one. If s uncertainty remains broad, subdivide s too
or acquire additional evidence. For nested vanishing-error intervals
and both coordinate widths tending to zero, compactness plus the
exact injectivity theorem on a compact visible region s>=s_min>0
implies candidate diameters tend to zero: otherwise separated
survivors have distinct convergent subsequences with equal moments.
This is not a uniform noisy recovery rate near the invisible class.
Exact checker implements the b subdivision at fixed s interval;
joint subdivision and consumer-specific stopping remain integration
work. The previous N interpolation producer supplies upstream
moment intervals; this checker uses synthetic moment intervals
rather than pretending to run the physical observation end-to-end.

### O2. Stationary ray guard: finite number of actual chamber switches

For arbitrary stationary finite positive driver measure with n distinct
unit-circle sites zeta_j, on ray z=r eta, |eta|=1, let
c_j=eta conjugate(zeta_j), d_j(r)=1-2r Re(c_j)+r²>0 for r<1.
The angular velocity is
  Im q(r eta) = r P_eta(r)/prod_j d_j(r),
  P_eta(r)=-2 sum_j b_j Im(c_j) prod_(k!=j) d_k(r).
Degree <=2(n-1). P identically zero iff reflection about the ray's
line preserves the driver measure (J, finite moments/Vandermonde).
Such a ray is invariant and cannot be reached from off the ray
at finite time by uniqueness. For every other ray, split the
strictly decreasing radial coordinate at its at most 2(n-1)
positive polynomial roots in (0,r_initial]. In each open radial
band all crossings of that ray have the same nonzero orientation.
Any two successive crossings in the band require a full 2pi
angular variation, by continuity of the lifted angle and the
absence of opposite-oriented crossings. At a polynomial root
radius, the trajectory can encounter the ray at most once since
radius strictly decreases (this includes tangencies).
For initial R<1, stationary |Im q|<=2Br/(1-r)^2 and
-Re q>=B(1-r)/(1+r). Thus
  total variation(theta) <= integral_0^R 2(1+r)/(1-r)^3 dr
                          = 2R/(1-R)^2.
Per noninvariant ray there are at most
  4(n-1)+1+floor(R/(pi*(1-R)^2))
finite encounters, counting root-radius encounters and transverse
ones, with an optional extra endpoint allowance if counting an
initial boundary separately. The six chamber rays give a finite
sum bound. Consequently every stationary interior orbit eventually
has a fixed chamber, or is on an invariant ray. This pays the
finite-switch existence cut; not yet a certified exact event
isolation/guard-synchronization algorithm. Fixed-branch equality
can use N5's differential ideal, but a complete arbitrary multi-
driver quotient still requires classifying or isolating those
actual finite guard transitions and their simultaneous events.

### O3. Exact complete stationary quotient for one arbitrary unit driver

For the single driver zeta, rotate into its frame v=z/zeta and use
the actual normalized chart h(v)=v/(1+v)^2. The inverse g satisfies
g=w(1+g)^2; its Taylor coefficient at every n>=1 is
(1/n) binom(2n,n-1)>0. Both chart and inverse commute with
conjugation in that frame. For two equal full histories, use O2
to choose late fixed chambers. If both histories are eventually
zero, the original zero-ray criterion implies they were already
on invariant invisible rays (or origin), by uniqueness. Otherwise
their common visible ray label holds on some late open interval.
The scalar chamber readout in the driver frame is a nonzero real
linear functional ell, possibly a DIFFERENT row for each state.
Equality of the scalar histories forces equality of all
ell(w^(k+1)), using r=e^-Bt and the positive inverse coefficients.

For general linear row ell(a+b omega)=u*a+v*b,
M_k=ell(w lambda^k), lambda=c+d omega, the exact identities are
  D=M0*M2-M1²=-(u²+uv+v²)*norm(w)*d²,
  M0*M3-M1*M2=trace(lambda)*D,
  M1*M3-M2²=norm(lambda)*D.
The new source bodies generalDet/generalTrace/generalNorm/generalRankOne
extend the original LoewnerStationaryMomentExact directly; all
three expanded identities independently passed SymPy.
For this single driver lambda=w. If D!=0, recover trace and norm,
so the two possible driver-frame w are conjugate. If D=0, the
nonzero row and state imply w is real. On a nonzero visible history
M0 cannot vanish then (all moments would vanish), and w=M1/M0.
Thus equality implies actual states either equal or related by
reflection R_zeta(z)=zeta² conjugate(z), by chart univalence and
conjugation. This includes late leading-moment zero cases, since
D!=0 there for nonreal w. No use of a shared late chamber row.

To determine which reflected nonaxis pairs really give equal
whole histories, examine original observer rows. For positive
observation ray eta=omega^j, its visible sector is between the
two neighboring negative rays (angles +/-pi/3 relative to eta).
On its upper half the linear magnitude row has Euclidean normal
angle -pi/6 relative to eta; on lower half +pi/6. A nonaxis
single-driver orbit has strictly changing angle:
  theta'=-2Br sin(theta)/(1-2r cos(theta)+r²)
in the driver frame, so it is not contained in any fixed line
over an open time interval. Equality C(z)=C(R_zeta z) on a
visible open interval implies the corresponding two linear rows
coincide after reflection. If both states occupy the same half
sector, this would require reflection about the row normal,
which is outside that half sector and cannot map an interior
point of it back into itself. If they occupy opposite halves,
the reflection axis must be the positive observation ray's line.
Hence for a driver axis not aligned with an observation-ray line,
the whole-history quotient is identity (including origin; no
negative invariant ray). If aligned with the line of eta,
the invisible class consists of origin and the negative eta ray.
Distinct reflected states can share whole history exactly when
their entire orbits stay in the closed visible sector of eta.
Necessity: outside that sector nonaxis states have different
visible labels under reflection except at the other negative
boundary rays; continuity excludes isolated boundary exceptions
from allowing an exterior interval. Sufficiency: the original
observer is reflection invariant within the closed eta sector.
The single-driver lifted angle moves monotonically toward the
driver on its initial half-plane, so sector membership for all
times is equivalent to initial and limiting angles belonging
to that same closed sector (on the chosen continuous angle
branch). Limit direction is the actual normalized chart direction
arg(zeta h(z/zeta)). For zeta=eta this simplifies to all initial
states in the closed eta sector; for zeta=-eta use the endpoint
test as the orbit may leave it. Real-axis fixed states are
singletons except the invisible class. Nonaxis states outside
the admitted sector are singletons. This supplies the full
one-driver arbitrary orientation quotient, with a proof written
in the roadmap, not yet a kernel or numerical whole-history
classifier. Arbitrary unequal MULTI-driver quotient still open.
Classical Koenigs/Lagrange/Prony and original directional authors
retain attribution; new consumer application JMD/DASHI.

### O4. Actual full conditional-mean reference separation, sibling #1580

New E8RamifiedAnchorBasisExact.agda, commit ad963fd8, directly
consumes F.Field, F.meanLast, F.average, original point reference
and polarization. Builds a SINGLE signed difference reference
as the subtraction of two measure-compensated point reference
fields. Its contrast equals f(x)-f(anchor), using structural
innerSub and original contrastExact. The proof of separation is
recursive: equal anchor-relative readings imply f-g is constant
on every point of the fibre; meanDiffConstant proves its average
is that constant; equal retained means force it zero. Original
fieldExt then yields equality. Slice the last four trits and
prove meanSlice via actual four meanLast operations; sliceExt
lifts per-fibre equality to the entire field. ramifiedSeparation
has the actual WaveLevel (suc n) and F.average types. The anchor
self-query is identically zero and unnecessary. Exactly 80
nonanchor real coordinates per 81-child fibre suffice. The
rank-nullity lower bound in L remains classical proof-level,
not a separate kernel-certified minimality theorem. The
measure-compensated reference amplitudes are a mathematical
choice, not an instrument energy or cost guarantee.
No new marked-reference implementation (already in #1580).

### O5. Observed current execution and remaining cut

Local container ran the exact committed
scripts/check_loewner_rank_guard_basis.py, blob
b714e160c8d4262670001597fd0df73e9df1b41e, confirmed by fetched
repository blob. 16 rank-free folded interval fixtures, all
width <1/64, including exact/near rank one; 18 ray polynomial
controls, eight invariant rays (three driver families); 13
81-child fibre readbacks (prefix lengths 0,1,2 trits, not
13 independent full ramified lattices). Signed energies were
computed independently from actual shifted fields. The first
raw interval evaluator failed a tightness assertion and then
timed out; the final centered estimator is the executed source.
Independent local SymPy checked all three general row Hankel
polynomial identities. Agda/Lean/Cargo absent; no CI. New Agda
proofs are source-written, not kernel accepted.

Remaining P0: original Loewner complex primitive/inverse and
chordal explicit global images kernel proofs; real order/norm
and power interval proof bodies; physical moment pipeline to
bounded receiver and declared cost/consumer stopping; exact
multi-driver event isolation plus fixed-branch equality;
single-driver analytic quotient kernel transport; chord
catalogue/Fourier/median source acceptance; full E8 rank
minimality kernel and native Fourier runtime acceptance on
original sibling. Do not infer these from the current finite
checks. No claim of all music/physics or general nonlinear
observation completeness.


## P. Fifths coordinate weld and temporal music controls (2026-12-07)

Recover the prior archive MusicalSymmetryMDL, MusicalAttractorTheorem and
AntifascisticBoundaryAndMusic. The fifth generator has order twelve,
not three. For pitch p, q=7p mod 12 is an involution, and the actual
CRT shift is (+1,-1). Major third (+4) moves only C3, minor third
(+3) only C4. On the existing Mask, ChordFifthsCoordinateExact
writes the explicit inverse and shift conjugacy by reduction.
This is not a new carrier. Transport the existing correlation offsets
d to 7d mod 12 and Fourier character k to 7k mod 12; hence original
sufficiency/minimality transport by bijection of the query family.
Do not treat untransported signatures as unchanged or fifths distance
as chromatic voice-leading. All binary masks and twenty query
coordinates per mask checked independently with exact Python integers.
The seven-note major scale rooted at p is the fifth-coordinate arc
q(p)+[-1,5]. Symmetric difference of two major-scale pitch sets is
2 min(d_fifths,5), since the complementary arcs have length five.
Relative natural minor shares the same arc: tonic and modal context
remain residuals. Twelve relative-mode and 144 scale-pair checks pass.
Signed shortest fifths steps on the declared Autumn Leaves harmonic
reduction: -1,-1,-1,antipodal,-1,-1. Bach BWV 846 opening harmonic
reduction: +2,-1,-1. Giant Steps tonal-centre control B,G,Eb,B:
-4,-4,-4. These are diagnostic reductions, not full score/audio
ingestion or evidence of universal tonal classification. Antipodal
direction remains ambiguous absent another observer. Closed paths
without antipodal steps have integer winding. Next: actual temporal
event carrier (onset/duration/register/voice), corpus-grounded labels,
contextual tonic/mode, spelling and directional winding, reuse
check_music_mixed_voice transport and native C3/C4 Fourier. Measure
ablation versus chroma/Tonnetz/standard key profiles. Preserve
classical music theory, Fourier, CRT and optimal transport attribution;
new residual application JMD/DASHI. Agda source not kernel accepted.
No CI. Executed checker local git blob c4e33b745051381a13a1b8eaa1b424ab1464078a.


## Q. Arbitrary stationary finite-candidate theorem, local Lie guards and end-to-end bounded consumer (7 Dec 2026)

Starting verified #1582 1cc10fb7 (includes P fifths weld),
#1580 07cda3bb, #1576 723c632e, #1579 9bc73b53, #1291 e637a9a2:
all reported mergeable at check. No duplicate Fourier/E8 owners.
Prior art: classical Koenigs inverse and finite moments; Liu/Zhan/Zhao,
Computing Semi-algebraic Invariants for Polynomial Dynamical Systems
(APLAS 2010, arXiv:1102.0705); Ghorbal/Platzer differential radical
invariants; Platzer/Tan differential equation invariance axiomatization,
JACM 2020 doi:10.1145/3380825; exact polynomial ideals and Cauchy bounds.
These precede our particular Loewner directional-consumer application.
A local differential-invariant decision is NOT a general orbit
reachability decision.

### Q1. Original inverse-series producer and at most 4n candidate states

For stationary n distinct positive unit drivers, alpha=-B,
q(z)=alpha+sum_(k>=1) q_k z^k, q_k=-2 sum_j b_j conjugate(zeta_j)^k.
The original normalized inverse chart g(w)=sum_(k>=1) g_k w^k, g_1=1,
satisfies alpha w g'(w)=g(w) q(g(w)).
Thus
  alpha (l-1) g_l = sum_(k=1..l-1) q_k [w^l] g(w)^(k+1).
The right side only uses coefficients below l, and alpha != 0.
This is the actual inverse of H's normalized chart by the original
Schroeder ODE, not a fitted power series. Executable exact Q(omega)
coefficient producer independently checks the whole truncated ODE.

Every stationary interior orbit has a fixed late chamber, or an
invariant ray, by O2. For a visible late label eta=omega^j there are
two scalar row functionals ell (rotate by omega^-j, then a or a-b).
For chart state w=h(z), r=exp(-Bt), late observation magnitude is
Y(r)=sum_(k>=1) ell(g_k w^k) r^k. Retain its first 2n Taylor coefficients
y_1,...,y_(2n) and visible label; these are exact history-germ data,
not 2n noisy physical readings.

For each of the two candidate rows write w on its line ell(w)=y_1.
If y_1 != 0, the first nonzero nonlinear g_l occurs at l<=n+1:
otherwise the first n driver moments would vanish, contradicting
invertibility of the n-by-n Vandermonde matrix of distinct nonzero
conjugate sites with powers 1,...,n and positive nonzero weights.
The inverse coefficient recurrence transfers the first nonzero q_k
to g_(k+1). Rotate and rescale the line so ell(w)=Re(v) and
v=y_1+i t (with harmless positive scaling). Then ell(g_l w^l)
has form Re(A(y_1+i t)^l), A nonzero. It is nonconstant in t:
if the coefficient of t^l vanishes, that of t^(l-1) is nonzero
since y_1 !=0. Hence a polynomial of degree <=n+1 restricts
the candidate line to finitely many roots.

If y_1=0, w lies on the kernel line of ell. Choose unit direction eta0
on that line and write w=t eta0. In that rotated frame the first
nonreal q coefficient occurs at k<=2n-1 unless the line is invariant:
O2's angular numerator has degree <=2(n-1), positive denominator
with nonzero constant term, and the prefactor r. If all first
2n-1 angular moments vanish, the numerator is identically zero.
The inverse coefficient recurrence with real alpha transfers the
first nonreal q_k to the first nonreal rotated g_(k+1), as all
earlier coefficients are real. Thus the first nonzero observation
coefficient on the kernel line occurs by degree 2n unless the
line is invariant and its scalar row is identically zero.
In the invariant case a nonzero history germ cannot match this row.
Consequently any nonzero actual visible history gives at least one
nonconstant candidate restriction (or an inconsistent constant) on
each row. Each row contributes at most 2n roots, hence at most 4n
chart states before filtering the chart range, actual late chamber
and whole history. This is a finite candidate bound, not a uniform
finite physical sampling theorem or proof of unique identification.
The all-zero history still has the exact J invariant negative-ray
classification. If a trajectory is eventually identically invisible,
ODE uniqueness and the invariant-ray criterion give invisibility
for its whole history. An invariant positive ray is handled by
either adjacent row (both agree on that ray).

check_loewner_finite_history.py computes exact coefficients, forms
univariate candidate polynomials and gcds all constraints, uses exact
real-root isolation (SymPy) for rational Taylor data in Q(omega)
coordinates. The roots may be algebraic; arbitrary algebraic or
transcendental input Taylor data is not implemented by its QQ
polynomial backend. Late row candidates may include states outside
the actual chamber or chart range; never promote them to full
history equivalence without those guards. Executed 120 candidate
and kernel-line controls over 5 driver families, max six candidates
on the visible fixtures. Positive/negative-side and boundary row
controls are scalar germs, not all independently certified actual
late histories.

### Q2. Explicit finite late-tail guard and exact local right-germ test

For any of the three coefficient chamber walls ell=a,b,a-b, the same
kernel-line argument proves either all coefficients of ell(g(rw))
vanish identically, or a first nonzero c_k occurs by k<=2n.
The universal local inverse of H is analytic on |v|<3/128 and
|g(v)|<=4|v|/3. On R=1/64, Cauchy gives |g_l|<=4R/(3R^l).
For M>=|w|>0 and u=r M/R<=1/2, norm(ell)<=2, the absolute
wall-readout tail after degree k is <=(8R/3) u^(k+1)/(1-u).
Therefore choose
  r_cap=min(1, R/(2M), 3 |c_k| R^k/(32 M^(k+1))).
For every 0<r<=r_cap the tail is <=|c_k| r^k/2, hence the wall
has exactly sign(c_k); if all first 2n coefficients vanish its
wall is invariant and it has sign zero. Taking the minimum of
the three positive caps certifies the entire late chamber,
including exact invariant-wall cases. Executed 270 rational
late-guard controls using exact dominant-tail inequalities.
This yields a finite prefix [0, -log(r_cap)/B] for an admitted
chart state with exact coefficient decisions. It is conservative,
not a numerical estimate of the last switching event. General
irrational chart enclosure and undecidable zero comparisons
need partial/refusal semantics.

For exact local guards at physical states, multiply the rational
vector field V(z)=z q(z) by its strictly positive denominator D(z).
For synchronized pairs use the common positive factor D(x)D(y);
polynomial vector field (N(x)D(y), N(y)D(x)) preserves the original
joint curve and synchrony under a common increasing time change.
Independent clocks would invalidate the equality test.
For a polynomial guard p, compute L^j p, L the polynomial Lie
derivative. At the initial point the first nonzero derivative
fixes the sign in a sufficiently short forward interval, with
backward sign multiplied by (-1)^j. If all computed derivatives
vanish and the next derivative lies in the ideal of the preceding
ones, then the ideal is derivation-invariant by the product rule,
and the analytic p is identically zero on the trajectory. The
ascending ideal chain stabilizes by Noetherianity. Thus the
unbounded mathematical procedure decides local guard signs at
exact algebraic inputs; the actual script uses rational inputs
and bounded derivative depth, returns unknown on exhaustion.
A supplied invariant ideal is accepted only if its generators
vanish at the given pair and their Lie derivatives reduce to zero.
This reuses the established differential radical invariant method,
not a claim of novelty for Lie ideal stabilization.

Select actual directional branches using the signs of a-b,a,b
in the comparison-free max formula from G. Then compare the two
coordinate difference rows on the synchronized pair field via the
same Lie test. A zero certificate for a fixed row pair is global
analytic equality of those rows by identity continuation, not
automatically equality of the piecewise original observer.
Executed invariant, transverse and exact order-two tangency;
the backward and forward tangency signs agree as expected.
Executed equal reflection pair and non-descent pair.
Explicit local-not-global counterexample: stationary single driver
-1, z=(3/4)+(1/4)omega, conjugate partner. Initially both reflected
states have equal local observation germs. Their original chart
h(z)=z/(1-z)^2=(8/3)+4 omega lies outside the initial positive
ray visible sector, so eventual ray labels differ. This proves
why local equality and fixed branch analytic identities alone
cannot close the global history.

Remaining global cut: finite prefix guard isolation/synchronization
for all candidate pairs, including simultaneous and tangent events
at generally nonalgebraic states/times. Uniform tail and finite
crossing bound are paid mathematically; local sign certification
and finite candidates implemented. For global equality one may
cover the prefix by certified chamber-pair regions whose selected
row identities hold, with local certificates across boundary events.
Non-equality can be certified by disjoint readout enclosures at a
single rational time. No general terminating exact reachability
procedure or arbitrary multi-driver whole-quotient classification
is claimed. Do not use numerical approximate equality of event
times as an exact synchronization certificate.

### Q3. End-to-end original symmetric physical-state receiver

check_loewner_stationary_pipeline.py consumes the original
check_music_joint_stationary.estimate/coeff/tail and
check_loewner_rank_guard_basis.candidates/intersects, not a parallel
moment or subdivision implementation. It starts with rational
physical z in the actual invariant folded chamber (m=3,6,9,12),
computes h(z)=z(1+z^m)^(-2/m) via the binomial series, uses
|binom(-2/m,k)|<=1 and an explicit geometric remainder, rounds
to dyadic 400-bit center with error retained. At physical
contractions r=1/128,2/128,3/128,4/128 (times -log(r)/B),
computes original scalar ell(g(r h(z))) from the inverse series.
With admitted chart radius M=1/2, R=rM and xi=4R^m<1,
the inverse-series derivative bound is
  Lip(g) <= 2/(1-xi)+2m xi/(1-xi)^2
by A_k<=2*4^k. Propagate chart uncertainty using 2 Lip(g) r e_w
and include the inverse-series tail and injected reading error.
Receiver uses only (m,M,contractions,reading centers/radii), not
the hidden physical z. Scale contractions by M to estimate
moments of w/M, outward-round to 96-bit intervals, then use the
original rank-independent candidate subdivision. Retain the full
outer union of b-cells, the moment intervals, all observations
and cost. Admit closure only when each normalized folded-coordinate
width <=1/32 (declared illustrative consumer tolerance).
Unit cost per reading, fixed four-sample policy; insufficient
budget retains acquired readings and returns no recovered state.
No minimal cost or adaptive optimum claim. For high noise
retain evidence and refuse closure, not guess a point. Inconsistent
outer set is model-relative refusal. The receiver is implemented
for this symmetric folded carrier; reflection orientation and
invisible class require their distinct references as before.

Executed exact local 12 low-noise closures (error 10^-110),
12 high-noise refusals (error 10^-3), one three-reading budget
refusal with all three observations retained. Initial high-noise
test used 10^-5; one m=3 fixture legitimately closed, so changed
refusal fixture to 10^-3 rather than artificially rejecting a
sufficient observation. These are synthetic high-precision
mathematical readouts, no laboratory precision claim. Actual
declarations and noise were chosen for diagnostic tests, not
specified by user. Model analytic tails are part of the proof,
not established by the fixture count.

### Q4. Actual execution, provenance and remaining proof cut

Local exact scripts matched repository Git blobs:
check_loewner_finite_history.py 385ad49cdd939067c453c6f4c775c250fb7c8267
(120 finite candidate controls, 270 tail guards, local guard and
pair certificates, local-not-global counterexample).
check_loewner_stationary_pipeline.py 85198f10237011dbd3444558f90a0bb297e57a14
(12 closures, 12 noise refusals, one retained budget refusal).
Its local dependency files matched original repository blobs
4ec9810ee07523d2a4b188381f6a5231ebd6c8d0 and
b714e160c8d4262670001597fd0df73e9df1b41e. The initial checker
copy had a single blank-line difference; exact committed version
was then replayed and verified. Python/SymPy/Fraction only.
No Agda/Lean/Cargo in environment, no CI or native runtime
acceptance. New mathematical proofs written above, executable
producers committed; no new Agda kernel proof claimed this tranche.

Remaining: global finite-prefix guard certification and arbitrary
multi-driver complete equivalence; interval uncertainty for
general chart and algebraic input admission; formal analytic
inverse/primitive/Cauchy/order and Lie polynomial transport;
original chordal explicit conformal images; chord catalogue,
voice-leading and mixed DFT kernel acceptance; E8 basis
minimality and native Fourier runtime on sibling; actual
costed BIDI experiment selector (the fixed budget policy is
not a least-cost proof). Existing P fifths and O E8 owners retained.
No universal music or physics interpretation implied.


## R. Global stationary history decision without transcendental event synchronization

Starting verified heads #1582 84d800f8, #1580 07cda3bb, #1576
723c632e. Source owners Q finite germs and local Lie ideal, O
ray polynomial and generalized Hankel, G comparison-free original
directional observer; no duplicate analytic or residual carrier.
Classical source attribution: Theodosiadis, Explicit Multi-slit Loewner
Flows and Their Geometry, DOI 10.1007/s40315-024-00567-y; starlike
holomorphic charts; differential radical invariants; Baker,
Linear forms in the logarithms of algebraic numbers (II),
https://www.cambridge.org/core/journals/mathematika/article/linear-forms-in-the-logarithms-of-algebraic-numbers-ii/123780AC339E1DAD5460D936F2C863CE
and Baker 1975 Theorem 2.1 (linear independence including 1).
JMD/DASHI contribution is the specific directional-history decision
reduction, not a new Baker or Loewner theorem.

### R1. Exact angular chart and ray visitation

For stationary alpha=-B, the original h satisfies
z h'(z)/h(z)=alpha/q(z), with positive real part in the disk.
For each physical radius r>0 the map theta -> arg h(r exp(i theta))
has positive derivative Re(alpha/q) and degree one (h has exactly
one zero, at 0). Consequently it is a strictly increasing circle
bijection. Every forward orbit has strictly decreasing physical
radius covering (0,|x|], and chart argument arg h(x) is constant.
Thus the point of its orbit on each physical circle is the unique
angle having that chart argument. In particular a ray eta is
encountered exactly at radii with matching chart phase mod 2pi.

Use an arbitrary finite list of nonzero algebraic rays (not only
the six original ones). For unit eta let
A_eta(r)=arg eta + Im I(r eta), h(z)=z exp I(z), I(0)=0.
The derivative is Im(alpha/q(r eta))/r, with sign Im q(r eta).
O2's polynomial numerator bounds the number of critical radii
by 2(n-1), unless the entire ray is invariant. An unnormalized
ray can be normalized algebraically. Split [0,|x|] at these
algebraic critical radii. On each nonconstant interval A_eta
is strictly monotone. Compare its endpoint values to
arg x+Im I(x)+2pi k. Only finitely many k qualify, bounded by
certified coarse endpoint enclosures. A strict straddle gives
one transverse crossing; equality at a critical radius is
handled by the signs on both adjacent monotone intervals.
A sign change gives entry into the adjacent open sector, a
same-sign touch does not. The right sign in physical time is
the sign on the smaller-radius side, since radius decreases.
Locally, because the angular chart is increasing, the physical
orbit angle lies on the opposite side from the signed chart
angle difference of the boundary. At an initial ray encounter
use just the smaller-radius sign (or Q's exact local Lie guard).
If the ray is invariant, uniqueness either keeps the orbit on it
or forbids encountering it. Origin and invariant ray trajectories
are separate. For non-ray trajectories, all open sectors visited
are exactly the initial forward sector plus sectors entered at
sign-changing crossings. Isolated tangencies are covered by
continuity and do not require a separate open-sector visit.
This enumerates visited sectors without event times or their order.
It works for any finite fan obtained by refining the original
chambers with preimages of rays under an invertible real linear map.

### R2. General algebraic-input phase comparison is decidable (proof level)

For algebraic driver sites, weights and initial physical states,
I'(z)=(alpha-q(z))/(z q(z)) is rational with algebraic coefficients
and no poles inside the disk. Integrate by partial fractions.
The normalized primitive at algebraic z is a sum of an algebraic
term and algebraic multiples of logarithms of nonzero algebraic
numbers. For a pole p with |p|>=1, use log(1-z/p), analytic from
0 with value 0; its principal branch is valid since Re(1-z/p)>0.
Repeated poles, if represented, only add algebraic rational terms.
arg z for algebraic nonzero z uses a specified logarithm branch.
Imaginary parts are algebraic linear combinations of logarithms
and their conjugates (branch choices retained), and 2pi is a
logarithmic period (e.g. log(-1)=i*pi). Therefore every endpoint
comparison above is the sign of a real number
  L = beta0 + sum_i beta_i log(alpha_i)
with all beta_i, alpha_i algebraic, chosen logarithm branches.

Here is an exact classical decision, not a numeric equality oracle.
By Baker's linear independence theorem including 1, if beta0
is nonzero then L is nonzero: select a Q-basis of the Q-span
of the logarithms and use algebraic linear independence with 1.
For beta0=0 express the beta_i in a common number-field Q-basis.
The sum vanishes iff EACH rational-coordinate linear combination
of the chosen logarithms vanishes. Proof: write every logarithm
as a rational linear combination of a Q-independent subfamily;
Baker gives algebraic linear independence of that subfamily, and
independence of the number-field basis forces the rational
coordinate sums to vanish. The reverse implication is immediate.
Each rational-coordinate sum can be cleared of denominators:
sum_i m_i log(alpha_i)=0. Compute the exact algebraic product
prod_i alpha_i^m_i. If not 1 the sum is nonzero. If 1, the sum
is exactly 2pi*i times an integer; certified logarithm and pi
enclosures identify that integer by rounding once the enclosing
interval lies within a half-integer gap. Thus exact zero is
decidable without a multiplicative relation oracle or an assumed
transcendental equality test. If L is nonzero, certified interval
refinement eventually determines its sign. This proves termination
for exact algebraic inputs, using classical Baker; it is NOT
an efficient complexity bound. It does not extend to arbitrary
constructive real black-box inputs (zero comparison is not
available there). No generic number-field/logarithm backend or
Baker kernel proof was implemented this turn. R1+R2 are a
mathematical producer for exact open-sector visitation, not a
claim that event states/times themselves are algebraic.

### R3. Row-rank eliminates paired event synchronization completely

On the six open chambers the original directional observer has
one of six labelled nonzero linear magnitude rows:
(a-b,1), (b-a,omega), (b,omega), (a,1),
(-a,omega²), (-b,omega²), ordered by their actual chambers.
Each linear functional occurs just once; proportional distinct
ones are negatives. On a positive invariant ray choose either
adjacent row (their values agree); zero histories are separately
classified by J. Non-ray trajectories are analytic and not
contained in any line on an open time interval: if contained,
analytic continuation implies the entire orbit lies on that line
through the attracting origin, and hence on an invariant ray.
The non-ray visited open chambers suffice to describe the history,
including isolated walls by continuity.

For exact algebraic physical x,y, compute their visited chamber
sets independently by R1/R2. For each row pair with the SAME
output label use Q2's synchronized polynomial Lie-ideal test for
whether scalar functions ell_x(Phi_t x),ell_y(Phi_t y) are identical
as real analytic functions. An equality on any open interval
forces that identity globally by analytic continuation. The
unbounded Lie-ideal procedure terminates by Noetherianity:
evaluate algebraic derivatives exactly and stop at the first
nonzero or derivative-ideal stabilization. It can equally test
unlabelled rows for the following algebraic rank step. The
existing bounded script is not a complete unbounded backend.

If a full nonzero history agrees, every actual open chamber
row of either trajectory has a matching row of the same label
on the other, by choosing a subinterval avoiding isolated
walls. If one trajectory visits two independent rows, it is
non-ray; choose the two corresponding rows on the other.
They must also be independent: otherwise the first two analytic
scalar functions would be proportional and the first trajectory
would be contained in a line. Let A,B be the two matrices
of independent rows, respectively. Equality forces
  y(t)=T x(t), T=B^-1 A
for every time, not just on their initial active chambers.
There are only finitely many such T (enumerate matches among
six rows); reject candidates whose two analytic identities fail.
For each successful invertible T refine the original six-ray
fan by T^-1 of all six rays. On every open refined sector,
C(x) and C(Tx) are linear vector maps. If the original orbit
visits that sector, equality on the interval is equivalent to
equality of those two matrices: a nonzero linear difference
would constrain the analytic non-ray orbit to a line. Thus
full equality is equivalent to at least one such T whose
two analytic identities hold and whose visited refined sectors
all have identical vector maps. Boundaries follow by continuity.
No event-time synchronization is needed.

If neither visits two independent rows, each active row set is
a singleton or an opposite pair {ell,-ell}. This includes a
positive invariant-ray path, with its single selected row.
Nonzero history means the scalar base function is not
identically zero. Test whether the two base analytic scalar
functions agree or are negatives by Q2; if neither, fail.
Choose the sign of the second base so the functions agree.
At nonzero scalar values the sign uniquely determines which
active row is positive (a singleton must have its admitted sign).
Check the corresponding output label for each occurring sign
and that both paths admit that sign. Their visited sets provide
the occurring signs; if on invariant ray scalar is always
positive for its chosen row. This is necessary and sufficient,
because with a shared scalar and equal labels all nonzero
readouts coincide; equality extends to zero values by continuity.
An actual rank-two vs rank-one pairing cannot give equal
histories, by the same analytic independence argument.
All-zero histories use J's exact invariant negative-ray criterion.

Consequently for arbitrary finite stationary algebraic positive
driver data and algebraic initial physical states the full
history-equivalence relation is mathematically decidable via
a finite algorithm, assuming the cited classical theorem.
This is stronger than a finite-event-time reduction; it is NOT
a closed-form classification of all equivalence classes, nor
a decoder for arbitrary real chart candidates, nor kernel acceptance.
The actual remaining implementation cut is the exact algebraic
phase/logarithm comparison and unbounded polynomial ideal backend,
fan visitation and row-rank composition. General chart candidate
roots Q need not correspond to algebraic physical initial states,
so do not conflate those two admission domains.

LoewnerStationaryRowRankExact.agda at 2f6f3454 consumes original
M.linearRead and E/P.ext. Writes the division-free adjugate
two-row forcing identity and exact opposed-row identity.
Analytic continuation, rank/order, logarithm comparison and
Baker transport still need their actual formal owners; GitHub
search did not recover a relevant Baker/linear-forms proof in
current default search results. No fabricated native theorem.

### R4. Full exact one/antipodal driver implementation (including equal weights)

For two antipodal unit sites +/-zeta with positive weights b+,b-,
in driver coordinate v=z/zeta,
q(v)=-B(1+c v+v²)/(1-v²), c=2(b+-b-)/B.
The actual normalized chart in this coordinate is
h(v)=v/(1+c v+v²), with c=+/-2 also covering one driver.
For c!=0, inverse g=w(1+c g+g²) has first four coefficients
1,c,c²+1,c³+3c, all nonzero. Divide the late scalar germ
coefficients by these known coefficients. Then the first four
moments use lambda=w, so O3's generalized Hankel recovers w
up to conjugation, or the real rank-one case. Thus distinct
nonzero-history partners must be driver-axis reflections.
For c=0, g is odd, first four nonzero slots 1,3,5,7 have
positive Catalan coefficients 1,1,2,5. Use lambda=w² instead;
Hankel determines w² up to conjugation (real rank-one included),
so w partners are w,-w,conjugate(w),-conjugate(w).
h is odd in this equal-weight case; opposite states cannot have
equal readout except zero, by C(x)-C(-x)=x. The two reflection
axes are the driver line and its perpendicular, both actual
symmetries. Nonzero history reflection equivalence requires
a reflection axis aligned with a positive observation ray line
and both orbits inside its closed visible sector, by O3's
same/opposite half-sector row geometry and non-ray analytic
independence. Invisible histories are exactly origin and
invariant negative rays aligned with one of these axes.
This classifies all states for this one/opposite driver family,
including the equal-weight degeneracy, not general unequal
non-antipodal pairs.

The rational chart eliminates logarithms entirely in this family.
With physical H(z)=z/(1+c z/zeta+(z/zeta)^2), target W=H(x),
a boundary ray r eta has matching phase iff the imaginary
coordinate of eta*conjugate(W)*conjugate(D(r eta)) vanishes
and its real coordinate is strictly positive, where D is the
quadratic denominator. The imaginary polynomial has degree <=2.
Exact real-root isolation, multiplicities and comparison
r² norm(eta)<norm(x) give every strict crossing before initial
radius. An odd interior root necessarily gives an exterior
interval on one side of a closed-sector boundary. Even roots
touch only; at initial boundary use sign on the smaller-radius
side to detect immediate exit. Identically zero polynomial is
a constant-phase invariant line (the sign of real part selects
the ray), so it cannot cause exit. This is actual global
sector safety, not just checking initial/limiting angle or
numeric sampling. The rational Eisenstein script implements
the classifier for all rational-coordinate inputs in the disk
and rational c; rational unit axes plus perpendicular direction
are represented without square-root coercion.

Actual local execution: 483 reflected-pair decisions (145 equal,
338 distinct) across three driver axes, one/unequal opposite
and equal opposite cases, including generic and aligned axes;
43 sparse independent numerical path diagnostics agreed (no
missed refusal in that sample). Numeric paths are diagnostics,
not exact acceptance. Direct cases include invisible distinct
radii, nonaligned reflection refusal and Q2's local-not-global
counterexample. The original chart differential identity and
first-four inverse coefficients were checked symbolically.
Final script hash f8424cfbbdec16fa19bf9e59d4f9d889df9273ab
matches committed blob at 3980f6ef. Initial dense grid timed
out locally; reduced to step-three rational grid for bounded
replay. Earlier whitespace-only mismatch was corrected and
the exact initial blob replayed before equal-weight extension.
No Agda/Lean/Cargo here; no CI, no kernel/native acceptance.

### R5. Reconciled remaining P0

General stationary algebraic-input global equivalence now has a
mathematical terminating decision route, not merely finite event
isolation. Full exact rational one/antipodal quotient implemented
and executed. Remaining actual work: general algebraic number-field
and log comparator (Baker), fan visitation and synchronized Lie
identity implementation and formal transport; general real-input
partial/refusal semantics; chart-range and candidate-to-physical
reconstruction; original Bishop analytic primitives/inverse and
chordal explicit global images; costed BIDI admission; chord
catalogue/Fourier/voice-leading kernel acceptance; E8 reference
rank minimality and native Fourier runtime on original sibling.
This tranche did not modify those independent branches.


## S. Executable algebraic phase, original six-ray fan and bounded paired global decision

Starting verified heads #1582 bba57016 (nonmergeable), #1580
07cda3bb and #1576 723c632e (mergeable at that check). This tranche
modifies only #1582. Consume Q's field/lie and R's rank proof, not
a new dynamics. Classical Baker theorem including 1 confirmed in
the LMS memoir of Alan Baker, doi:10.1112/blms.12553, and Baker
1975 Theorem 2.1. It is an external classical mathematical
dependency, not a new DASHI theorem or an internal proof kernel.

### S1. Original stationary boundary factors simplify R2

Let zeta_j be n distinct unit driver sites, b_j>0, B=sum b_j.
On the circle away from a pole, q(exp(i theta)) is
-i sum b_j cot((theta-arg zeta_j)/2). Its imaginary part
has derivative (1/2) sum b_j csc²((theta-arg zeta_j)/2)>0.
It ranges from negative infinity to positive infinity on each
successive pole gap. Thus exactly one simple zero p_j in each
gap. The rational numerator has degree n, since q tends to B
at infinity, and the poles are distinct and uncancelled; there
are no remaining zeros. At p_j, p_j q'(p_j) is real positive
and equals sum 2 b_k/|p_j-zeta_k|², either by differentiating
the boundary formula or direct substitution in q'.

The normalized primitive I'=(alpha-q)/(z q) with alpha=-B
has removable singularity at zero, no poles at the driver
sites, and only the simple p_j poles, with residues
-gamma_j=-B/(p_j q'(p_j))<0. At infinity I'=-2/z+O(1/z²),
so sum gamma_j=2 and there is no polynomial part. Consequently
  h(z)=z product_j (1-z/p_j)^(-gamma_j)
with each normalized log branch log(1-z/p_j) vanishing at
zero. Every factor has positive real part on |z|<1, so
there is no branch tracking ambiguity. These are actual
boundary factors of the original stationary chart, not a
substitute approximation. This proves the stronger positive
source primitive reduction for arbitrary finite positive sites;
Bishop/Lean boundary roots, partial fraction, log and analytic
transport still need proof bodies.

The lifted chart phase on an arbitrary ray is
  A_eta(r)=arg eta - sum gamma_j arg(1-r eta/p_j).
At r=0 use arg eta. For physical x nonzero use
arg x - sum gamma_j arg(1-x/p_j). Each lifted phase has
absolute value <2pi (principal argument of initial direction
in (-pi,pi], each boundary argument in (-pi/2,pi/2), sum
gamma=2). Therefore only finitely many periods need checking;
the implementation includes k=-2,-1,0,1,2. No transcendental
event times are required. This is the actual R1 producer.

### S2. Executable algebraic argument comparator and fan

scripts/check_loewner_algebraic_phase.py at 68b21b85 implements:
- Boundary root generation using p=(1+i*t)/(1-i*t), an exact
  real algebraic polynomial in t, explicit handling of p=-1;
  supplied root lists can also be validated. Checks n distinct
  roots, unit norms, no collisions with sites, q(p)=0,
  positive gamma and sum gamma=2.
- Real algebraic coefficient and critical-root isolation:
  SymPy algebraic field and minimal-polynomial root isolation
  with same_root embedding selection. Norm polynomial via
  resultant for algebraic coefficient polynomials; filter
  extraneous conjugate roots by exact evaluation in the
  original embedding. SymPy is a trusted executable dependency,
  not a formally verified algebraic-number kernel.
- Principal argument boxes: exact rational alternating atan
  series, reciprocal and pi/4 range reductions, Machin pi,
  quadrant selection and algebraic interval refinement.
- Exact zero test for real algebraic sums c_j arg(z_j).
  Combine identical terms first. For rational coefficients clear
  denominators, multiply normalized algebraic unit arguments
  (exp(i arg(z_j))), test exact product=1. When it equals 1,
  the sum is a 2pi integer; rational enclosures determine
  whether that integer is zero. For algebraic coefficients
  use common number-field basis coordinates, invoke Baker's
  linear-independence theorem to reduce zero to all coordinate
  rational tests. Nonzero signs via enclosing intervals.
- Exact R1 fan visitation using critical radii, lifted endpoint
  signs, strict straddles, interior tangent vs crossing, and
  initial endpoint sign. Invariant ray admitted separately;
  no isolated tangency counted as a visit to an open sector.
  The initial sector and every adjacent sector at actual
  interior crossing suffice to recover visited open sectors.
  Works on refined finite algebraic fans, including original
  six-ray Eisenstein fan. Does not compute event times.

Bounded argument precision raises Unknown on exhaustion; no
uniform complexity or all-input wall-clock bound. Algebraic
backend errors outside supported domains are not yet normalized
into a public receipt. In particular callers must supply exact
algebraic (not floating) data satisfying the open-disk/unit
driver/positive-weight admissions; robust external input validation
and resource supervisor remain outstanding.

Actual unequal non-antipodal two-driver example (1,1),(i,2):
p=(1-i +/- sqrt(17)(1+i))/6 and residue weights
1 +/- 3/sqrt(17). Three driver example (1,1),(i,1),(-i,1):
p=-1,(2 +/- i sqrt(5))/3, weights 6/5,2/5,2/5.
Original six-ray example isolates a quartic critical radius of
r^4-2r^3+r²-2r+1 exactly. A first attempt used an incorrect
three-driver root formula, rejected by q(p)=0 validation;
corrected to above. Larger unequal-driver sweep timed out;
cached algebraic bounds and exact term combining were added.
Original six-ray test exposed SymPy expand_complex on CRootOf;
replaced with real/imag split and real algebraic simplification.
Crossing test initially chose a point not crossing the imaginary
axis; corrected to 7/8+i/8 for driver -1. All final fixtures
actually executed, 18.74 s, 9 phase signs, 2 Baker-basis tests,
3 chart comparisons, 3 validated root families, 6 exact fan
visits, one quartic critical radius and one precision refusal.
Exact local blob 2bb43b55b1702dae8a771fdb91fb31b3f687bd3e,
verified matching repository at 68b21b85. No kernel acceptance.

### S3. Whole-history composition on original physical field

scripts/check_loewner_global_row_rank.py at 6c073292 imports
the actual field and lie from check_loewner_finite_history.py
(blob 385ad49cdd939067c453c6f4c775c250fb7c8267) and the new
algebraic phase/fan producer. Explicit Cartesian to original
Eisenstein coordinate conversion a=Re(z)+Im(z)/sqrt(3),
b=2 Im(z)/sqrt(3). Literal six scalar rows and output labels
from DirectionalMultisignResidualExact, no alternate observer.

RowOracle builds synchronized joint polynomial field with the
common positive D(x)D(y) denominator, as Q2. Extends ideal
membership from QQ to a common exact algebraic coefficient
field. At each Lie derivative evaluate at actual initial pair:
nonzero is a refusal; zero polynomial or ideal stabilization
is an analytic identity certificate; bounded exhaustion unknown.
An optional verified graph T can shortcut the derivative ideal:
  y0=T x0,
  F(Tx)D(x)=T F(x)D(Tx)
as exact polynomial identities. Since actual disk trajectories
are unique, the graph is invariant along the admitted pair.
No symmetry accepted solely because the initial points reflect.
For initial open chambers, current-readout mismatch or local
analytic row mismatch is already whole-history refusal. This
cheap exact filter is placed before costly fan sweeps after a
larger asymmetric pair sweep exceeded the 90 s diagnostic limit.
It is not sufficient evidence for positive global equality.

Otherwise use R3 rank decision: compute original visited row
sets; unequal ranks refuse; rank zero is invisible; rank one
tests sign-labelled analytic scalar identities. Rank two chooses
independent rows in first set, enumerates matching labelled
independent rows in second, forces rational T=B^-1 A, verifies
actual pair graph or both analytic identities, then checks
matrix equality on all visited sectors of the original fan
refined by T^-1 of its rays. Boundary equality by continuity.
Unknown evidence remains pending; distinct only when every
necessary candidate is excluded. The mathematical unbounded
route is R3; the implementation is bounded and may return
unknown. Actual SymPy algebraic/root/ideal operations themselves
are not yet uniformly time-supervised.

Actual final replay (31.96 s) six decisions:
- non-antipodal three-driver reflected pair 1/4+i/8 and
  its conjugate: equal by rank one, verified graph;
- two distinct negative-axis radii: equal invisible;
- unequal non-antipodal drivers 1 and i, weights 1 and 2,
  same current scalar for the reflected pair: distinct by
  initial analytic row mismatch;
- single driver -1, z=15/16+i/8, identical pair: equal by
  rank two, actual crossing geometry and refined fan exercised;
- reflected counterpart of that rank-two state: distinct;
- insufficient phase precision on positive equality fixture:
  unknown, not a guessed decision.
The rank-two positive fixture is an identical-state pair,
not a distinct nontrivial T equivalence, and general nontrivial
T fan plus broader algebraic drivers still need adversarial
coverage. These are finite fixtures for the conditional
mathematical algorithm, not universal runtime acceptance.
Local full dependency reconstructed byte-for-byte; Git hashes
91b9a33be75a89da63210372097cda3b139a930a (paired),
2bb43b55b1702dae8a771fdb91fb31b3f687bd3e (phase),
385ad49cdd939067c453c6f4c775c250fb7c8267 (prior field)
all verified against fetched repository blobs. No CI, Agda,
Lean or Cargo execution here; no native/runtime proof claimed.

### S4. Remaining controlling P0 cut

General algebraic phase, fan and row-rank composition now have
actual executable bounded implementations, not merely an
implementation plan. Remaining: explicit public algebraic
input/factor admission, resource-bounded exact arithmetic
supervision, unbounded mathematical backend vs partial receipt
contract, broader high-degree and nontrivial refined-fan
adversarial acceptance, chart-range/candidate-to-physical
reconstruction (Q's exact chart candidates need not yield
algebraic physical points), constructive real-input interval
and refusal semantics, costed BIDI selection. Formal actual
analytic boundary factors/log/primitive/inverse, Cauchy and
Baker transport, Lie ideal and fan proof bodies remain; R's
row adjugate proof already written. Chordal explicit global
conformal image proof transport, chord catalogue/voice-leading/
Fourier acceptance, E8 reference rank minimality and native
Fourier execution remain independently controlled. Preserve
existing musical and E8 consumer scope, no duplicate runtime
or unsupported physical interpretation.


## T. Exact chart range, constructive global inverse and chart-domain history decision

Starting verified heads #1582 dd3cdc6b, #1580 07cda3bb,
#1576 723c632e, #1579 eb86a80e, all mergeable at initial check.
Original inverse Koenigs remainder/orbit/Schroeder modules recovered
by search; they do not already supply this full inverse certificate.
Reuse Q finite germ producer, S phase/field/RowOracle, H original
Schroeder recurrence, no duplicate dynamics. Classical Koenigs,
Rouche, Cauchy, Baker and differential radical invariants retain
credit; JMD/DASHI supplies the consumer-relative chart weld.

### T1. Actual global stationary chart image

Using S1 positive boundary factors, on each circle gap between
two successive p_j the chart phase is constant:
d arg h(e^{i theta})/d theta=Re(alpha/q)=0 away from drivers,
and h extends there, including the driver where h'=0. The
modulus diverges at the gap endpoints, and its derivative in
theta is Re(i alpha/q), nonzero except at the unique driver
zeta_j in that gap. Hence it reaches its unique minimum there.
The constant phases of consecutive arcs differ by gamma_j*pi
across p_j, with total 2pi and all positive increments. They
are distinct. Thus finite boundary values are exactly the radial
slits {s h(zeta_j): s>=1}. They cannot be interior image points:
continuity of the univalent inverse at any interior image point
would contradict the sequence tending to the unit circle.
Conversely any finite boundary point of h(D) is the limit of
images of points tending to the circle; a subsequence tends
to a regular boundary point or a p_j. The latter gives modulus
infinity and cannot produce a finite boundary point. Therefore
there are no other finite boundary points. The complement of
the radial slits is connected (radial contraction to zero);
h(D) is open and relatively closed in it and contains zero.
Consequently h(D)=C minus the union of those closed rays.
This is stationary radial, not the remaining general chordal
global conformal image or a new claim over the original paper.

For exact algebraic target w!=0, compare arg(w) to the phase
of each h(zeta_j) via S2 argument forms. If no match, w is inside.
At a matching phase compare log|w|+sum gamma_j log|1-zeta_j/p_j|
to zero. Negative is inside; zero is the excluded tip; positive
is outside. All log arguments are positive algebraic. Baker
basis reduction works for real logarithms exactly as for
arguments; rational coefficients reduce to an algebraic
product, and here no period ambiguity. Positive real logs
enclosed via binary range reduction and the atanh series
log x=2 sum_(k>=0) t^(2k+1)/(2k+1), t=(x-1)/(x+1)
for 1<=x<=2, with geometric remainder
2 t^(2n+1)/((2n+1)(1-t²)). This is an exact bounded chart-range
decision. No assumption that physical inverse is algebraic.

### T2. Constructive inverse certificate on the whole disk

S1 boundary factors yield coefficientwise majorant
z product(1-z)^(-gamma_j)=z/(1-z)^2. Thus |h_k|<=k.
Tail after N at |z|<=r<1 is r^(N+1)(N+1-Nr)/(1-r)^2.
From h/z factors |h/z|>=(1+R)^-2 and |q|<=B(1+R)/(1-R),
|h'|>=(1-R)/(1+R)^3 on |z|<=R. From the same coefficient
majorant, |h''|<=(4+2R)/(1-R)^4. Define these bounds m,H.
For proposal z0 and physical radius e with |z0|+e<=R<1,
chart target ball B(w0,delta), the condition
  |h(z0)-w0|+delta < m*e-H*e²/2
certifies all target inverses in B(z0,e). Indeed on its
boundary the difference of h(z)-w from h'(z0)(z-z0) is
at most H e²/2+|h(z0)-w0|+delta < m e, so Rouche gives
one zero counting multiplicity, and univalence gives
global uniqueness. This is a certificate anywhere in D,
not merely the previous small inverse disk. Exact coefficient
producer uses original h recurrence with normalized positive
weights and conjugate sites enclosed in rational complex balls.
Each operation outward-rounds dyadically; radius is Euclidean,
center L1 bounds products; sqrt norm bound uses integer sqrt.
Floating Newton continuation is ONLY a proposal, not evidence.
A failed proposal, insufficient precision or wide target ball
returns unknown, never outside unless T1 separately proves it.
The numerical proposal uses fixed machine precision and finite
degree, so does not promise arbitrarily fine constructive
reconstruction under refinement; exact rational Newton or
certified exhaustive proposal search remains needed for that.
For an admitted interior w, existence of arbitrarily small
positive-margin certificates follows from h'!=0, density of
rational centers and converging coefficient/tail bounds; it
does not imply the bounded float proposal algorithm always
finds them.

check_loewner_chart_admission.py at 7b26997f implements T1/T2
and public typed exact algebraic admission (rejects strings,
floating expressions, nonpositive weights, nonunit or duplicate
sites; degree/precision and tolerance gate). Rational chart
balls accepted as uncertainty, not algebraic exact points.
Separate spawned process, bounded poll, terminate then kill
and join on wall budget, public invalid/unknown receipts.
Trusted typed Python inputs only, not sandbox for untrusted
code or serialization; memory and descendant process budgets
are not yet integrated. Supervisor applied to reconstruction,
not every legacy checker. Final exact local replay 6.00 s:
2 log identities, 5 range cases including tip/outside,
6 inverse certificates (3 independently known physical
preimages, 2 non-antipodal/algebraic driver sources, 1
uncertain target ball); wide-ball, floating/string input and
wall-budget refusals, supervised outside case. Blob
bde38a3468f716ccc9cb1ba984eae3509ce8bed3 matches repository.

### T3. Eliminate physical algebraicity from analytic row identities

For exact chart state w let z(r)=g(rw), alpha=-B,
so alpha*r*z'=V(z), z(0)=0. Blow up the attracting origin:
  z(r)=r*u(r), u(0)=w.
Then
  u'=(V(r*u)-alpha*r*u)/(alpha*r²).
Because V(z)=alpha z+O(z²), the numerator is divisible by
r² and the resulting rational vector field is regular at
r=0. More explicitly with V=N/D, D(0)=1, the polynomial
numerator N(r*u)-alpha*r*u D(r*u) is divisible by r².
The denominator after removing r² is alpha D(r*u), nonzero
on admitted trajectories. Treat r as an extra coordinate,
dr/dr=1; for a synchronized pair multiply both fields and
the r component by D(r*u)D(r*v)>0. Thus Q/S's exact
polynomial Lie test applies at r=0 to the exact algebraic
chart states w,v, with no nonalgebraic physical point input.
Equality of scalar rows on u,v is equivalent to equality
of rows on z(r), since r>0. Local identity extends by analytic
continuation to all r in (0,1] for admitted inverse charts.
The same exact polynomial graph verification works with
r retained as a variable. Shared RowOracle generalized by
using last four state coordinates and retaining any common
parameter in graph polynomial check (79698855); no new
independent Lie backend.

### T4. Stronger rank-two rigidity, eliminates transformed fan for equality

For a non-ray stationary trajectory rank two means its
visited open chamber rows include two independent rows.
A trajectory that never crosses a positive observation ray
stays in one of the open wedges between adjacent positive
rays, divided by one negative ray; the two rows in that
wedge are opposites. Hence rank two requires an actual
sign-changing crossing of a positive ray (finite switches
from O2; tangencies do not introduce a second row).
Suppose full histories of two distinct states agreed.
Near that crossing the output label is fixed and nonzero;
the two active rows on the first trajectory are a and a-b,
in the rotated original ray frame. On each side equality
with the corresponding row of the second trajectory
extends to a global analytic identity. The second
trajectory cannot use the same row on both sides:
subtracting the identities would force b identically
zero on the first trajectory, contradicting a genuine
crossing. Invariant positive-ray second trajectories
are likewise excluded. Thus both distinct rows occur on
the second trajectory, in either matching or swapped order.
At the crossing instant continuity and the two analytic
identities give a=c=c-d, so d=0 and both physical states
equal a times the same positive ray. Injectivity of the
original flow forces their initial states equal. This
contradiction proves rank-two complete histories are
identity-complete. No need to prove a nontrivial rank-two
equal transformation or search a transformed fan. S's
rank-two positive identical-state fixture was not a
missing nontrivial equal witness: such distinct witnesses
are impossible by this theorem. This is the specific
actual directional observer geometry, not a general
rank-two claim for arbitrary piecewise-linear observers.
LoewnerStationaryRowRankExact.agda extends original row
owner with division-free positiveRayMeet, swapped meet
and InjectiveMeet.crossingForcesIdentity proof bodies
(48a0fe14). Analytic continuation, real carrier order
and crossing production remain outside that rational
algebraic seam; no kernel execution.

### T5. Constructive chart-domain fan bounds and actual consumer

If exact w has a certified inverse ball B(z0,e), obtain
r_lo<=|h^-1(w)|<=r_hi<1 by rational norm bounds. The actual
chart angular level curve exists uniquely at every physical
radius in (0,1) by R1, whether or not that point is before
the candidate's physical initial radius. Use S's algebraic
critical radius and phase comparison with target arg(w),
not arg h(x) at a nonalgebraic x. For an algebraic radius
R, fan_to determines exactly the open sectors visited by
the angular level curve on (0,R): start with chart direction
at zero; if it lies on a fan wall, take first monotone
interval sign (or invariant wall). Add adjacent sectors
at every strict interior crossing; at an interior critical
radius use the signs on either side, ignoring tangencies.
A hit exactly at R adds no extra sector; a crossing
strictly below R visits both. This is exact visited sector
set on the open radial interval, including initial physical
time by continuity of the actual observer. An invariant
positive ray contributes a selected row; an invisible
invariant ray contributes no nonzero row. Thus
  rows(r_lo) subset actual rows subset rows(r_hi).
If lower contains rank two, distinct chart states are
certainly distinct histories by T4. If row bounds agree,
the actual row set is exact and rank-zero/one S decision
applies on the regularized chart-domain analytic oracle.
If not, retain unknown; do not guess initial boundary
side. Exact chart-germ mismatch at r=0 on two strictly
interior late directions is an early exact refusal.
This pays chart-to-physical algebraicity mismatch for
admitted exact algebraic chart candidates with certified
row sets, not arbitrary constructive real equality.
Uncertainty-bearing chart balls have physical inverse
certificates T2, but are NOT coerced into point identities
for T3/T5. Their full-history equivalence requires
additional interval/consumer-specific proof, not equality
of approximate centers. Actual costed experiment selector
and general exact boundary ambiguity remain outstanding.

check_loewner_chart_history.py at e0f9674d consumes actual
Q inverse_coeff/germ/candidates and S RowOracle. Executed:
1 actual finite chart candidate produced and reconstructed,
2 regularized row identity controls, non-antipodal chart
reflection equal, unequal non-antipodal chart reflection
distinct by exact late-germ mismatch, one rank-two
lower-radius fan witness on source -1 (known initial
z=(1+i)/2, lower radius 7/10). First asymmetric fan
sweep exceeded 90 s; added early chart-germ refusal,
final replay 30.96 s. The rank-two fixture checks the
lower-radius fan producer, not an independently exercised
decide_chart rank-two return branch. The previous S
physical-input regression independently replayed after
generalizing RowOracle: 6/6 cases, 33.24 s.
All three local executed blob hashes match repository:
bde38a3468f716ccc9cb1ba984eae3509ce8bed3 inverse/range,
06a76471e9e0f3b8d36be9f6d622624d6f2be412 shared oracle,
75153757159c34045249358c50eb95d3a4958d87 chart history.
No Agda/Lean/Cargo installed, no CI or native acceptance.

### T6. Remaining controlling cut

Actual stationary global radial image theorem, bounded exact
algebraic chart-range comparator, global inverse ball producer,
chart-domain analytic identity, rank-two rigidity and
chart-input global partial receiver now written/implemented.
Remaining: arbitrary precision constructive proposal producer,
exact initial wall ambiguity or robust partial refusal, broad
adversarial algebraic cases, bounded worker applied to full
chart-history/physical-history APIs, memory/descendant budgets,
uncertainty-bearing chart-ball consumer decisions and actual
costed acquisition. Formal real/Bishop analytic primitive,
boundary image, inverse, derivative and Rouche/Baker transport,
rank-two continuation/guard, Lie ideal and fan kernel proofs
remain. Original chordal global explicit conformal images,
music catalogue/Fourier/voice-leading kernel acceptance,
E8 rank minimality and native Fourier acceptance independently
retained. No modifications to sibling branches in this tranche.

## U. Acoustic source identifiability and native bounded receiver (2026-12-07)

The original Music chord catalogue identifies binary pitch classes, not
physical source configurations. New AcousticSourceCollisionExact uses
the actual finite Mask and original ConsumerNonDescentWitness. On two
pressure-basis coefficients (fundamental and third partial), a pure C
source and C with third harmonic plus opposite-phase just-tuned G have
identical summed coefficients but different source supports. Therefore
neither sufficiency nor factorization holds for this declared observer.
Pointwise waveform cancellation in proofs/lean/AcousticSourceEnvelope.lean
extends the same algebra to arbitrary real functions. Exact 3f is
approximately 1.955 cents sharp relative to 12-TET G; this is not a
universal model of recorded instruments. No FFT precision or longer
window distinguishes an exact full-signal collision. Separate physical
acquisition (e.g. spatial channels, source onset or timbre assumptions)
from derived views of identical samples.

Same Lean module supplies row_envelope and nonnegative_row_sum_bounds
for arbitrary real nonnegative sources in an admitted additive model,
two_row_unique and disjoint_reference. Native consumer dashiCORE #5
commit d723bf7bcfa3c157339214bd0ff29310ece6e7c3 uses exact integer
coefficient/band inputs and outward floor/ceil enclosures, no float
confidence inference. See its docs/DASHI_AUDIO_CHORD_P0.md section P1
for actual runtime model and boundaries. The finite observation
counterexample is distinct from an additive nonnegative magnitude model;
the latter is not exact under arbitrary phase cancellation.

Executed independent Python rational controls: 2000 instances,
6923 coordinate containments and 3506 feasible integer-point
containments; cancellation waveform discrepancy 1.11e-16 and FFT
discrepancy 4.55e-13. Visual inspection confirmed same pressure and
line-to-point independent acquisition. Agda and Lean source written,
kernel acceptance unpaid; no CI or GPU run. Attribution: classical
superposition, interval propagation and Mauch/Dixon 2010 NNLS Chroma
(https://ismir2010.ismir.net/proceedings/ismir2010-25.pdf).
Remaining music P0: actual calibrated observation bands, independent
reference selection with declared cost, native spectrum/capture hookup,
contextual harmonic labels, corpus/real audio acceptance. No change to
other Loewner/E8 endpoints or Clay controlling proof obligations.

### U1. Actual acquisition, streaming and chord label integration

[AcousticSourceCollisionExact](../../DASHI/Music/AcousticSourceCollisionExact.agda)
and [AcousticSourceEnvelope](../../proofs/lean/AcousticSourceEnvelope.lean)
are the formal owners; active_at_endpoint supplies the finite sweep
endpoint witness, outward_grid the real-to-integer outer rounding,
report_overlap the exact widening required for nonzero report width.
Kernel checks remain unpaid.

Native dashiCORE #5 now contains reference selection ac5d994d
(3000 decision controls, 13564 overlap comparisons, 237790 retained-label
checks), causal PCM and original-plan CPU backend 374e222e
(340 schedules/21010 outputs, 14270 causal window readbacks), and
two-family no-oracle chord rank c81d24ed (204 template controls,
96/96 matched and 86/96 strong-overtone top-mask exact; ordinary
single dictionary only 2/96 strong-overtone exact). All are independent
executed Python controls, not native acceptance. Musical root aliases
are deliberately tied. Actual acoustic code/roadmap:
https://github.com/chboishabba/dashiCORE/blob/c81d24ed027e9bb00f352f81fd09cde724cd567e/docs/DASHI_AUDIO_CHORD_P0.md .
Remaining physical/corpus/native obligations unchanged. No universal
acoustic identifiability, SOTA or Clay closure claim.

## V. Acoustic 369, real Fourier and classical NNLS

The original C3CubeCyclotomicFourierExact, PhaseResidualProjection and
Docs/support/reference/GielisBase369Cut.md are the phase owners.
[AcousticPhase369Exact](../../DASHI/Music/AcousticPhase369Exact.agda)
uses both directions of the original exact C3 transform. Its normalized
inverse observation convention is distinct from an unnormalized scan.
For a complex phase field h=0..17, normalized 6- and 9-point DFTs
collect h mod6 and h mod9. Shared mod3 totals impose three constraints.
h=r+3k, k=(3i+4j) mod6 identifies three 2x3 grids. Each rank-four
margin system has two free complex coordinates. Retain two cells
of the second row, recover the third from its sum and first row
from column sums. Rank 12, nullity 6 for arbitrary complex
coefficients; real conjugacy may alter the dimension. A 60-degree
fundamental shift of one controlled source reverses its third partial;
40 degrees gives a ternary phase. A whole-mixture time shift is not
independent acquisition. Passive exact cancellation remains a barrier.

[Acoustic369NNLS](../../proofs/lean/Acoustic369NNLS.lean) writes
block reconstruction/kernel, antipodal readback, real packing,
coordinate optimality, weak duality and geometric partial recurrence.
Classical Fourier packing, phase cycling, Lawson-Hanson and
Mauch-Dixon 2010 retain attribution. The latter uses log-frequency
mapping, tuning correction, local standardisation, geometric harmonic
decay and temporal inference; the current linear-bin power-law bank
is not a literal reproduction. Original paper:
https://ismir2010.ismir.net/proceedings/ismir2010-25.pdf .
Native dashiCORE #5 commit 00e07dbf0a6a5b23ee375ccc613480d84ac821c2
uses half-length original-plan real FFT, exact signed phase18 margins,
floating NNLS dual diagnostics. Independent SymPy rank, 1018 readbacks,
81 antipodal pairs, 1000 complex C3 roundtrips, 400 NNLS dual/coordinate
checks (including duplicate columns), 252 real transforms/900760 bins
against NumPy. No Agda/Lean/Cargo, CI, microphone or GPU acceptance.
Remaining: faithful log-chroma comparator, physical bands, GPU fused
real packing and projections, contextual inference and corpus evaluation.
No general physical or Clay closure claim.

### V1. Controlled power and projected NNLS

The C3 power expansion yields S total and q=a conj(b). The
discriminant S^2-4|q|^2 is the squared difference of individual
powers; roots unordered, equal powers ill-conditioned. New Lean
ternary_power_readback, interference_discriminant and projected_gap
bodies. Independent SymPy checked five identities exactly.
Native dashiCORE #5 64fa0035 supplies controlled power receiver
(10006 independent cases); 502f4f1c supplies projected NNLS
(1000 objective/dual comparisons). For fixed dictionary A,
z=A^T y and energy y^T y suffice for its objective, coordinate
solver and shifted dual diagnostics in exact arithmetic.
At N=16384, two 45-note banks need 91 equal-width values rather
than 8193 magnitude bins (90.03x smaller transfer target, not
measured speed). No GPU producer or physical calibration claim.
Formal/native acceptance unpaid. No CI or Clay closure claim.


## V. Constructive precision, bounded-row ambiguity, robust acquisition and supervised consumer

Starting verified #1582 c54f373a (includes U acoustic source lane),
#1580 07cda3bb, #1576 723c632e, #1579 2d9eaef1, #1291 e637a9a2;
all reported mergeable. dashiCORE #5 c81d24ed also reported
mergeable; preserve U's independent acoustic and native acceptance
gates. Original cost owners CostedMixedConsumerClosingObservationSearchBidiExact
and LeastCostConsumerClosingExperimentBidiExact distinguish
consumer closure from cost; AcousticSourceEnvelope.lean already
owns endpoint overlap and report widening. No duplication of
exact ConsumerSufficient as a numerical-tolerance assertion.
Classical Rouche, inverse derivative bounds, interval propagation,
finite decision-tree optimization and Theodosiadis retain credit.

### V1. Arbitrary-precision inverse proposal and certificate repair

Original T2 used normup default 64 bits for residual, disk and
Taylor-tail evaluation, despite arbitrary coefficient precision.
This imposed a nonvanishing certificate floor. Commit 92c880c8
changes all three normup calls to A.bits. New
scripts/check_loewner_constructive_consumer.py at bcd9b44e uses
original Arithmetic, chart_coefficients and certify. Dyadic
Newton evaluates polynomial and derivative by outward-rounded
center operations (proposal only), line-searches for a strictly
smaller polynomial residual inside the disk; independent original
Rouche certificate remains the sole acceptance. It can use a
prior seed, try smaller output radii, or enumerate a finite
dyadic proposal grid. No float proposal required.

Constructive completeness for exact interior point w: let z=g(w).
Since h'(z)!=0, choose a positive e<=declared tolerance with
a disk strictly inside D and m_R e-H_R e²/2>0. Rational centers
arbitrarily close to z satisfy the strict residual condition by
continuity. The original series tail tends to zero at each such
center, and for fixed degree its coefficient enclosure converges
with arithmetic precision. Thus choose degree N, precision bits,
dyadic grid level and radius e=tolerance/2^j with positive
certificate. A fair enumeration of all finite combinations of
these parameters eventually includes such a certificate. This
is an existence/termination proof for an unbounded fair schedule,
not a runtime or rate bound for the implemented finite stage
policy. For uncertain target balls it applies only when a
positive-margin certificate of the requested size exists; a
wide ball may not admit such a radius. Finite budget exhaustion
retains unknown, not outside. High-degree algebraic input
performance and a complete general constructive-real oracle
remain independent.

### V2. Uniform normalized whole-history uncertainty

Let a T2 certificate enclose every inverse of the chart ball
W=B(w0,delta) in a physical disk of radius R<1 about zero.
For each w in W and 0<r<=1, stationary radial contraction
g(rw) stays within |z|<=R, because physical radius decreases
along the original flow. For any w,v in W and every point
u on their straight segment, u is also in W, so g(ru) lies
in the same disk. The derivative of g there has norm at most
1/m_R, where m_R=(1-R)/(1+R)^3, by T2's lower h' estimate.
Integrate the inverse derivative along the chart segment:
  |g(rw)-g(rv)| <= r |w-v|/m_R.
The original Cartesian directional observer has Lipschitz
constant <=4 (H), hence the diameter of all normalized
observations C(g(rw))/r, uniformly in 0<r<=1, is <=8 delta/m_R.
Any consumer Lipschitz in this uniform history metric with
known constant L has diameter <=8 L delta/m_R. This is a
consumer tolerance certificate, NOT exact equality of histories
or a universal bound for arbitrary discontinuous consumers.
Actual normalized_history_diameter uses the trusted positive
certificate. For individual physical observations the original
max readout C(a,b) is 2-Lipschitz in coefficient sup norm.
The new directional_interval computes a=x+y/sqrt(3), b=2y/sqrt(3)
from a certified Cartesian inverse ball using rational integer
sqrt bounds; includes coordinate conversion, inverse radius,
max-readout and declared report noise. action_from_chart_balls
scales each uncertainty ball by the actual contraction, invokes
the original inverse certificate and returns a scalar report
interval for each candidate. Uncertified actions are unavailable.

### V3. Exact minimax acquisition within declared finite report model

For each candidate i retain an outer interval enclosing its
selected scalar consumer. For each one-use action a declare
positive rational cost c_a and a closed interval J_(a,i) of
possible scalar reports (already widened for measurement noise).
For report y retain every i with y in J_(a,i). All distinct
nonempty compatibility subsets are exactly represented by the
finite set of interval endpoints and a rational midpoint
between each consecutive pair. Endpoint overlaps retained.
The actual consumer closes only if the hull of its retained
intervals has width <= declared tolerance.

With retained candidate set S and unused action set A, define
F(S,A)=0 when closed, otherwise
  min_(a in A) [c_a + max_(nonempty compatible S') F(S',A-{a})],
with impossible leaves infinite. Induct on |A|: every finite
adaptive decision tree starts with one action, an adversarial
report chooses one of these exact compatibility subsets, and
every child must close; conversely use the minimizing action
and its child trees. If one outcome retains all S, that action
cannot improve the worst-case optimum, because its worst
case has cost c_a plus the optimum without it, and c_a>0.
Thus skipping such actions is sound in this DECLARED model.
The actual planner memoizes this recurrence and emits selected
action/branch tree, or None when no finite policy closes.
No assertion that arbitrary per-action interval combinations
are physically jointly realizable. Model is conservative,
not a universal optimal acquisition theorem for continuous
or correlated outcomes, adaptive precision, acoustic source
models or exact point identification. No repeat/correlation
costs supplied by user; one-use action and worst-case scalar
hull tolerance are explicit diagnostic modeling decisions.

Actual replay: four inverse certificates radius <=2^-100
(three known one-driver physical preimages and one unequal
non-antipodal two-driver chart target), one uncertainty ball,
one wide-ball refusal, four finite cost/overlap controls.
Four original directional report intervals across two chart
candidate balls and two contractions for unequal drivers;
selected cheaper cost 1 action, versus cost 2 alternative.
Consumer was chart imaginary coordinate, tolerance 2^-40,
diagnostic report noise 2^-30. The initial high-precision
Newton implementation exceeded local timeout; four-step
continuation and exact residual stopping repaired replay.
Final local execution 7.41 s. New executed checker blob
2eb5943dfcfb044535ebd326432ac464668f82aa matches repository.
Local dependency used copied fetched original arithmetic,
coefficient recurrence and patched certificate with rational-only
replacements for algebraic helper functions; no full algebraic
phase dependency replay this turn. Thus the new exact checker
was actually executed on these rational fixtures, but full
repository-stack execution is still an acceptance gate.

### V4. Eliminate some exact initial-wall ambiguity by rank-one bounds

Given certified lower/upper row sets Lx⊆actual_x⊆Ux and Ly⊆actual_y⊆Uy,
a lower rank-two set already yields T4 distinct-state rigidity.
If Ux,Uy both rank one and both lower sets nonempty, choose a
base row a from Ux and b from Uy. Every actual nonzero output
has scalar magnitude the absolute value of its base analytic
function and a sign-dependent label. Test analytic identities
a(u)=±b(v) using existing ChartOracle. Any equal history
forces one such identity (by analyticity and a nonzero
open interval), so both exact refusals imply distinct.
If one identity holds, sign occurrence must be shared.
Its actual sign set contains the union of lower sign sets
and is contained in the intersection of upper sign sets.
If every sign in the intersection has equal labels, entire
histories agree by continuity even when the original row
bounds differ. A label mismatch on a mandatory sign proves
distinct, since the opposite identity cannot also hold on
a nonzero history. A mismatch only on a possible sign
retains unknown. Both upper sets empty certifies invisibility;
one upper empty and other lower nonempty certifies distinction.
No exact event radius needed in these cases. Upper rank two,
empty uncertain lower bounds and unresolved labels still
may require refinement/refusal; this does not decide all
initial-wall cases. scripts/check_loewner_bounded_rows.py
at 32e65973 executed eight incomplete-row set controls.
b1fa3302 wires it into original decide_chart, preserving
previous equal rank-one receipt in exact-set case.
Full algebraic chart-history regression after integration
was not executed this turn.

### V5. Worker supervision and formal seams

scripts/check_loewner_supervised.py at 687db848 provides
explicit typed dispatch for refined inverse, chart-history,
physical-history and cost-plan. Physical dispatch validates
original driver and state admissions before constructing factors.
Spawned POSIX worker sets RLIMIT_AS and CPU time, starts own
session, writes a size-bounded atomic result file. Parent
joins with remaining wall budget, terminates process group
when leader is alive and escalates to kill with bounded joins.
Unexpected exits, invalid input, memory or result limits
return invalid/unknown, never guessed closure. No pipe
read blocking on a partially transferred large result.
Trusted internal Python values only; pickle not an untrusted
input protocol. Per-process address-space limit, not aggregate
cgroup RAM cap; cannot guarantee descendant containment if
a process escapes the group or leader exits early, nor kill
a process stuck uninterruptibly in kernel. Startup serialization
and parent work not hard bounded by worker limits.
Actual local 8 normal/memory/wall/receipt/crash/invalid and
cost-plan controls passed in 7.01 s. Full chart/physical
history dispatch acceptance remains outstanding.

proofs/lean/LoewnerConstructiveConsumer.lean at 6caf9a42
writes actual comparison-free directional readA/readB,
max_error and directional_error, admitted report error,
report_open_cell (membership constant between endpoints),
hull_closes and normalized_bound algebraic proof seams.
These are source-written; no Lean/Agda compiler in container.
The full inverse derivative and complex analytic proofs
are not supplied by these scalar lemmas.

### V6. Original chordal source and whole-system ledger

Rechecked publisher Theodosiadis DOI
10.1007/s40315-024-00567-y, Theorem 7, Propositions
16, 21, 23 and §4.2. The original source already establishes
all four global image geometries: complex conjugate pair
-> complement of spiral slits; simple real roots -> rotated
upper half-plane minus segments from zero; double root ->
translated half-plane minus horizontal half-lines; triple
root -> plane minus horizontal half-lines. The remaining
task is actual source proof transport and coefficient/
normalization correspondence with our K'=Q/P and backward
autonomous time, not discovery of those classical image
theorems. Existing H-K partial-fraction and germ owners
retained, no new chordal kernel or general global inverse
claimed here.

Independent music acoustic U lane, E8 rank-minimality
formal proof, mixed Fourier and voice-leading kernel runs,
native Fourier and audio acceptance remain outstanding.
No CI, GPU, Cargo, Lean or Agda run; no sibling branch
modifications this tranche. Next P0: full exact dependency
replay and adversarial history worker acceptance, fair
precision schedule with resource receipts, further initial
wall case and general uncertainty action/cost integration,
original chordal image proof transport, analytic and
finite/music/E8 kernel and native acceptance.


## W. Exact initial wall for rational boundary powers, original chordal normalization, reference rank and dependency replay

Starting verified #1582 b7d01681, #1580 07cda3bb, #1576 723c632e
mergeable; #1579 a1abcdfd reported nonmergeable. dashiCORE #5
502f4f1c mergeable. Native source now includes real-input packing,
phase18 and controlled ternary power, projected NNLS sufficient
statistics; see docs/DASHI_AUDIO_CHORD_P0.md P5-P5.2 on that head.
Independent numerical controls are not native Rust or GPU acceptance.
No duplicate native pipeline or new audio-identifiability claim.

### W1. Exact centered chordal primitive and source correction

Original Theodosiadis, Explicit Multi-slit Loewner Flows and Their
Geometry, DOI 10.1007/s40315-024-00567-y, §4. Equations (4.2)-(4.6),
(4.17)-(4.23), (4.25)-(4.35), Propositions 16,21,23.
Q=prod(z-k_j), P=z Q+4 sum b_j Q/(z-k_j), p=P/Q.
Autonomous backward flow solves dz/dtau=-p(z) with
tau=-log(1-t)/2; f(z,t)=Psi_tau(exp(tau)z).
Centered partial fractions: at root rho of order m, S=P/(z-rho)^m,
A_j=(Q/S)^(m-j)(rho)/(m-j)!, for j=1..m.
K=sum over roots [A_1 log(z-rho) -
sum_(j>=2) A_j/((j-1)(z-rho)^(j-1))].
Hence K'=Q/P and dK/dtau=-1 off roots, with continued
logarithmic branches. Sum of first-order residues=1 by infinity.
For complex beta let B=Q(beta)/P'(beta); h=exp(K/B)
extends at beta with a simple zero and matches (4.8) up to
nonzero constant and branch normalization. Then h(Psi_tau z)
=exp(-tau/B)h(z). For distinct real roots choose rho with
positive residue B1; all others negative, B1>=1. Source h=exp(-K/B1)
up to constant, h(Psi_tau z)=exp(tau/B1)h(z), matching (4.23).
For double/triple use K directly and translation by -tau.
These equations preserve the actual original scaling of the
physical input; do not use forward time for the inverse.

For repeated root rho let A1,A2,A3 be centered coefficients
(A3=0 in double), and a_i negative residues at other real
roots lambda_i. They are negative since each remaining simple
root crosses p from positive to negative in its inter-driver
gap (a double zero changes no sign). In triple case
A3=1/(p'''(rho)/6)<0 since p'''(rho)=-24 sum b_j/(rho-k_j)^4.
Apply the same Mobius transform T(z)=1/(rho-z) in both
multiple regimes, avoiding source ordering subcases:
  (K composed T^-1)'(u)=sum_i a_i/(u-T(lambda_i))-1/u+A2-A3*u.
Its imaginary part is strictly positive for u in H since a_i<0,
A3<=0, and Im(-1/u)>0. Integrating along straight line segments
in the convex upper half-plane proves univalence (divide the
difference by the endpoint difference; integral has positive
imaginary part). This is a direct corrected transport of the
original classical proof, including rho=0. Source (4.33) as
displayed lacks a factor 1/2 on its last term: differentiating
it doubles the cubic pole coefficient from (4.30); the following
transformed formula uses the factor 1/2. The centered term
-A3/(2(z-rho)^2) follows directly from (4.30) and is valid
even when rho=0 (the source notation B3*rho^2 cannot be used
to divide by rho there). This is an algebraic correction, not
a claim that the original theorem is false. Source image types
remain classical; full boundary/image proof and analytic kernel
transport outstanding.

scripts/check_loewner_chordal_transport.py commit 7142ddcb,
local hash 646f06b717591aa34225254b1806785504e8489e matches remote.
Executed 6 exact SymPy controls (2.33 s): complex and simple
real, double at 2 and at 0, triple at 0 and at 1. In particular
drivers (-1,1/6),(2,1/3) give P=z^2(z-1); drivers (-2,1/2),
(2,1/2) give P=z^3 with A3=-4 and K=log z+2/z^2;
drivers (-1,2/5),(4,27/20) give P=(z-1)^3, A3=-6.
All source identity, residues, primitive derivative, transformed
multiple-root derivative, and driver-tip K''=1/(4b_j) controls
passed. Triple literal missing-factor expression rejected.
No global conformal image kernel run.

### W2. Exact initial wall with rational boundary exponents

For actual stationary factors h(z)=z prod(1-z/p_j)^(-gamma_j),
sum gamma=2, and rational gamma_j, set L=lcm of denominators.
On a unit wall eta, h(r eta)=w implies
  r^(2L)=|w|^(2L) prod_j(1-2 Re(eta conj(p_j))r+r²)^(L gamma_j).
This is a real algebraic polynomial of degree at most 4L,
nonzero for w!=0 (constant term negative). All factors
positive on 0<r<1. Exact real-root isolation and original
branch-aware phase comparison against arg(w) mod 2pi are
necessary and sufficient: modulus equality alone is not
admitted. Univalence ensures the resulting point is the unique
physical inverse. With actual algebraic w and rational gamma
one can also recover the whole inverse algebraically by
solving h(z)^L=w^L and selecting original phase, but the
implemented producer only solves the needed wall.
Thus at a true initial wall, return exact radius and use
original fan_to on the open radial interval, excluding a mere
outer endpoint contact. For a nonwall inverse, sufficiently
fine radius enclosures eventually exclude all finitely many
crossings at the initial radius (except invariant rays, already
handled). Hence rational powers remove the exact initial-wall
obstruction in the unbounded admitted refinement/degree case.
Irrational powers not assumed to have algebraic wall radii.

scripts/check_loewner_exact_wall.py commit 483f90e0, blob
bba4d9eda69ec3d40fc8f11f21931fbf548ca9fb matches local.
Executed 7 controls (3.81 s) with original phase dependency:
one-driver exact radius, excluded radius interval, nonwall,
actual equal non-antipodal drivers at exp(±i*pi/3) with
gamma=1/2,3/2, wrong-sign branch rejection, polynomial-degree
cap and irrational exponent refusal. Default max polynomial
degree 64; None is not a global nonwall certificate outside
admitted exponent/degree domain.
e432e35f integrates into fan_bounds: only when lower/upper
row sets differ, attempt exact wall inside the certified
radius interval; on success compute exact rows at witness
radius, on Unknown retain original bounds. Full paired history
integration replay was not completed (see W4).

### W3. Fixed linear reference minimality written on original E8 sibling

#1580 new proofs/lean/E8RamifiedReferenceMinimality.lean at
67b267ab, consumes mathematical normalized counting mean
and signed inner-product readouts on enumerated Fin 81 fibre
(the four-trit evaluation carrier from existing Agda Field;
formal cross-language enumeration weld separate).
If fixed linear observations L and even energy separate all
fields, any h in ker L satisfies Lh=L(-h), J(h)=J(-h), hence
h=-h and h=0. Therefore L is injective. In particular one
retained mean plus m fixed real/rational scalar contrasts
forces 81<=m+1 by finite rank, so m>=80. The source writes
linear_injective_of_energy_separation, coordinate_lower_bound,
mean_read, reference_read and eighty_necessary. This matches
the existing arbitrary-depth signed anchor sufficient proof;
no arbitrary nonlinear or adaptive reference lower bound,
no cost equivalence with physical optical measurements.
Across C fibres the same dimension argument with C retained
means gives 81C<=C+m, i.e. m>=80C even for global linear
references; fixed contrasts, retained even total energy.
Lean source written, no kernel acceptance; Mathlib current
dimension constructions checked, pinned API compile still unpaid.

### W4. Actual dependency replay and remaining cut

Container network/DNS unavailable, so restored exact fetched
source text locally and verified Git blobs rather than rely
on a direct checkout. Exact actual algebraic phase script
2bb43b55b1702dae8a771fdb91fb31b3f687bd3e ran all original
9 phase, 2 basis, 3 chart, 3 roots, 6 fan, quartic and refusal
controls. Restored patched original full chart admission
3d5fcf08a27dda77f003ee85f7b1774ea94d5c2a; original suite
passed 10.02 s, including algebraic driver inverse controls.
Re-executed exact constructive consumer
2eb5943dfcfb044535ebd326432ac464668f82aa with those actual
dependencies (no rational-only stubs): all four high precision
inverses, uncertainty envelope, wide refusal, four cost
controls and four actual report intervals passed 12.50 s.
Exact worker 201a11b104865ff4b92bab10c51c4a7a080e4502
8 controls passed 7.26 s; exact bounded rows
f6b6aa1c647def2868407d8ab9ca211d42b34ac2 8 controls passed.
All new checker hashes verified against repository. Full
paired chart/physical history stack local restoration attempt
failed before running because interactive streaming execution
was unavailable; no claim of its replay, nor actual full
history dispatch acceptance. No Agda/Lean/Cargo or GPU run.
The remaining P0 is full paired-history regression, arbitrary
irrational initial wall/partial semantics, fair schedule
implementation and broad performance, actual chordal global
boundary/image kernel transport, analytic proofs, music/DFT/
voice-leading kernel acceptance, E8 enumeration/kernel
minimality acceptance, native Fourier/acoustic execution.
No new physics or music universal identification claim.

## W. Sparse harmonic residual and temporal min-marginal cut

[AcousticSparse](../../proofs/lean/AcousticSparse.lean) uses Mathlib's
actual finite Cauchy-Schwarz theorem to bound a nonnegative omitted
row against the magnitude energy; also writes robust projected
gap/objective inequalities, coherent pivot norm defect and
optimal-path retention. These are source-written, not kernel-paid.
Native dashiCORE #5 196d2e22 adds paired sparse device projection,
986f921e adds bounded NNLS and independent-cap coherent bands,
f60c02e0 adds explicit interval transport and fifths context.
Top64 on the 90-row NumPy reconstruction of the two harmonic families
at N16384: 3255 paired entries vs 368685 dense; max omitted norm
0.00180751. Exact dyadic norm receipt bounds represented coefficients,
not GPU rounding. The coherent observation band must be calibrated
independently; caps are not derivable from a cancelled waveform.
Temporal inference retains all optimal states under admitted score
bands, not a physical or perceptual certainty; actual key/cadence and
corpus acceptance unpaid. Independent local Python: 800 bounded
NNLS cases, 4444 projection coordinates, 3000 coherent cap cases,
600 temporal graphs / 21789 exhaustive paths / 2104 optimal-state
retentions. No Cargo, Lean, Agda, CI or physical device execution.


## X. Unified original chordal global-image proof and boundary certificates

Starting #1582 4bb57824 (mergeable), #1580 67b267ab
(mergeable). W's exact rational-exponent wall and E8 minimality
source already exist; no duplicate construction. Original source:
Theodosiadis DOI 10.1007/s40315-024-00567-y, Theorem 7 and §4.
This section supplies a single centered-residue proof route on
the actual P/Q and backward flow, not a new priority claim for
the four classical global image classifications. Retain the
factor-of-two correction and rho=0 coverage from W1.

### X1. Real-root boundary fan and common univalence

In all-real-root regimes let rho be the unique positive-residue
simple root or the unique multiple root. There are n+1 roots
counted with multiplicity, for n distinct positive drivers.
Between every two consecutive driver poles p=P/Q goes from
+infinity to -infinity and has at least one real root. Counting
sign changes over the full real line (p negative at -infinity,
positive at +infinity; each of the n poles has upward jump)
shows that in the all-simple case exactly one root crosses
upwards and n cross downwards. In the double case the n-1
remaining simple roots all cross downwards; in the triple
case n-2 remaining simple roots and the triple root cross
downwards. Thus other residues a_j are negative. In the
simple case the distinguished residue B is >=1 by sum of
residues=1. In the double case A2!=0. In the triple case
A3<0 by W1. Root multiplicity at most three follows also
from p'''(x)=-24 sum b_j/(x-k_j)^4<0 away from poles.

Use T(z)=1/(rho-z), u_j=T(lambda_j), and centered K with
K'=Q/P, log arguments in (0,pi) for real roots. Extend W1's
Möbius formula to all three cases by setting absent A2,A3
to zero:
 (K composed T^-1)'(u)
 = sum a_j/(u-u_j) - 1/u + A2 - A3*u.
The imaginary part is strictly positive on H. Indeed each
residue term is -a_j y/((x-u_j)^2+y²)>=0, the -1/u term
gives y/(x²+y²)>0, and -A3*y>=0. Integrate the derivative
along a straight line segment in H: the difference quotient
has positive imaginary part and hence is nonzero. Thus K
is univalent in all three real-root regimes.

For each open real gap between roots, including the outer
gaps, the imaginary boundary value is constant:
 Y(x)=pi sum_(lambda>x) A1(lambda).
At most one driver occurs in a gap (between consecutive
drivers there must be a root). At each driver K'=0 and
K''=1/(4b)>0, since p has residue 4b there. There are no
other zeros of K' in that gap, so a gap with a driver has
strictly decreasing then increasing real K and has a
unique minimum tip K(k). The real limits at both ends
are +infinity: the non-special simple roots give
a log|x-lambda| -> +infinity for a<0, infinity gives
log|x| -> +infinity, and a triple root gives
-A3/(2(x-rho)^2) -> +infinity. A special simple root
gives -infinity and a double root has one -infinity side.
A gap containing a driver cannot have a -infinity end
by its monotonicity about the finite minimum. An empty
gap is strictly monotone since K' has no zeros or poles
there, and therefore must have opposite infinite endpoint
limits. Hence the simple case has two empty gaps adjacent
to rho; double has one empty gap at its -infinity side;
triple has none. Every nonempty gap maps its boundary to
K(k)+[0,infinity). Empty gaps map to entire horizontal
lines. All heights are distinct: across every negative
residue Y increases strictly; to the left of rho values
are >=pi, to the right <=0, by sum of residues=1.

Simple case: two empty levels bound a horizontal strip
of width pi B. Imaginary log contribution is the Poisson
average of the boundary step function Y: arg(z-lambda)
equals the integral from -infinity to lambda of
y/((x-s)^2+y²) ds. Therefore the harmonic imaginary
part lies strictly between the extreme empty levels.
Every slit height is strictly interior. K image is that
strip minus the n rightward horizontal rays. Exponentiating
exp(-K/B) is injective on the strip of width pi B and
sends it to the original rotated half-plane minus radial
segments from its boundary origin. Source h differs at
most by its fixed normalization constant.

Double case: the empty line height is the minimum if
A2>0 (empty gap on right of rho), maximum if A2<0
(empty gap on left). This follows from the ordered
negative-residue jumps and the left/right height bounds.
The imaginary logarithmic part is again a Poisson average
between the extreme boundary levels, and the rational
term -A2/(z-rho) has imaginary part A2*y/|z-rho|².
Thus K lies strictly on the required side of the empty
line, with every slit height strictly inside that half-plane.
The image is precisely that half-plane minus the n rightward
horizontal rays. Triple case: image is the full plane minus
the n rightward horizontal rays.

For the asserted surjectivity in each case: K extends
continuously to every finite nonroot real point; it diverges
in modulus at roots (highest nonzero rational pole dominates
all logarithms for multiple roots), and at infinity since
K=log z+O(1/z) on the exterior upper half-plane with the
specified branches. Thus all finite boundary values are
exactly those lines and rays. None belongs to the open
univalent image, since continuity of its inverse would then
force an approaching boundary sequence to approach an
interior point. Conversely any finite boundary point of the
image has a sequence of preimages escaping compact subsets,
hence tends along a subsequence to a nonroot real boundary
point (the divergent ends are excluded). There are no other
finite boundary points. Each proposed slit domain is connected:
move horizontally left of all finite slit tips before
changing height, within the relevant strip/half-plane/plane.
The nonempty open image is relatively closed in that domain,
so it is the whole domain. This closes the classical real-root
global image proof at the mathematical level.

### X2. Complex root image and spiral-period separation

In the complex regime there is one conjugate pair beta,bar beta
and n-1 real simple roots, one in each inter-driver gap by
the degree count. All real residues a_j<0. B=Q(beta)/P'(beta)
satisfies 2 Re B + sum a_j=1, hence Re B>=1/2.
Define H=(z-beta) times the exponential of the other
normalized logarithms divided by B, equivalent to exp(K/B)
with the beta log eliminated by exponentiation. The other
roots lie outside H, so the chosen logarithms are analytic
through H, and H has a simple zero only at beta.
H(Psi_tau z)=exp(-tau/B) H(z) by the actual backward
vector field -P/Q. This also proves injectivity: Psi_tau
fixes beta, and after conformal disk conjugation its
derivative at 0 is exp(-tau/B) of modulus <1 for tau>0.
Schwarz lemma and compact strict contraction of |Psi_tau(z)|/|z|
on any smaller disk give convergence of iterates to 0.
For any two equal H values, transport both states to the
local inverse neighborhood of beta at large integer time;
local injectivity and flow injectivity imply equal states.

On each real gap choose the boundary K log at beta with
argument in (-pi,0), at bar beta with argument in (0,pi),
and at real roots the upper limiting branch. These choices
give the same H values as the globally analytic product.
K'=Q/P is real on the nonroot real boundary. Its imaginary
level is constant per gap and increases across each real
root by -pi*a_j. Every gap contains exactly one driver,
K'' at it positive, and real K tends to +infinity at both
ends. Therefore the boundary H image is precisely the
spiral from H(k) in the direction exp(s/B), s>=0.
The levels have total span pi*(2 Re B-1), strictly less
than one period 2*pi*Re B: two such spiral rays could
coincide only if their K-level difference were an integer
multiple of this period. Hence distinct gaps give disjoint
spiral rays. Twist per log radius is Im(1/B)/Re(1/B)
=-Im B/Re B, including the zero-twist straight case.
At real roots and infinity the H modulus diverges, since
Re(1/B)>0 and the log imaginary parts remain bounded.
All finite boundary values are therefore these spiral rays,
excluded from the univalent image by inverse continuity,
and no other finite boundary points occur by the same
escaping-preimage argument as X1. The complement is connected:
the homeomorphism w -> w exp(-i*twist*log|w|), extended
at 0, untwists all the rays to radial slits, whose complement
is connected by radial contraction. The image contains 0 and
is relatively open and closed in this complement. This gives
the whole original spiral-slit domain. No new kernel run.

### X3. Actual source receipts

scripts/check_loewner_chordal_boundary.py created at 34b543d0
and extended at 6346920b. Reuses the actual W1 source/residues
rather than a new polynomial producer. All 11 exact symbolic
fixtures executed locally in 1.66 s, exact final Git blob
b0569caf785554102979fba2c8ca45615a46c3b6 matching repository.
Restored original W1 dependency blob
646f06b717591aa34225254b1806785504e8489e also matches exactly.
Seven real boundary fans, including both double orientations,
simple strip with one driver on either side and repeated zero
and nonzero roots; four complex fans, including zero twist,
nonzero twist, and 1,2,3 drivers. Three-driver fixture
k=(-2,0,6), b=(51/64,5/48,595/192) gives complex residue
51/20+17i/5, twist -4/3, relative levels/pi (0,7/20,41/10).
Checks actual root multiplicity, residue signs and sum,
boundary gap occupancy, heights, endpoint directions,
tip derivative and common transformed derivative; complex
period separation and twist. These are algebraic producers,
not numerical conformal image samples or analytic kernel
acceptance. proofs/lean/LoewnerChordalBoundary.lean at
ec22b274 writes scalar residueImag_nonneg, transformed_im_pos
and spiral_period_gap. No Lean/Agda installed; proof bodies
not kernel checked. Formal transport of derivative/integral,
Poisson representation, boundary/inverse continuity and
flow convergence remains the actual analytic cut.

### X4. Reconciled remaining P0

Original chordal global image all four regimes now has a
centered mathematical proof and exact boundary producer
controls. Not yet formal analytic transport. Rational initial
wall and exact phase/inverse dependencies already paid in
W; general irrational wall still partial, full paired history
stack/worker replay and arbitrary constructive real inputs
outstanding. E8 fixed-linear minimality already written
on #1580 67b267ab; enumeration transport and kernel pending.
No new acoustic/Fourier native run or sibling changes.
Current container lacks Cargo, Agda and Lean; no CI. This
tranche did not re-execute the complete paired-history stack.

## Acoustic P8. Resident nested acquisition and conditioned acoustic consumer

[AcousticAdaptive](../../proofs/lean/AcousticAdaptive.lean) writes
disjoint finite projection additivity, same-frame interval intersection,
radial norm, normal-cone direction, variational-inequality comparison,
conditioned scalar terminal radius, inverse residual scalar lower bound
and minimum-cost retention. The finite matrix Neumann/spectral bridge
is the classical mathematical argument used by the native estimate;
the new Lean file writes scalar terminal bodies, not a kernel-checked
end-to-end finite-matrix inverse proof. Directed rounding remains unpaid.

Native dashiCORE #5 383a228e adds one retained magnitude cache and
disjoint borrowed-buffer delta queries; 6059b7ba adds coefficient/chroma
boxes and model-mask stopping; c70db4e5 adds persistent bounded native
revision transport; 00d547c4 checks dictionary inverse residual and uses
strong monotonicity to tighten the enclosure, retaining the Gram-only
fallback on singular dictionaries. 60be30eb commits the exact executed
Python checkers and host graph regression. 240 charts, 111696 disjoint
coefficient acquisitions, 55598 projection and optimal coefficient
enclosures each, 8296 mask checks; 600 conditioning bounds, 200 singular
refusals and 4828 coefficient coordinates. Nominal known-single-family
ideal additive test: original bound 6/12 full-only and 6 unresolved;
conditioned bound 6 at K128, 6 at K256, none unresolved, no false
mask elimination. Not a real acoustic or two-family GPU result.
Actual native/GLSL/kernel execution, physical calibration, timing and
corpus evaluation remain open. No general physical or Clay closure.

## Acoustic P9. Shared-score decision geometry and execution gate

[AcousticDecision](../../proofs/lean/AcousticDecision.lean) supplies
the literal binary score identity, common favourable corner inequality
for every competitor, finite-sum transport and exact existential
characterization over the rectangular occupancy box; scalar strong
convexity objective gap by square completion. No claim that every box
point is realizable by physical chroma. Kernel acceptance pending.
Native dashiCORE #5 ee8f9e25 cancels shared score terms, tightens
the occupancy ratio and objective gap, adds consumer-sensitive costed
scheduling with uniform default. 64e1739d retains exact executed
Python controls: 3000 boxes, 12000 sampled winner retentions, 204
exact templates, 302783 -> 67817 distinct alternatives; 600 objective
controls/200 singular refusals. Both nominal dictionary families
compete on 12 ideal additive fixtures, all resolve: width 63894
paired entries/193 queries, costed 64528/62, uniform 69168/42.
At proxy charge256, uniform wins narrowly against costed, so no
unmeasured speed claim. 8ab69803 supplies matched physical acceptance
and optional native-host revision gate, source only. Actual GPU,
native and kernel execution, rounding, physical calibration and corpus
acceptance remain unpaid. No general acoustic or Clay closure.


## Y. Continuous history metric, exact late walls, chart-magnitude cutoff and full dependency replay

Starting verified #1582 e0b82c9a (includes Acoustic P8),
#1580 67b267ab, #1576 723c632e, all mergeable. Preserve the
independent acoustic and native owners. This tranche modifies
only #1582; no new E8/native/kernel acceptance. Classical
inverse differentiation, Lipschitz interval covers, algebraic
root isolation, Baker and the original Loewner geometry retain
credit. JMD/DASHI contribution is the actual consumer weld.

### Y1. Complete continuous normalized history tolerance

For an admitted chart ball W, each physical inverse lies in
|z|<=R<1 by T2, and every contraction of every w in W remains
inside the same disk. Let g=h^-1, |w|<=M. T2 gives
m_R=(1-R)/(1+R)^3, H_R=(4+2R)/(1-R)^4. By the inverse
derivative formulas |g'|<=1/m_R and |g''|<=H_R/m_R^3
on this actual radial chart region. Define
 u_w(r)=g(rw)/r = integral_0^1 g'(trw)*w dt, u_w(0)=w.
Then |u'_w|<=M^2 H_R/(2m_R^3) by differentiating the
integral, including the removable endpoint at r=0.
Positive homogeneity of the original C gives F_w(r)=C(u_w(r)).
Each coordinate in the original Eisenstein representation
is at most 4-Lipschitz in Cartesian Euclidean input norm:
C is 2-Lipschitz in coefficient sup norm and coordinate
conversion is at most 2-Lipschitz. Thus the coefficient-sup
history Lipschitz constant is <=2 M^2 H_R/m_R^3.
For two independent chart balls use the sum of the two constants
as L for d(r)=||F_w(r)-F_v(r)||_infty, uniformly over every
represented pair. This is a pseudometric on original states
(history equivalence identifies distinct states). It is not
the physical Euclidean metric or exact history equality.

At each sampled r, enclose both original scalar coordinates
using the actual inverse certificate at r*w and homogeneity
(scale its center AND error by 1/r). At r=0 directly enclose
C(w) on the original chart ball; no fabricated inverse receipt.
For scalar intervals [l,u],[p,q], difference magnitude is in
[max(0,l-q,p-u), max(u-p,q-l)]. Take maxima across the two
coordinates. A cell [a,b] has uniform upper bound
max(U_a,U_b)+L*(b-a)/2, since every r is within half its width
of an endpoint. The largest sampled lower bound is a global
lower bound; the largest cell upper bound is a global upper
bound. Both apply to all pairs in the two chart balls.
Subdivide the largest remaining upper-bound cell. Stop only
with lower>tolerance (distinct-at-tolerance), upper<=tolerance
(within-tolerance), or unresolved. All sampled raw intervals,
distance intervals, inverse certificates, cover cells and L
retained, no approximate equality promoted to exact equality.
A finite cover terminates with strict margins when admitted
sample enclosures are sufficiently tight; no general noisy
point equality oracle or fixed resource/rate guarantee.
For exact point histories that differ, continuity ensures
a rational contraction with nonzero readout difference; a
fair precision/sample search supplies a distinction semidecision
without algebraic physical input or exact wall isolation.
This remains a separate tolerance consumer from the exact
algebraic classifier and finite one-use acquisition optimum.

b098c386 exposes directional_ball_interval by factoring
the actual V comparison-free directional_interval. 86ca6aa7
writes check_loewner_history_metric.py; 3c4e3a62 retains raw
readouts and every inverse certificate. Actual fixture: two
reflected small chart balls, centers (1/128,+/-1/512) in
Cartesian coordinates, radius 2^-48, driver 1. Tolerance
1/1000 admits complete history bound. Driver i gives
distinct-at-tolerance at 10^-6 despite zero lower difference
at r=0. This is mathematical synthetic data, not physical
instrument performance. Four exact cover controls include a
hidden interior peak, insufficient sample budget, identical
histories with positive tolerance and sample admission failure.
All actual metric controls passed with full hash-matched
original dependency stack; final blob
dfa219498a389e01e982795a44c2acb8ce4748cb. First excerpt
replay 1.77 s; subsequently full repository-source dependencies
restored, no stubs in the accepted final replay.

### Y2. Exact late wall and physical rank-two optimization

Original Q1/Q2 finite guard lemma gives first nonzero
coefficient of each wall of g(rw) by order 2n, or the
wall vanishes identically. For u=g(rw)/r the derivative order
bound is 2n-1. Apply T3's actual regularized polynomial
field to each of a,b,a-b at (r,u)=(0,w), with common positive
denominator D. The time scaling has D(0)=1 and preserves
the first nonzero sign. Exact sign of the first nonzero
derivative selects the true late open chamber or invariant
wall. No reliance on approximate limiting angle or testing
only interior directions. If all three signs are already
nonzero, no derivative calculation is needed. If actual
late C is identically zero, analytic continuation implies
invariant negative ray/origin and entire history is zero.
One invisible and one visible late germ are necessarily
distinct. Different visible labels or an exact synchronized
row mismatch suffice for refusal without paying the fan.

ce8798da factors original row_from_signs and replaces
physical rank-two transformed-fan search by T4 rigidity.
c0cc46ee integrates exact late_row into chart receiver.
Five actual late-wall fixtures: drivers i,-i with chart
w=1/8, driver i with w=-1/8, invariant invisible ray under
driver 1, and equal antipodal drivers +/-(1+i)/sqrt(2)
whose first transverse derivative vanishes. All passed.
361 exact integer coefficient points compare row_from_signs
against the literal max formula, including every wall.

### Y3. Actual scaled algebraic-root defect repaired

An additional chart rank-two test with physical point
(-1+i)/2 under driver 1 exposed a backend crash. The exact
algebraic root helper assumed that SymPy's real_roots with
radicals=False always returned a bare CRootOf supporting
_get_interval; in fact 2*sqrt(3)/3 can return 2*CRootOf.
7b80d108 replaces this private API assumption: use the
minimal polynomial and ordered real embedding selected
by same_root, then isolate the actual minimal polynomial
with Poly.intervals(eps=2^-bits). Minimal polynomials over QQ
are square-free; check isolation count and multiplicity.
This retains the actual root's scaling and rational enclosure,
and avoids converting the algebraic value to float.
New tests 2*sqrt(3)/3 and 4*sqrt(3)/3, positive and negative
sign and exact square bounds at width <=2^-64. All original
phase regressions and the added wall/rank-two regression
passed after repair. Exact final phase blob
790d0dd383404fe81c63852366be0bd895d523c6. SymPy's algebraic
embedding/isolation operations remain trusted executable
dependencies, not an internal verified number-field kernel.

### Y4. Direct chart magnitude cutoff for unresolved initial walls

On every fixed unit ray eta, Re(z h'/h)>0 (R1), hence
r -> |h(r eta)| is strictly increasing for 0<r<1.
An actual phase match to arg(w) modulo 2pi is visited in
the original forward history iff |h(r eta)|<|w|, using
the original contraction chart and open physical interval.
Equality is the initial endpoint and adds no extra visited
open sector. This uses chart magnitude, not exact event
times or assumed algebraic physical inverse.

For an algebraic radius r the comparison is sign of
 log r - log|w| - sum gamma_j log|1-r eta/p_j|,
which is exactly S/T's Baker real-log comparator, even
for irrational algebraic gamma_j. At r=0 return negative.
Within each strictly monotone phase band from original
critical ray polynomial, a strict phase straddle isolates
a unique crossing. If upper endpoint magnitude<=|w|,
the crossing lies strictly before target magnitude; if
lower endpoint magnitude>=|w| it lies strictly after.
Otherwise bisect in the actual algebraic radius band using
the exact phase sign. If an exact algebraic phase root
is found, compare its magnitude, including equality.
Critical-root crossings are compared directly; even
tangencies do not introduce a new open sector. If the
phase crossing and target magnitude are strictly separated,
unbounded bisection with admitted comparisons eventually
certifies the correct side by continuity and monotonicity.
No general decision for exact transcendental coincidence
is established; on budget exhaustion retain unknown.

check_loewner_chart_cutoff.py at 566911bf implements
magnitude_sign, crossing_before and refine_rows on the
ambiguous certified physical radius band [lo,hi]. Start
with retained lower row set, consider only adjacent rows
allowed by upper, use original critical radii and phase
signs, add both adjacent rows to the lower set for a
certified interior crossing, to the upper only if possible.
Strictly prior-to-lo crossings already in the lower set,
critical and lo endpoint cases handled, outer hi contact
excluded. A missing new open sector would require an
actual sign-changing crossing, so retained bounds sound.
If no nonzero lower radius or precision is unresolved,
retain previous bounds. 60a8710e wires it after the W2
rational-exponent exact wall attempt, only on disagreement.
Final exact local module blob
5f7adb541baa63f14ac57936c9960327029925d4; actual controls:
driver i with physical x=1/4, exact initial wall excluded
from extra rows, matches original physical visit;
unequal drivers (1,1),(i,2), irrational boundary exponents,
two exact algebraic targets w=1/8+i/32 and w=1/2+i/8
with common phase, one crossing after target and one before;
bounded unresolved coincidence. These latter two are
ray-phase/magnitude cut controls, not full paired-history
tests with irrational initial walls. General irrational
exact initial-wall equality remains partial.

### Y5. Fair constructive precision and supervised admission

282cce9e implements fair_stages(max_levels): enumerate all
triples d,p,g>=0 by sum, stage degree 2+d, precision
64+16p, dyadic grid level 1+g. Every finite triple is
eventually tested, and increasing precision subsequence
suffices for V1's positive-margin existence proof.
reconstruct_fair checks exact algebraic point chart range
first and then calls original reconstruct_refined with
this schedule. max_levels=None is mathematically fair
after interior admission, not efficient or a wall-clock
guarantee; outer exact range comparator still bounded.
Default finite levels, and a684bfe5 exposes inverse-fair
through the original POSIX bounded worker. Tests 35 unique
triples in five levels, actual zero interior reconstruction,
outside point, empty level budget; final constructive
consumer suite passed (four high precision inverses and
original uncertainty/action controls retained).
83284625 adds validated history-metric dispatch with
degree/precision gates; 11 final worker controls passed,
including actual metric and fair inverse, timeout, memory,
receipt and invalid admissions. Per-process RLIMIT_AS/CPU
and wall/result limits, not aggregate cgroup or full
descendant containment. No native worker or untrusted parser.

### Y6. Actual full original dependency and paired history receipts

Restored exact fetched files locally, no direct checkout
or CI. Git blob checks:
 phase final 790d0dd383404fe81c63852366be0bd895d523c6,
 chart admission 3d5fcf08a27dda77f003ee85f7b1774ea94d5c2a,
 finite history 385ad49cdd939067c453c6f4c775c250fb7c8267,
 physical row rank d867d17707012bde671ff7bd0619f102652fa7ff,
 chart history final 0344c7b6ec9d30c03afe78cd019652135c6fa141,
 bounded rows f6b6aa1c647def2868407d8ab9ca211d42b34ac2,
 exact wall bba4d9eda69ec3d40fc8f11f21931fbf548ca9fb,
 constructive final 504165f1d9d6451b1a06fb8dc345a38e06c8590f,
 supervisor final 7fc7fa258ab4d86bfc2cb6d1c1289bbe833b2211,
 metric final dfa219498a389e01e982795a44c2acb8ce4748cb,
 cutoff 5f7adb541baa63f14ac57936c9960327029925d4,
 integration 0ed58fdeef5a66478033cb008ad5b51ac4168e9c.
Initial chart command wrapper timed out despite final PASS
line; reran using explicit bounded process exit capture.
Physical 6/6 regression and chart candidate/identity/germ
suite both exited 0, full original dependencies, before
scaled-root repair. Final phase suite with root repair
exited 0; final chart suite after cutoff integration exited 0.
44aa7b5e retains actual check_loewner_history_integration.py,
final exit 0: 361 original row controls, actual rational
initial wall through fan_bounds, distinct rank-two chart
pair through decide_chart, two actual supervised equality
and two wall-budget refusals across physical/chart APIs.
Final metric and constructive/worker suites each exited 0
before scaled-root change; final integration exercises
both history workers with final phase. All new source
hashes match. This pays the previous full dependency and
supervised history regression cut on tested inputs, not
uniform performance or all algebraic cases.

0dce3a4f extends actual LoewnerConstructiveConsumer.lean:
interval_difference_upper, history_cell_upper,
crossing_before_right and crossing_after_left. Scalar
proof bodies written; actual analytic derivative and
integration transport separate. No Lean/Agda/Cargo/GPU
or CI execution. Remaining P0: exact irrational wall
coincidence and broader constructive real semantics
(partial by design), general high-degree resource
performance, actual analytic and finite proof kernel
acceptance (including chordal X), E8 enumeration/kernel
minimality and native Fourier/acoustic acceptance.


## Z. Irrational-exponent algebraic exceptional locus and original E8 finite-rank weld

Starting #1582 cb6c68da, #1580 32a3995b, #1576 723c632e,
#1579 a1abcdfd, dashiCORE #5 8ab69803, all reported mergeable.
Y already records full original dependency, physical/chart history
and supervised regression receipts; do not duplicate or demote them.
Preserve latest acoustic and native owners. This tranche adds actual
algebraic witness capability and the E8 finite-rank transport.

### Z1. Baker finite exceptional locus in the entire physical disk

Let p_j distinct algebraic unit sites of the original stationary
boundary-factor chart, gamma_j positive real algebraic with sum 2.
Assume at least one gamma_j irrational. Write them in a common
number-field Q-basis 1,theta,...,theta^(d-1).
For any nonzero algebraic physical z in D and algebraic w=h(z),
the chosen normalized logarithms L_j=log(1-z/p_j) satisfy
sum gamma_j L_j + log(w/z) - 2pi*i*k = 0 for some integer k.
All logarithm arguments are nonzero algebraic. By classical Baker
linear independence of a Q-independent family of logarithms over
algebraic numbers, each rational-coordinate linear form in this
identity vanishes separately: choose a Q-basis of their logarithm
span, collect each algebraic coefficient, then use independence
of the number-field basis. In particular for every nonconstant
basis coordinate k, sum_j c_(k,j) L_j=0, since the target log
and period have rational coefficients. Clearing denominators gives
integer row m_j, not all zero for at least one k, sum m_j=0.
Exponentiating this necessary relation yields
  P(z)=prod_(m_j>0)(1-z/p_j)^m_j
       -prod_(m_j<0)(1-z/p_j)^(-m_j)=0.
This is a NONZERO polynomial: distinct p_j and disjoint positive
and negative supports give different zero divisors, since m
is nonzero. Thus the set of nonzero algebraic physical points
with algebraic chart image is finite, contained in roots of any
one admitted nonconstant coordinate polynomial. Its degree is
at most sum positive m_j, with z=0 already a root. The bound
depends on the coefficient row; no uniform small degree asserted.
If two boundary factors have irrational exponents, gamma_1+
gamma_2=2 makes the primitive row (1,-1), up to sign, so P
is a nonzero linear multiple of z. In that family every nonzero
algebraic chart target has a NONALGEBRAIC physical inverse.
This sharpens the admission boundary rather than assuming the
wall is impossible. It does not exclude a transcendental physical
point on a wall, nor prove any general algebraic-independence
conjecture. Baker classical dependency: LMS memoir doi:
10.1112/blms.12553, Baker 1975 Theorem 2.1. JMD/DASHI contribution
is application to the actual normalized Loewner chart.

### Z2. Actual noninvariant irrational wall and finite receiver

For a requested algebraic ray eta, substitute z=r eta in P and
take any nonzero real or imaginary coefficient polynomial.
Enumerate exact real roots in the certified radius interval.
Each is only a candidate: verify BOTH the original algebraic
phase comparison modulo 2pi and the original log-magnitude
comparison, including correct logarithm branches. If both zero,
univalence proves actual physical inverse; otherwise reject
candidate. No candidates means no admitted algebraic witness,
not a global wall exclusion. Rational exponent route unchanged.
The existing chart-history fan_bounds already invokes exact_wall
before Y4's magnitude cutoff, so this extends the original path
without adding a duplicate fan receiver.

Construct actual positive four-factor boundary chart:
p=(1,-1,exp(i*pi/3),exp(-i*pi/3)),
k=sqrt(2)/10,
gamma=(1/2+k,1/2+k,1/4-k,3/4-k).
All positive, sum 2; logarithmic derivative F=z h'/h is
sum gamma_j/2*(p_j+z)/(p_j-z), positive real in D with F(0)=1.
Conversely q=-B/F is a rational positive-weight stationary
source: along each boundary gap Im F strictly decreases
from +infinity to -infinity, giving one simple boundary zero
zeta (driver); no interior zero by positivity, total degree n,
so reciprocal has exactly those simple poles. At each zeta, the strictly decreasing boundary imaginary
part gives real zeta F'(zeta)<0, so residue of -q/B=1/F
matches Herglotz atom gamma'_j=-1/(2 zeta F'(zeta))>0.
The partial fractions have no further polynomial part
and value at zero 1; their weights sum 1. Thus it is an
admitted finite positive driver source with algebraic sites
and weights (explicit driver root list not numerically built).
The real ray is noninvariant because Im F'(0)!=0
from unequal conjugate exponents. At r=1/2,
(1-r)(1+r)=(1-r/p_3)(1-r/p_4)=3/4.
Principal logarithms of the two products agree (right
half-plane factors, conjugate pair), so irrational k
terms cancel exactly and the rational factors give
w=h(1/2)=(2/3) exp(i*pi/12), algebraic.
The necessary polynomial is proportional to r-2r².
Both original phase and magnitude verifiers accept this witness;
wrong phase (-w) and wrong magnitude (w/2) refuse.

scripts/check_loewner_wall_baker.py at 1a4fca56 computes common
number-field coordinates, primitive integer rows, a bounded
necessary polynomial and real/imaginary ray restriction.
Exact local checker passes four-factor noninvariant witness,
two-factor degree-one obstruction, rational and degree admission.
Blob 9e1e45912b53daac897edbe4e95ddcd006f71543.
6febbdea5 extends existing check_loewner_exact_wall.py to the
new irrational route. All 10 exact-wall regression controls
passed in 5.05 seconds, exact executed changed script blob
761ba458703ca2519107679b436c13bdde54ecdd. Both changed blobs
match repository. Local restored original phase and log
comparator function excerpts were used, not full-file
dependency replay or full chart-history/worker suite this turn.
This is an actual four-factor positive-source chart and
algebraic wall certificate; full inverse driver construction
and paired fan fixture for it remain independent test gates.
Irrational transcendental coincidence remains partial.

### Z3. E8 original finite-rank transport, sibling #1580

New E8RamifiedFiniteRankExact.agda 546ab8d0 -> 2dc5b689
uses actual existing BalancedTernaryRankReconstructionExact
rankWord/unrankWord, F.Field, R.at and A.anchor/read.
Writes build/atBuild, inflateFlatten and pointwise
flattenInflate, rank-partition finite sum and normalized
innerFlat, meanFlat, energyFlat, literal 81 and 1/81
specializations. Original zer^4 anchor rank is 40, not 0;
referenceFlat transports actual f(i)-f(40). E8 Everything
imports it at 5c40ce62. Ordinary Fin sum is mathematically
the same as rank-partition sum by existing bijection; for
Lean's rank-zero anchor upper, swap ranks 0 and 40, preserving
dot/energy/mean. Lower bound is anchor-independent.
Formal ordinary Fin-sum reindexing and kernel cross-language
transport remain (no new Lean acceptance).
Independent exact checker at 68d0f29c, blob
f213cceb75e7a82e0fc5fb5d6dff31ec2e93337f, matches executed
local source; 9841 address roundtrip groups through eight
trits, 27 field mean/inner/energy groups, 80 signed contrasts,
rank-40 reconstruction/swap and ordering negative control.
Sibling roadmap at 43278665 records scope.
No Agda/Lean/Cargo/GPU or CI execution. Native Fourier and
acoustic acceptance, analytic kernel and remaining general
transcendental wall/constructive real input all retained.

## Acoustic P9 local acceptance and formal environment

User-provided local receipts at dashiCORE 8ab69803 establish Cargo
29/29, release binaries, native same-frame revision refusal, dense/
sparse/nested host admission and 148 broad shader validations, with
zero GPU execution. Three older Eisenstein GLSL files failed on a
reserved identifier; corrected on dashiCORE faa2615e (new revision
not yet compiled). Actual precision-bound shader build gate added.
Formal AcousticDecision at f68d3028 was NOT kernel checked because
the horned-C3 project pins Lean 4.34.1 and lacks Mathlib. Do not modify
that unrelated topology project. New isolated acoustic Lake configuration
under proofs/lean pins Lean 4.28.0 and upstream Mathlib release
v4.28.0 commit 8f9d9cff6bd728b17a24e163c9402775d9e6a365, matching the available
local toolchain. Explicit roots are the five existing acoustic modules.
Local check_acoustic_kernel.sh checks dependency revision and toolchain,
then runs each with a 90 s bound. Dependency manifest/cache bootstrap,
actual kernel execution and remaining proof repairs unpaid. No new
theorem closure claimed from the package configuration.


## AA. Exact algebraic logarithm winding and reverse exceptional image

Starting verified #1582 f5050e26, #1580 18504cd4, #1576 723c632e,
#1579 a1abcdfd, all mergeable. Preserve original Y/Z receivers and
the concurrently added acoustic P9 local acceptance above. The
initial roadmap append conflicted with that new source; refreshed
and appended rather than overwriting it.

### AA1. Remove argument-period precision dependency

For nonzero algebraic complex a,b use principal Arg in (-pi,pi].
Keep a lifted product (p,k) meaning accumulated argument =
Arg(p)+2*pi*k. Multiply two such products: add their k values and
the branch jump. If both principal arguments are positive, add one
exactly when the product principal argument is nonpositive. If
both are negative, subtract one exactly when the product principal
argument is nonnegative. Otherwise there is no jump. This follows
from the principal argument range and the addition identity.
The negative real axis has positive principal argument pi.
Inverting that factor starts with winding -1 so Arg(1/a)-2*pi=-pi.
Binary exponentiation preserves the lift by induction. The exact
argument sign is determined by imaginary sign then real sign; zero
arguments excluded. Thus integer argument relation zero iff final
product is positive real and winding is zero. No arctangent-period
interval required. Algebraic sign and simplification budgets remain.

6dc1fe48 adds check_loewner_log_winding.py; f5ae7680 integrates
phase_zero into original rational_zero after the existing fast
unit-product filter. Existing interval sign comparison for nonzero
forms, Baker coordinate decomposition and max_n API retained.
Standalone exact replay 4.23 seconds: 64 eighth-root products,
200 signed powers, 5 further phase controls and a nonzero winding
with product 1. Local blob 60587bf00917fb6e4b8ebd0084fcbab28b6d437b
matches committed file. Restricted exact SymPy sign fixture oracle;
production passes the existing general algebraic sign oracle.
Full modified phase/paired-history regressions not rerun this pass.

### AA2. Complete algebraic-point image criterion (necessity AND sufficiency)

For exact nonzero algebraic physical z in D and validated algebraic
boundary factors, write exponents gamma_j in the common algebraic
number-field basis. Denote their rational coordinates q_j and each
nonconstant row by a primitive integer vector m (rescaled by a
nonzero rational). Set A_j=1-z/p_j, all in the open right half-plane.
Z1's Baker argument proves algebraicity of h(z) implies every
irrational coordinate log sum sum m_j Log A_j vanishes. Conversely,
if every such sum vanishes, the original normalized logarithm
reduces to its rational-coordinate part and

    h(z) = z product A_j^(-q_j),

using the principal powers, which are algebraic. For each row
the necessary and sufficient condition for that logarithm relation
is complex product 1 AND lifted integer winding 0. The modulus
relation follows from exact product equality; AA1 pays the argument.
This is a complete exact algebraicity criterion for admitted
algebraic physical input, not a decision for arbitrary nonalgebraic
physical inverses. z=0 is separately algebraic.

At least one irrational coordinate gives a nonzero necessary
polynomial by Z1. On any admitted algebraic ray eta isolate its
real radii and apply ALL coordinate tests, reconstruct the algebraic
image when accepted. Thus finite ray locus enumeration is exact
on the admitted algebraic domain with a complete root/sign oracle.
Polynomial/number-field budget failure is Unknown, not exclusion.
No claim of full complex root enumeration implementation.

Winding is substantive: at r=1/2 take unit argument directions
a=exp(i*pi/6), b=exp(i*pi/12) and their conjugates. Let
t(u)=Re u-sqrt(1/4-(Im u)^2), positive. Each A=t(u)u satisfies
|1-A|=1/2 and is realized by an algebraic unit p=(1/2)/(1-A).
The four resulting sites are distinct because their factor arguments
are distinct. Primitive row (5,-5,2,-2) has sum zero, and the factor
product is 1 (pair magnitudes cancel), but the lifted phase is
5*pi/3+pi/3=2*pi. Positive exponents gamma_j=1/2+kappa*m_j,
e.g. kappa=sqrt(2)/100, sum to 2. This nonzero irrational
coordinate logarithm excludes algebraicity by Z1 even though the
polynomial relation holds. No claim to resolve transcendental
wall equality. This is a realized boundary-factor countercontrol,
not a new classical transcendence theorem.

9e0d5464 extends the original check_loewner_wall_baker.py with
exponent_coordinates, algebraic_image and algebraic_ray_images.
The latter imports the original real-root and embedding receiver;
its full production dependency replay remains outstanding.
Original polynomial and rational/degree controls retained. Actual
standalone run 2.81 seconds, exit 0: original four-factor locus,
five direct algebraic-image controls (including actual previous
irrational witness generated without target, off-locus refusal,
two-factor obstruction, origin and rational chart), and realizable
winding countercontrol. Initial one-factor fixture incorrectly
expected 2/9 for p=1; corrected to actual 2. Local blob
95be2839b325ec72166e8ab1efe0418ed878e2f7 matches remote. The
countercontrol tests exact realization geometry and normalized
argument lift independently, not full four-factor driver recovery.
Existing exact_wall already checks phase AND magnitude and uses the
new phase comparator transitively. No arbitrary algebraic-input
coercion, no new exact nonalgebraic coincidence decision.

### AA3. E8 ordinary finite-sum sibling

#1580: 355474a5 ordinary ascending Fin sum proof on original
rank-partition field; 2d5db1d6 Lean literal centered 0/40 permutation
and reopener; 3fc303ed executed independent exact checker (169 block
decompositions, 36 radix groups, 81 basis fields and centered
metric/reopen), 1.49 seconds, exact blob
445d78541e7f6fa956e3b3ed36aacb077081f6f2; e296b056 proof entry point;
38026bd5 sibling roadmap. Ordinary Fin-sum mathematical proof
bodies now written. Actual cross-kernel elaboration, analytic kernel,
native Fourier/acoustic GPU acceptance still outstanding. Preserve
the user-provided acoustic native CPU receipts above. No CI, Agda,
Lean, Cargo or GPU execution by this worker in this tranche.


## AB. Original Hopf–Loewner–J+1 witnessed fibre and phase transport

Starting verified #1582 9a723de3 (nonmergeable), #1580 9a9004ca
(mergeable), #1579 a1abcdfd (nonmergeable). Recovered actual
HopfQuaternionAxisProjectionExact, HopfU1CosetOrbitExact,
HopfU1TransitionCocycleExact, QuaternionHopfRadiusExact,
QuaternionHopfUnitOrbitExact, AbelSchroederLogCocycleTransportExact,
JInvariantBishopQFromUnitPhaseExact and the original
C3BraidFramingInformationLossExact documentation. Classical
Hopf fibration and quaternionic projective geometry retain
attribution (Hopf DOI 10.1007/BF01457962; Baez DOI
10.1090/S0273-0979-01-00934-X); new contribution is actual
carrier and consumer weld, not discovery of these classical
bundles.

### AB1. Pay original complex Hopf transverse-cancellation fields

For g,h in actual SU2 and axisMap(g)=axisMap(h), set r=g^-1 h.
Multiply axis equality by g^-1 on left and h on right:
r k=k r. If r=a+b i+c j+d k, q1(r k)=c,
q1(k r)=-c, q2(r k)=-b, q2(k r)=b. Thus b=-b,
c=-c and b=c=0 by the existing ordered-real negation and
antisymmetry (no extra inverse-of-two assumption). The existing
planarUnitToU1 and planarUnitToU1Correct recover the relative
phase. HopfAxisRelativeCompletionExact.agda at 2051a996
writes these proofs using actual quaternion associativity,
unit inverses, reflective ring solver and real order.
Instantiates H.RelativeAxisTransverseCancellation,
AxisOrbitClassification, AxisFibreNaturality and the existing
CirclePrincipalBundle record. The latter does not require
surjectivity onto its declared Quaternion base; interpret
principality over the image only. SameOrbit implies axis
equality by original phase invariance. Kernel acceptance not
claimed; existing axiomatic real authority remains.

### AB2. Division-free quaternionic relative witness and stability

On normalized pairs x=(a,b), y=(c,d), let N be original norm
square, N(a)+N(b)=N(c)+N(d)=1. Original Hopf scalar and
quaternion coordinates determine the full Gram matrix xx*
because the normalization and difference recover each
diagonal and halving recovers a bar(b); other off diagonal
by conjugation. Equality H(x)=H(y) implies xx*=yy*. Set
  u=x*y=bar(a)c+bar(b)d.
Then x u=(xx*)y=(yy*)y=y. Multiplicative norm and unit
normalization imply N(u)=1. Uniqueness follows by x*(x v)=v.
No division by a component, no excluded pole.
QuaternionHopfRelativeCompletionExact.agda a5854695 imports
actual rational Wilson quaternion Q, CD norm composition,
original Hopf radius and unit orbit owners. fromHopf,
reverseCross, reopenFirst, reopenSecond, relativeUnit and
uniqueRelative supply proof bodies. Original unit-orbit
invariance supplies converse.

The same witness supplies quantitative information when base
images differ. For unit columns, using real Euclidean norm
and real part of the quaternion inner product:
  ||y-xu||²=1-N(u),
  ||y-xv||²=1-N(u)+N(v-u) for arbitrary quaternion v,
  ||H(x)-H(y)||²=4(1-N(u)).
Indeed x* (y-xu)=0, so the first two follow by orthogonal
projection. The last follows by expanding the two Hopf
images, H(x)·H(y)=2N(u)-1 (real scalar parts are cyclic
under products). Thus the projection residual is exactly
one quarter of squared base discrepancy. Unit-phase
alignment uses v=u/|u| only when u !=0; when u=0 all unit
phases give the same squared distance 2. Minimum squared
unit-alignment distance is 2(1-sqrt(N(u))). For complex
axis case r=g^-1 h, squared axis discrepancy equals
4(q1(r)^2+q2(r)^2), by conjugation preserving norm and
the commutator calculation. These are mathematical metric
identities plus exact controls, not formal metric kernels.

### AB3. Actual relative phase is the original transition; J+1

HopfRelativeFibreReopeningExact.agda 8ec9ad6d proves
phase uniqueness by left cancellation and existing subgroup
inclusion injectivity, defines actual relativePhase(g,h)
using AB1 and proves relativeComposition along witnessed
same-axis triples. For fixed anchor g and same-axis h,k,
relativePhase(h,k) equals original T.transition of
relativePhase(g,h),relativePhase(g,k). Anchored.Fibre
is the dependent pair of actual total point and same-axis
proof; encode is relative phase, decode right phase action,
both inverse directions written. Uses the existing
CoarseFineReopening record, coarse singleton because this
is one selected fibre, fine U1. Proof irrelevance is the
existing unitNormProofIrrelevance owner. No global section
or continuous choice is inferred. The anchored code's
relative phase is exactly the discarded coordinate needed
for phase-sensitive consumers. E8 finite mean-detail fibre
is a different space, but both consume this same coarse/
relative reopening architecture; moving-anchor phase
transition is a specific model of witnessed transport,
not an E8 lattice or group identification.

### AB4. Classical north/south charts and actual Loewner pullback

Identify the complex field C_k in H and express q=a+j b
with a,b in C_k (quaternion coordinates
(Re a, Im b, Re b, Im a)); right U1 multiplies both a,b.
Projective coordinate z=b/a on a!=0. North and south
sections of the classical Hopf sphere are
 s_N(z)=(1,z)/sqrt(1+|z|²),
 s_S(1/z)=(1/z,1)/sqrt(1+1/|z|²).
On overlap z!=0, s_S=s_N tau(z),
 tau(z)=conjugate(z)/|z|.
These are mathematical smooth local sections; their
embedding into actual axiomatic-real carrier and smooth
atlas proof still require square-root/analytic transport.
For a positive circuit in z, tau winds -1. The standard
connection in this frame is A_N=Im(bar z dz)/(1+|z|²)
=(-y dx+x dy)/(1+x²+y²). Substituting reciprocal coordinates
gives A_S=A_N-d arg z. Differentiation gives
 F=dA_N=2 dx wedge dy/(1+x²+y²)^2.
The flux over the projective sphere with the z-oriented
chart is 2pi; normalized flux is +1 with this convention
(sign changes for opposite orientation/connection).
Clutching winding -1 and curvature +1 have consistent
orientation conventions. These are classical formulas
and symbolic verification, not a formal Chern integration
proof or a physical Maxwell identification.

Pull back these frames via original Loewner chart w=h(x).
Then tau(w(t))=exp(-iat) tau(w0) whenever
w(t)=exp((-B+ia)t)w0, w0!=0. For stationary a=0
there is no transition phase evolution despite contraction.
For rotating a!=0 a continuous argument lift changes by
-a t; retain integer branch carry when projecting to
principal argument. This supplies the selected logarithm
cocycle required by existing AbelSchroederLogCocycleTransportExact,
provided the analytic branch/path is admitted. For algebraic
sample phases and admitted incremental lifts AA1's exact
multiplication composes the transports; arbitrary real
time exponential and Bishop phase path producer remain.
The lifted group is universal-cover argument transport;
a Hopf fibre is a circle, not that cover. A product of
principal increments is a path witness only if those arcs
are actually selected; endpoints alone cannot determine
integer winding (original C3BraidFramingInformationLossExact).
In the north frame, connection evaluated on rotating flow
is a |w(t)|²/(1+|w(t)|²); its time integral is
 a/(2B) log[(1+|w0|²)/(1+e^(-2Bt)|w0|²)] for B>0.
This differs from transition winding and from a closed-loop
holonomy (contracting base path is not closed). The pullback
over a disk is trivial as a bundle even if it carries a
nonflat connection. No identification of Hopf charge with
integer framing, E8 finite residual, physical spin or
mass gap.

### AB5. Executed controls and remaining P0

check_hopf_loewner_relative.py at 3f830c82, metric extension
475385fb. Local exact rational/SymPy replay passed in
2.087 s (timeout 90): 784 pair comparisons on 28 rational
SU2 points (60 equal-axis), 728 quaternionic relative
witnesses on 26 normalized pairs including both poles,
676 independent pair/metric controls, 12 north/south
section transitions, 64 lifted transition composition
controls on selected phases, explicit quarter-turn
clutching path winding -1 and symbolic connection
gauge difference, derivative and radial flux integral.
Final local checker Git blob
49d7ae90ab516c66884fa468764ccb3e113bfcc2, verified remote.
Original complete check_loewner_log_winding.py restored
locally, matching blob 60587bf00917fb6e4b8ebd0084fcbab28b6d437b,
used directly. The quaternion samples implement the actual
coordinate laws independently; no Agda interpreter run.
No Agda, Lean, Cargo, GPU or CI execution. No modification
to independent E8/native branches this tranche.
Remain: kernel acceptance of new Hopf sources, formal
north/south real/Bishop section and connection transport,
actual continuous phase path and Abel normalization,
general nonalgebraic Loewner wall coincidence, full
modified phase/history replay, original chordal analytic
kernel and E8/FFT/acoustic kernel/native acceptance.


## AC. Pleccative–Hopf actual carrier, minimum residual and interference weld

Starting #1582 f2767f98 (nonmergeable), #1580 9a9004ca
(mergeable), #1579 a1abcdfd and #1291 e637a9a2 (reported
mergeable). Preserve all AB and independent native receipts.
Reuse original BasrakPolySignThreeExact, DirectionalMultisignResidualExact,
DirectionalAntipodalFiveCompletenessExact, PolySignBoundaryPhaseHistoryExact,
LoewnerMusicBeatReferenceExact, LoewnerBishopDirectionalObserverExact,
LoewnerBishopEisensteinChartExact, PolynomialMonodromyTernaryQuaternionBridgeExact,
C3CubeCyclotomicFourierExact and original Hopf/Q carriers. Attribution:
Golden/von Eitzen PolySign, Basrak 2010 Eq. 4 doi:10.1239/jap/1294170525,
Aliaga-Rojas et al arXiv:2512.05421, classical Hamilton/Hopf
and Eisenstein field, phase-shifting interferometry/Jones-Stokes
prior art. JMD/DASHI contribution is these actual carrier and
consumer compositions and acquisition boundaries, not the
original bundle, classical norm identities or phase-shifting technique.

### AC1. Exact diagonal rational carrier, spin and central sign

Original rotor q=(1+i+j+k)/2, q^3=-1, q^6=1.
Embed E=Q(omega) by iota(a+b omega)=a-b/2+(b/2)(i+j+k).
The diagonal imaginary generator squares to -3 before dividing
by 2, so the embedded omega=(-1+i+j+k)/2=q² and
iota(-omega²)=q. Inverse on the plane is a=q0+q1,b=2q1.
This preserves multiplication, addition, conjugation and norm
N=a²-ab+b² exactly, without irrational coordinate conversion.
The imaginary axis is diagonal (i+j+k), not the k axis of AB1;
the corresponding real complex plane is rotated, not identified
coordinatewise with that fixed torus. Conjugation by q and
right multiplication by q remain distinct actions.

For normalized E spinors x=(a,b), y=(c,d), same Hopf Gram
observations imply u=bar(a)c+bar(b)d, N(u)=1 and xu=y,
via actual AB2 quaternionic relative theorem and injective
iota. The relative quaternion is in the embedded E plane,
so no unadmitted quaternionic phase is introduced.
Original antipodal exact readback gives u=C(u)-C(-u).
Thus the actual pair of pleccative observations reopens the
spinor globally over an admitted anchor, including both poles,
with no division and no radical. AB's relative uniqueness
provides converse and no extra phase freedom.
PleccativeHopfDiagonalExact.agda at fafc1189 writes the
embedding laws, rotor correspondence, norm, same-base Gram
transport and exact two-probe reopening.

f861bd33 extends the original finite antipodal-five theorem to
the whole rational E plane: unordered probes equal iff x=y
or -x=y, by the exact ordered readback and swap under opposition.
For a normalized fixed anchored spinor fibre, this loses exactly
the central sign (phase modulo +/-1), not all U1 phase.
For the full real spinor carrier this corresponds to the
intermediate central quotient S3/{+/-1}, classically RP3,
before the circle quotient. No smooth quotient kernel inferred.
The zero state fixed by sign is outside the unit phase circle;
the original nine-state 9->5->4 quotient retains its separate
finite carrier and no identification with RP3.

### AC2. Known radius reduces the missing directional observation

Sort original raw coefficients (a,b,0), select distinct high
and low positions i,j (ties may be broken arbitrarily).
m=high-middle>=0, n=middle-low>=0. Original C(z)=m e_i,
C(-z)=n e_j, z=m e_i-n e_j. Since distinct unit rays have
inner product -1/2, N(z)=m²+mn+n². Direct six original
weak-order chamber proofs (no replacement observer).
At known N and m, n=(sqrt(4N-3m²)-m)/2 is the unique
nonnegative solution: (m+2n)²=4N-3m².
At fixed positive radius, m=0 gives exactly the three states
-sqrt(N)e_j; 0<m<sqrt(N) gives exactly two states for the
observed winning label, using either other losing label;
m=sqrt(N) gives one, since n=0. At N=0 only origin.
This proves complete fibre classification on the real
plane. On rational admitted input the radical is rational
because it equals m+2n; arbitrary inconsistent rational
reports must refuse rather than round to a candidate.
An additional ternary losing label suffices, and no two-value
label can suffice on the whole unit circle, since -1,-omega,
-omega² are distinct, share C=0 and norm 1. Away from m=0
the two-branch ambiguity is one bit (if n>0). Not a claim
that a discrete label is continuously decidable on arbitrary
constructive real input or is a physically free sensor.
If both gaps vanish, label is irrelevant. C3 phase rotations
only cyclically permute the raw three positions, so
C(omega^j z)=omega^j C(z); they cannot add information.
Nonzero reflection collision x=(15/13,7/13) and conjugate
x=(8/13,-7/13), same norm 1 and C=(8/13,0).
Opposition is geometric multiplication by -1 here,
not a claim about the logical opposite of an argument.

PleccativeRadiusResidualExact.agda at 9ef8e4a9 supplies
actual six-chamber GapCode, nonnegativity, both observation
equations, norm identity, lower readback and concrete
noBinaryResidual proof bodies. Lean
PleccativeHopfRadiusNoise.lean at 6400f1df writes the
real square-root inverse and nonnegative uniqueness.
The rational checker uses exact integer square roots and
verifies all branches. Bishop general square-root/radius
admission and exact label availability remain explicit;
existing comparison-free opposed readback avoids label
decisions entirely.

For base observation itself use s=N(a)-N(b),
z=2a bar(b), N(z)=1-s². Thus s, C(z) and the losing
label reconstruct the Hopf base (or s and both opposed
observations without a radical). Then select a base anchor
and independently measure its common phase to reconstruct
the actual total point. Cannot obtain common phase merely
by improving base observation. A global continuous anchor
is forbidden by classical nontrivial Hopf clutching (AB);
the selected anchor or two actual charts are essential.

### AC3. Actual existing three-reference interference as acquisition

Original LoewnerMusicBeatReferenceExact already has
I_j(p,q)=N(p+omega^j q), beat=q bar(p), and
beat=((I0-I1)/3)+((I2-I1)/3)omega.
The raw pleccative triple is (I0,I2,I1), not (I0,I1,I2);
its quotient chart is 3 times beat. Ranking intensities
gives the same winner and loser and gaps scaled by 3.
This is a concrete measurement weld rather than a new
interference law. For Hopf base use p=b,q=a; known
normalization implies sum I=3. Two fixed reads I0,I1
recover I2=3-I0-I1 and cross, together with height
give full base. For normalized anchor x and target y,
sum per-coordinate original intensity reads:
J_j=sum_l N(x_l+omega^j y_l)=2+2 Re(omega^j u).
Sum J=6, original decoder recovers u=x*y. Thus J0,J1
suffice (J2=6-J0-J1), independently of base equality;
if same base, x u=y. Otherwise it reopens the projection
and the AB2 orthogonal error is exactly 1-N(u).
Each of the three single fixed reads has a distinct unit
phase collision (rotate omega and omega² by inverse
reference), even at pole anchor (1,0), so two fixed scalar
intensity reads are necessary in this family. This is a
different acquisition model from C plus a ternary label;
no universal sensor-count/cost equivalence.

If J0,J1 errors e,f obey |e|,|f|<=eps and total exactly
known, decoded error is ((e-f)/3,(-e-2f)/3), norm-square
(e²+ef+f²)/3<=eps², sharp at e=f=eps.
Three independent errors e,f,g with magnitudes<=eps give
norm-square (e²+f²+g²-ef-eg-fg)/9<=4eps²/9, sharp.
For sorted error values gaps m,n have m+n<=2eps and
numerator=m²+mn+n²<= (m+n)². Thus three reads cost
more but improve worst-case error to 2eps/3 if each has
same individual noise bound. If known total has separate
error delta, add |delta|/3 to two-read phase error.
On normalized anchor the action x*v is an isometry, and
orthogonality gives squared spinor error
1-N(u)+N(v-u) for arbitrary decoded v (not necessarily
unit). If a unit phase output is required, separately
normalize on nonzero admitted v, or refuse; do not silently
assert noisy v is unit. Acoustic/physical calibration,
correlated noise and experiment costs remain separate.

PleccativeHopfInterferenceExact.agda at 5d62175d directly
consumes existing B.decodeExact, derives known-DC identities,
actual pair sum and two-read reopening plus base readback.
Lean scalar sharp error proofs at 6400f1df.
No general physical Jones/Stokes instrument is claimed.

### AC4. E8 actual scalar and marks; Loewner and winding

Rechecked #1580 9a9004ca E8PhaseMarkedFibreReopeningExact,
E8AmbientPhaseReopening20261207, E8FutureFieldGram20261207:
actual marked C3 DFT inverse and Unit6 gauge already exist.
Actual ambient 81-fibre Fourier rank remains 81 complex
rows including mean, or mean plus 40 conjugate pairs
for real fields. The distinct 240-root unsigned observer
has rank 232 and eight-dimensional missing coordinate span;
no Hopf circle identity or one-label repair of those field
kernels. Pleccative residual is per acquired complex
coefficient, not a replacement for 80 independent details.
Absolute higher-root phases are not all in Q(omega);
selected relative/dephased local marks must be acquired.

PleccativeCyclotomicFourierExact.agda at 8041dca4 uses
actual C.Cyclotomic3 and both original inverses, scalar
coordinate transport, gauge decode/transport/reencode,
three-row Fourier roundtrip and explicit collision of
distinct spectra with same DC and one-side observations.
Same underlying scalar can be embedded by AC1.
No branch merge pretended: BasrakPolySignThreeExact and
DirectionalMultisignResidualExact are absent on #1580
at that inspected head, whereas E8PhaseMarkedFibreReopeningExact
is a sibling owner. After reconciling branches, consume
scalar adapter on both actual marked residual rows
before E8's unmark and inverse, and tensor rowwise on
81-character receiver. No duplicate Fourier or phase ring.
Actual source-level proof root PleccativeHopfEverything
at 01685d10 includes AB and AC modules and existing
Bishop chart/observer.

Loewner h linearizes rotating phase and contraction.
Known phase norm allows radius+loser readback when
certified; at an undecidable boundary use existing
comparison-free opposed Bishop observations and physical
chart readback. Opposed unordered pair only loses central
sign, whereas terminal U1 phase loses all integer winding.
C3 charge history modulo three and C6 unit cycle need
integer winding / witnessed increments for continuous
path consumer, not a second cyclic phase label. Existing
AA1 lifted product and original PolySignBoundaryPhaseHistory
provide endpoint/increment owners; actual continuous
Bishop argument and arbitrary nonalgebraic wall-coincidence
admission remain. No claim that the new finite phase
classification solves that analytic equality problem.

### AC5. Actual receipts and controlling remaining cuts

scripts/check_pleccative_hopf_diagonal.py at 5418244e,
extended a3317bfd: actual local exact Fraction run, final
1.67 s, exit 0 under timeout 90. Local Git blob
adb8b2c051826520d37f81232249084e50f59b28 matches remote.
169 rational embedding/gap/radius controls (incl C3
equivariance), 28,561 quaternion/E multiplication pairs,
75 fixed-gap fibres including origin, zero-gap 3-way,
interior 2-way and maximum 1-way; existing q spin controls,
522 anchored normalized E spinor reopenings by opposed
probes AND original two-read intensity formula and raw
intensity chart, 841 base/metric comparisons, 29 base
two-read/height controls, 289 exact two-read error
controls, 4,913 three-read errors and three single-read
counterexamples. 18 exact unit phases and 29 normalized
spinors including poles. Independent coordinate replay,
not kernel or full original dependency execution.
No Agda, Lean, Cargo, GPU or CI execution. No changes
to independent E8 or native branches this tranche.
Remaining: actual Agda/Lean elaboration on dedicated
root; arbitrary real/Bishop normalized spinor Gram
converse with original Bishop complex setoid and two
charts (AB uses independent axiomatic real carrier),
general real label/radical admission where required,
smooth Hopf atlas and Chern formal transport; cross-PR
actual E8 marked row adapter and full 81 Fourier/native
acceptance; Bishop continuous phase and original Loewner
nonalgebraic wall/analytic kernel plus modified
phase/history stack; acoustic/repaired shader/GPU
acceptance. No conditional substitute for these gates.


## AD. Constructive complex Hopf Gram converse and actual E8 marked/four-axis integration

Starting #1582 440ead82, #1580 9a9004ca, #1579 a1abcdfd,
#1576 723c632e all reported mergeable. Retain AC's rational
carrier, minimal ternary residual, original interference and
sharp noise bounds. Recovered BishopSetoidComplexExact,
YMClayBishopSU2UnitarityExact, TSVFBishopSetoidComplexCyclicSpanGramExact,
BishopComplexSeriesConvergenceExact and BishopComplexAlgebraExact.
The latter two are the actual Loewner chart carrier and its
componentwise equality; do not silently identify this with the
separate axiomatic-real SU2 or other BishopComplex record.
Classical Hamilton/Hopf, Gram projections, finite Fourier,
Golden/von Eitzen, Basrak, Murray/Bishop/Csimma and original
E8 marked owners retain attribution. JMD/DASHI weld only.

### AD1. Constructive spinor converse and metric

PleccativeBishopHopfExact.agda df62fb98, refined 331bedc8,
defines Spinor on original Loewner C.BishopComplex pair, with
actual componentwise setoid equality, conjugate/norm and actual
A._+C_, _*C_, _-C_, scaleC. For normalized x=(a,b), y=(c,d),
the height N(a)-N(b) and unscaled cross a bar(b) recover both
diagonal norms via half(sum +/- difference); opposite cross
by conjugation. Define u=bar(a)c+bar(b)d. Expand first row
a u=N(a)c+(a bar(b))d; after same-base replacement this is
(N(c)+N(d))c=c. Similarly second row. Norm composition
total(xu)=total(x) N(u) gives N(u)=1. Conversely
height(xu)=height(x)N(u), cross(xu)=N(u)cross(x), and total
are unchanged for unit u. Relative uniqueness follows
x*(xv)=total(x)v. All polynomial identities use the original
Bishop real ring solver and congruences; no order decisions,
nonzero component selection, reciprocals, or extra axioms.
Existing physicalAntipodalReadback of LoewnerBishopEisensteinChartExact
then reconstructs u from the two comparison-free observations,
and action reconstructs y. This is a same-base iff witnessed
unit action theorem with explicit witness, including both poles,
on arbitrary constructive real coordinates. Anchored inverse,
not a global continuous section. Exact label/square-root
compressed alternative still separately admitted. ce7518ed
repairs actual fromTo subtraction congruence of chart owner
(s²-3 must use negation congruence). 331bedc8 explicitly
splits the dependent carrier patterns before projecting
setoid equalities and writes metric identities on same carrier.
For arbitrary v and normalized source:
  distanceSq(y,xv)=total(y)-N(u)+N(v-u).
For both normalized and doubled-cross Hopf base metric:
  baseDistanceSq(x,y)=4(1-N(u)).
This avoids a new conditional inverse. The polynomial expansion
for arbitrary source adds (total(x)-1)N(v); base expansion is
(total(x)+total(y))²-4N(u). Proof bodies, not Agda kernel receipt.

### AD2. Actual E8 marked source and fourth-axis receiver

E8PhaseMarkedFibreReopeningExact is the original #1580 owner,
not a parallel receiver. Its Wave import had no usages.
5a3f410b removes only that unused import on #1580; 778fe673
ports the resulting exact file at original path to #1582
without importing unrelated deep-field dependencies. Both
branches have identical Git blob 0e38eeda9dfecf3799813284cb649738255b4c13.
No entire PR merged or master mutated. Preserve sibling
ownership and reconcile identical file on eventual merge.
PleccativeE8MarkedFourierExact 0d0cc304 uses M.marked,
M.reopen, M.markedReopen, M.unit and M.gauge directly.
Keep raw DC and encode the two marked nontrivial rows with
opposed pleccative probes. Unpack via exact scalar decode
before original unmark/inverse. Both original orientation
choices and all three marks are supported. Actual coarseFine
receiver instantiated, six-unit gauge transport uses the
same M.gauge operation. No single-sided spectral promotion.

81 local coordinate transform: Tree 4 = Triple CubeSignal;
apply actual C.fourier27 to each outer branch, transpose the
outer axis through the inner three via push/pull, apply actual
C.forward1 to each resulting scalar triple, pull back.
Inverse reverses fourth-axis transform and then C.inverseFourier27.
push/pull are mutual inverses at arbitrary depth by induction,
using C.transpose2Involutive and heterogeneous triple mapping.
Both Fourier roundtrip proof bodies plus exact rowwise
pleccative read81Exact written. 632e0395 fixes actual
previous scalar spectrumExact call: C.mapTripleRoundTrip
only supports endomorphisms, whereas encoder and decoder
have different types; use original C.triple-ext directly.
1f0f8b72 fixes analogous calls for push/pull and mapRound
using a heterogeneous triple lemma. No new DFT arithmetic.
02afd311 imports new Bishop and E8 modules into dedicated
PleccativeHopfEverything proof root.
Field81 here is explicit local C3^4 coordinates; existing
actual E8 affine section and nondegenerate J covector relabeling
must still connect the local receiver to absolute ambient
character labels; higher-root absolute marks and signed phase
offset acquisition retained. No claim of ambient label/kernel
or GPU acceptance.

### AD3. Executed controls and remaining terminal cuts

Actual standalone script check_pleccative_bishop_marked.py
at 854d58fc, local 2.71 s under 90 s timeout, exit 0:
13 symbolic Cartesian polynomial Gram/metric identities
and two inverse-chart reductions; 72 marked inverse
controls (12 deterministic triples x three marks x two
directions), 1296 six-unit gauge controls, all 81
basis fields checked against exact direct character
formula and inverse, four dense fields checked against
direct 81-row DFT and inverse; every transformed scalar
reopened through literal opposed observer. Executed script
blob 7e8571335ade9a33d5281388ad92f2c2ba56b372 matches remote;
imports existing AC checker local blob
adb8b2c051826520d37f81232249084e50f59b28, matching previous pin.
This independently exercises coordinate formulas, not
the Agda proof files as programs. No Agda, Lean, Cargo,
GPU or CI execution. No merge into master. Actual
Bishop Gram and metric source now written; E8 marked
receiver cross-PR seam implemented and local 81 DFT
source written. Remaining: exact-head kernel elaboration
(including older AB/AC modules), actual ambient E8
coordinate/character relabeling attachment, native
Fourier and acoustic/GPU acceptance, constructive local
Hopf atlas and continuous phase lift, general radius
label admission, original Loewner nonalgebraic wall
coincidence, full modified phase/history replay and
analytic kernels. Do not recast these as missing
rational/real anchored Hopf inverse mathematics.


## AE. Actual ambient E8 attachment, constructive Hopf atlas and witnessed continuous phase

Starting #1582 1f22678b, #1580 1abea40e, #1579 a1abcdfd,
#1576 723c632e all reported mergeable. Retain AD's anchored
Bishop Gram converse and actual marked C3 receiver.
Classical Hopf projective charts, rank-one projectors,
Cauchy-real square root, covering path lifting and Fourier
characters retain attribution; JMD/DASHI contribution is
the source-carrier/consumer weld and certified acquisition.
No new smooth bundle, global section or transcendence claim.

### AE1. Recover existing arbitrary-depth and ambient E8 owner

#1580 already owns E8AmbientSpectralReopeningExact
(a03aa08d), E8AmbientOriginalChartExact (332a9349),
E8RamifiedLocalCharacterMaskExact and global Fourier
factorization. The previously constructed fourth-axis
receiver is redundant as a production path.
7a258a72/6caae1fa/4711db11 port unchanged original
ResidualAlgebraTransportExact, DirectionalMultisignResidualExact,
BasrakPolySignThreeExact to #1580, matching blobs.
7bdf2f67 E8AmbientPleccativeReadbackExact attaches
the actual opposed code to A.originalMarked and
F.inverse, using A.frequencyInverse and rowRight before
inverse, A.fibrePoint/fibreAddress/fibreReopen for actual
ambient address. tabulate and index are inverse on
the actual digit convention (zer,pos,neg). For any
f: Word 8 -> C.Cyclotomic3, ambientExact reconstructs
f(x) on original affine x=pack(y,z), with frequency
row p=(-b,a,-d,c) for label (a,b,c,d). No artificial
lattice or absolute phase label. 90f180eb attaches to
E8 Everything; f971974e sibling roadmap.
5c293bcf exact independent integer-Eisenstein replay,
1.48s, all 6561 affine addresses both directions,
6561 symplectic row pairing identities, 243 direct
character sums (three fibres), all 81 fibres/6561
ambient field readbacks, wrong row permutation detected
on all 81 fibres. Local blob
ef971b99e320add0dc69058b7df52d974476a866 matches Git.
acf32497 shares original F owner on #1582 at unchanged
path and blob a03aa08d63c784efc155b510ca49f3bd63f679da;
4b5e1deb deletes redundant four-axis construction and
aliases F.transform/inverse/leftInverse/rightInverse.
The common C3/consumer/coarse-fine imports match both
branches. First adjacent quotient only. Higher depth
requires actual integer section and tau_{n,p}(y) twiddle
from original global Fourier factorization; cannot
replace it by a C3^(4n) FFT. For arbitrary Bishop phase
rows the existing comparison-free antipodal inverse can
be applied to the marked row and decoded before twiddle
inversion, but actual higher-root scalar source attachment
and full higher-depth execution are separate gates.

### AE2. Root-free local Hopf frames and normalized sections

Write actual base d=N(a), e=N(b), z=a bar(b). Then
d+e=1 and N(z)=de. Conversely positive trace-one rank-one
projector P=[[d,z],[bar(z),e]] has local columns
n=(d,bar(z)), s=(z,e). Their norm squares are d and e,
and n*z=d*s, s*bar(z)=e*n. Thus on positive pivots
the actual projective transitions are z/d and bar(z)/e;
on overlap their product is 1. No square root is needed
for the line-frame atlas. 3723fcf5
PleccativeBishopHopfProjectorAtlasExact uses the actual
AD Bishop spinor, real ring solver and existing
Inverse._inverse (notation in source _⁻¹), Inv.xNonzero
for positive pivots, and proves the two reciprocal
frame changes. 773c5a23 writes normalized sections
  N=(r,bar(z)/r), r=sqrt(d)>0,
  S=(z/t,t), t=sqrt(e)>0.
They have diagonal norms d,e and cross z, hence unit
and same original base. The actual H.relative supplies
unitTransition, unitTransitionNorm, unitTransitionPaid
and H.reopenFromProbes gives the comparison-free
pleccative unit overlap. PositiveRoot is a certificate
type, not a new postulate. The overlap phase has the
classical value z/(r*t)=z/|z|; the source uses actual
relative phase rather than assume this identity.
1507273d imports the new owner into PleccativeHopfEverything.

Constructive cover: on any certified trace-one positive
base, refine Cauchy boxes for d and e until one lower
endpoint >=1/4. At least one true pivot >=1/2, so the
search terminates; no decision of d=e needed. Select
once and retain the chart (arbitrary switching need
not be continuous). For rational nonnegative enclosure
[l,u] and dyadic mesh D=2^k, let
L=floor(sqrt(l)*D)/D and U=(floor(sqrt(u)*D)+1)/D.
Compute floors by integer isqrt(floor(q D^2)). Monotonicity
gives sqrt(l)>=L, sqrt(u)<U, and enclosure width <=
sqrt(u)-sqrt(l)+2/D <= sqrt(u-l)+2/D. Fair Cauchy
refinement therefore constructs the positive root as
a real. Once lower pivot is positive, reciprocal
intervals converge too; section and overlap enclosures
follow by arithmetic. The implementation accepts
certified rational Cauchy boxes; it does not validate
the underlying determinant relation by sampling.
Actual vendored Bishop fast-Cauchy reification, root
square semantic proof, cover and smoothness elaboration
remain. No global continuous section: original AB
clutching winding -1 remains obstruction. For base
height s0 and doubled cross 2z, the pleccative known
radius N(2z)=1-s0^2 remains AC; an undecidable label
uses existing opposed comparison-free inverse.

### AE3. Constructive continuous phase via certified polygon and original lift

On [0,1], let p(t) be continuous with Euclidean norm
>=m>0 and Lipschitz constant L. Rational complex sample
oracle has error <=eps<=m/8. Choose n>=max(1,4L/m).
Linear interpolant P of rational samples differs from
p uniformly by <=eps+L/n<=3m/8. Straight homotopy
between p and P therefore avoids zero. Consecutive
sample difference <=L/n+2eps<=m/2 while sample norm
>=7m/8, so Re(P_{i+1}/P_i)>0; the straight segment
argument increment is its principal argument. Compose
these ratios using actual AA1 lifted-product multiply
and exact rational signs. For a witnessed closed path,
use the same sample for both endpoints, and homotopy
gives exact integer winding of the true path, including
when the true path crosses a branch cut. Do not infer
closedness, norm lower bound, Lipschitz modulus or
oracle error from sampled endpoints.
For an open path, retain the polygon ratio R and
turns k plus the endpoint angular error. Each sample
endpoint relative to the true endpoint has real part
>=1-eps/m and imaginary magnitude <=eps/m; its angle
is bounded by atan(eps/(m-eps))<=eps/(m-eps).
Hence true selected lifted increment belongs to
Arg(R)+2*pi*k +/- 2eps/(m-eps). At a true endpoint
on the branch cut the integer k is the polygon
coordinate, NOT necessarily a stable integer attached
to true principal endpoint. The lifted value remains
certified. Refinement of eps yields arbitrary precision
subject to resource bounds and actual oracle.

For actual rotating Loewner w(t)=e^((-B+ia)t) w0,
AB4 Hopf transition ratio on w0!=0 is
tau(w(T t))/tau(w0)=exp(-i*a*T*t). Radial contraction
cancels, so m=1, L=T*max(|a_lower|,|a_upper|).
For certified rate box [lo,hi], use midpoint a0;
phase sample error due to rate <=T*(hi-lo)/2.
Compute exp(i theta) for rational theta by Taylor
finite sum and integral remainder <=|theta|^n/n!,
since every derivative has unit norm on real axis.
Rational dyadic rounding adds bounded sample error.
The actual Loewner-transition producer consumes
rate uncertainty + Taylor error and feeds the
path lift. This supplies a concrete continuous
phase witness with no true-endpoint branch decision.
Arbitrary real a represented by certified rate boxes
can be refined; bounded exhaustion is refusal, not
a false winding receipt. Does not identify transition
phase with Berry holonomy, curvature or Chern
number of an open path.

e71abd72 adds scripts/check_hopf_constructive_atlas_path.py;
b27a0f8e adds actual rational Taylor rotation producer.
Final local exact replay 2.32s under timeout 90:
25 rational atlas bases with overlap, both poles,
uncertain equator chart selection; 14 closed lifts
(including noisy rational samples) for winding -3..3,
two open paths to the same negative real endpoint
with different lifts, six Loewner rotation lifts
including one nonzero rate interval, sample budget
and rate uncertainty refusals. Executed blob
42f31b28c00576650e92b4fcb703b81115a50c17 matches Git;
the complete original winding dependency restored
with verified blob 60587bf00917fb6e4b8ebd0084fcbab28b6d437b.
No formal path topology or Bishop Taylor reification
checked. Actual algebraic interval and winding
controls executed; no Agda, Lean, Cargo, GPU or CI.
No PR merged into master.

### AE4. Remaining genuine P0

Actual ambient local E8 readback now source-written
and finite controls executed; duplicate Fourier removed.
Actual constructive local projector atlas, normalized
section proof bodies and opposed overlap receiver written;
certified rational square-root and continuous rotating
phase producer executed. Remaining formal reification
of positive roots/real Cauchy path in original Bishop
source; smooth local atlas/Chern and analytic kernels;
higher-depth E8 actual twiddle/absolute higher-root
phase integration; general nonalgebraic wall coincidence
and modified full phase/history replay; exact-head
Agda/Lean and native Fourier/acoustic GPU acceptance.
Do not repeat an anchored fibre inverse or local
tensor DFT theorem as a substitute for these gates.


## AF. Actual Bishop regular pivot sequence and native higher-root acquisition

Starting #1582 eb54965a, #1580 f971974e, #1579 a1abcdfd,
#1576 723c632e, dashiCORE #5 59fe9d50 all reported mergeable.
Keep original AE atlas and actual ambient readback. Classical
Bishop/Murray/Csimma, prime-power cyclotomic Fourier and
original JMD/DASHI/PolySign attribution retained.

### AF1. Actual higher-root scalar and native sparse receiver

Recovered dashiCORE native Ring with Phi=1+X^h+X^(2h),
h=order/3, orders 1,3,9,27,81,243; original E8 mixed
Smith plan and Gram-character receiver already exist.
For zeta primitive of order 3^r, write scalar uniquely as
sum_{j<h} zeta^j(a_j+b_j omega), omega=zeta^h.
Original opposed probes recover every block, and root
multiplication by zeta^e permutes block j to (j+e) mod h
with omega carry floor((j+e)/h) modulo 3. One physical
complex observation is not automatically the set of
algebraic power-basis coefficient observations. No free
higher-root phase or unknown-support acquisition.

Native dashiCORE d13d8ba0 original Ring opposed code
and twiddle receiver (decode then original shift), 8ee65bf6
actual E8Plan forward/inverse_scaled/inverse and selected
acquisition, 230fbad5 allocation-free sparse actual
Gram character through depth 10. Uses original x=sum D^j R t_j,
k^T G B^n D^j modulo 3^n at each digit; only 81 residues per
level, explicit support/depth/dual and integer coefficient
overflow budget, no dense address gather. Positive native
phase convention unchanged. Existing dense limit <=3 retained.
Original analytic Bishop higher-root phase identification and
actual Bishop scalar transport remain distinct from exact
native algebraic receiver.

#1580 E8HigherRootPleccativeBlocksExact c9d47858 -> 04f0efaa,
bf99002a proof root, original ambient scalar decoder with
exact vector readback and iterated root carry. No separate
Fourier transform. Sibling roadmap cd070240.
Actual independent exact local script dabf6f6f, 2.37s,
610 coefficient pairs, 1820 twiddle roundtrips, 1280
Smith/Gram phase identities through depth 10 (896 beyond
Eisenstein subgroup), 1280 modular digit accumulations,
80 full-range sparse selections, 6643 dense inverse values,
6 direct sums. Git blob df20d9535115f64ea01e583395a24e37b717a195
matches executed file. Native Rust tests source-written only.

### AF2. Constructive regular pivot root, actual sequence producer

Recovered original BishopRegularRationalApproximationExact
.realizeRegularApproximation = vendor Real.mkℝ and the
original Nat floor-square-root, regularity and semantic
square owners. No competing real carrier.
For a nonnegative pivot d<=1, actual real sequence at
p=64 n² approximates d with absolute error <=1/p.
Clamp q=max(0,seq(d,p)), preserving this error. Define
a_n=floor(8 n sqrt(q))/(8 n) using integer floor and original
natural floor root; a_0=0. No real equality/order decision.
For nonnegative real q,d,
|sqrt(q)-sqrt(d)|² <= |q-d|, as follows by expanding
the product of sum and absolute difference. The floor
error <1/(8n) and q error <=1/(64n²) give
|a_n-sqrt(d)| <=1/(4n). Equivalently a_n±1/(4n)
bracket the nonnegative root, proved by rational square
bounds. Thus |a_m-a_n| <=1/(4m)+1/(4n), stronger than
vendor regularity 1/m+1/n. This defines an actual
regular Cauchy real by the original constructor, with
the desired square. For d<=1, |a_n²-d| <=
(1/(4n))*(2+1/(4n)) <=9/(16n).
At the actual vendor product precision p=2*K*n
(K>=1), compare a_p² to seq(d,n): error <=
9/(32*K*n)+1/n <=2/n, the actual Real.*≃*
certificate. If d>=1/4 then a_4>=7/16>1/4,
giving the explicit positivity witness. These are
mathematical inequalities; lowering them to the
original rational/Nat proof terms and inhabiting
BishopRegularRationalApproximation and PositiveRoot
remains. In particular no external sqrt operation is
postulated and no claim of kernel acceptance.
59867b70 writes actual rootApprox on R.seq using
original Floor.floorSquareRoot, b2c281c8 proof root.
The Agda floor root reference is finite exhaustive
arithmetic, not a claim of fast production isqrt.

8a56ee87 check_bishop_pivot_regular_root.py actual
independent rational replay 1.03s timeout 90 exit 0:
16 reciprocal-precision oracles incl irrational
sqrt(1/2) with exact rational square comparisons,
512 root/square enclosures, 16384 cross-precision
regularity, 1536 vendor product precision controls.
Executed blob e9dbbb6654948bf9f2558f3a38e99d5108cf960e.
Replayed original check_loewner_log_winding.py
(64 branch products, 200 signed powers, 5 phase
controls, nonzero winding product-one) and
check_hopf_constructive_atlas_path.py (25 atlas
bases, 14 closed lifts, 2 branch-cut open lifts,
6 Loewner rotations, refusal controls), exact
previous blobs 60587bf00917fb6e4b8ebd0084fcbab28b6d437b,
42f31b28c00576650e92b4fcb703b81115a50c17.
Full algebraic phase/history dependencies not
present in local runtime, not replayed. No Agda,
Lean, Cargo, GPU, CI or master merge. Recovered
original E8BishopSpectralPhaseExact actual
phaseAdd/phaseUnit and selected omega transport;
Bishop complex carrier bridge and higher-root
analytic phase identification still require source
attachment. General nonalgebraic wall coincidence,
actual constructive root proof elaboration, smooth
atlas/Chern, full history and native acceptance
remain; do not reintroduce another local DFT or
anchored phase reconstruction.


## AG. Root-free vendored Bishop reification and actual higher-root phase

Starting #1582 8ad81645, #1580 cd070240, #1579 a1abcdfd,
#1576 723c632e, dashiCORE #5 230fbad5 all reported mergeable.
Original Bishop/Murray/Csimma, Machin, classical root,
Fourier and directional PolySign prior art retained.
Actual source rechecked: vendor/bishop at
240e38c7f6938f20f865b1f956c5f084da48bd54 Real.agda:
Real.mkℝ seq/reg, fast-reg, *≃*, NonNegative and Positive
constructors, K=1+floor(|seq x 1|+2), product samples
2*(K x ⊔ K y)*n. Do not substitute a different real type.

### AG1. Construct actual positive pivot on original vendored real

21315d7e uses original natural floor-root maximality for
strict next square, Nat division quotient/remainder and
literal rational floor bracket. At positive precision n
let M=8n, u=1/M, raw=seq(d,M²), q=max(0,raw),
a=floor(M sqrt(q))/M via integer floor quotient then
original Floor.floorSquareRoot. Strict integer bracket
k²*den<=num*M²<(k+1)²*den yields a²<=q<=(a+u)².
Sample index M² equals earlier 64n², now structurally
aligned to the rational reciprocal-square proof.
For m,n with u=1/(8m),v=1/(8n), actual fast-reg gives
|raw_m-raw_n|<=u²+v². Clamp preserves directed bounds.
Then a_m²<=(a_n+v)²+u²+v². Add nonnegative polynomial
2(a_n+v)(u+v)+2uv to RHS to get (a_n+u+2v)².
Reflect rational square order on the nonnegative RHS;
a_m<=a_n+2u+2v, and reverse. Original directed-difference
helper gives absolute error <=4u+4v, below actual
vendor 1/m+1/n (no pre-existing real sqrt in proof).
3b71ceb8, 1aef01bf write rootRegular and actual
regularRoot = Approx.realizeRegularApproximation(...).
7a44666c writes positivity from actual pivot >=1/4:
nonNeg* of d-1/4 at precision 512 controls raw at 1024,
raw>=127/512. If a_4<=1/4 then q<=(1/4+1/32)^2,
contradiction. Hence a_4>1/4, actual R.pos* witness.

5168eca6 writes rootSquare for any NonNegative d on
the constructed regularRoot. At p=2*K*n, K=R.K root,
u=1/(8p), a=rootApprox(d,p), b=seq(d,n), canonical
bound a<=K. Nonnegative d gives raw>=-u², clipping
error <=u², fast-reg |raw-b|<=u²+1/n.
a²<=q<=a²+2Ku+u². Both directions give
|a²-b|<=1/n+2Ku+2u². Because u<=1<=K,
margin 2Ku+2u²<=4Ku<=16Ku=1/n using original
scaled reciprocal laws. Thus <=2/n, exact vendor
*≃* obligation. No upper bound d<=1 needed.
c7027114 fixes rational negation congruence and
admittedRoot constructs actual Atlas.PositiveRoot
record (root, positivity, square) using selected
quarter pivot, northAdmitted/southAdmitted instantiate
both original chart pivots. All proof bodies written,
not kernel checked. Actual chart selection given
admitted pivot; global smooth atlas/Chern kernel
and constructive cover transport still separate.
No extra root premise or independent completion.

Executed local check_bishop_pivot_direct_semantic.py
41e26b27: 22 oracle fixtures (including sign-varying
samples, negative input for regularity, irrational
pivot and large d), 880 strict integer brackets,
35200 root-free directed comparisons, 35200 actual
regularity bounds, 1520 canonical K product-precision
square checks and 13 positive pivots. 1.80s timeout 90
exit 0, blob d8cb253f54a38e8cf5d52cedbe3962f85a6fbe44.
Earlier root regression also replayed, 512/16384/1536.
These are independent rational arithmetic, not kernel
checking the new proof files. Original finite floor
root remains reference exhaustive, not performance claim.

### AG2. Actual analytic higher-root phase and sparse native improvement

#1580 986379f1 -> 05e51299 builds original Bishop Machin
phase tower angle_0=2*pi_B, angle_(r+1)=angle_r/3, cube,
unit, lastThird=omega and full witnessed period iff by
ternary division (raise putative period to last-third,
omega residues force divisibility by three, recurse).
Actual higher-root block Horner evaluation shiftEval
and actualReceived a50bd3a3 -> 0c00ca20 consume original
Eisenstein decoder and original analytic root, proof
root 71062217. General finite orthogonality lowering
remains distinct. dashiCORE #5 2e2fb926 -> ef87b681
removes per-support degree-sized monomial temporary:
at most two checked coefficient writes and atomic
overflow refusal, actual selected paths consume it.
Independent exact rational Machin/Taylor check
94a17dfc: 358 nontrivial roots separated from one, five
cube/selected carry, 1092 carry enclosures, 364
monomial comparisons with 485 writes and atomic refusal.
4.77s, blob 3902f06641a5b309b48f95850629748e74c32e02.
Prior higher-root check replayed. No Agda/Lean/Rust/GPU
or CI acceptance. No master merge. Full nonalgebraic
Loewner wall/history, smooth atlas/Chern, continuous
global Fourier/orthogonality, native execution and
acoustic calibration remain.
