# Coherent staple shape: cancel the common-scale quantum response

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry PR #1589 4fc70233045ad9ffca8c0b7b2fbde7ff7297fefa.
Reuse [STS1–6](YMClayP408StrongSpatialScoreTransport20261215.md),
BA93–94, TG39, TG40–42, TG177, P.98 and the
[existing generated staple action](YMClayTerminalGeneratedStapleResponse20261207.md).
The selected endpoint and mandatory cut are unchanged:
[authoritative roadmap](../roadmaps/YMClayP408CurrentCompletionCut20261215.md).
Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI
10.1007/BF01614090, Vairinhos/de Forcrand JHEP 12 (2014) 038
as attributed in the generated-staple owner. Coupling derivatives
and separation of electric/magnetic scores are classical in lattice
action sum rules (C. Michael, Lattice action sum rules,
https://inspirehep.net/literature/230797) and anisotropy work
(F. Karsch, Nuclear Physics B 205 (1982),
https://noah.nrw/ubbihs/download/pdf/5114815, PII 0550-3213(82)90390-X;
anisotropy coefficients, arXiv:hep-lat/9905002).
These are background, not a donor of a mass-gap theorem or an
identification of bare coupling derivatives with continuum metric
variation. New DASHI derivation: exact leading entropic shape
coefficient, common-scale vacuum-subtracted cancellation one
order stronger, and its literal signed marked covariance consumer.
Preserve original Bałaban, donor, JMD, reviewer and meta-introspector
attribution under Docs/SourceAttributionPolicy.md.

## CS1. One original source, complete six-staple geometry

Use the STS original anisotropic SU(2) law on a finite periodic
Wilson lattice, beta/2<=s<=beta. All original boundary and
temporal closing weights remain. Select a deterministic
nonincident set C of spatial links and its complete complement Q.
The conditional law at e is exactly exp(r dot q)/Z(t) dH(q), with
r=s w+beta u, w the sum of four spatial unit-quaternion staples,
u the sum of two temporal staples, t=|r| and B=4s+2beta.
All derivatives below are at frozen original complement, holding
fixed the literal marks and the raw staple vectors. They are bare
coupling derivatives at fixed lattice/clock, not a change of lattice
spacing or an admitted isotropic trajectory derivative.

Write d_ij=|v_i-v_j|² for the actual 15 unordered staple pairs.
Define P_ss, P_st, P_tt as their sums over respectively two
spatial, mixed spatial-temporal, and two temporal staples.
No pair is discarded. The exact identity is

    D_e = B²-t² = s² P_ss + s beta P_st + beta² P_tt.

This follows by expanding the square of the weighted sum, since
each staple has norm one. D_e is a local dispersion, NOT the
physical BC5 denominator D_j. For beta/2<=s<=beta, BA93/STS
gives ||B-t||_p=O(1), ||P_ss+P_st+P_tt||_p=O(beta^-1).
Indeed each pair chord is at most the sum of the two original
incident chords to q; square and use the admitted six-plaquette
moments. The bad event t<beta has probability O(exp(-c beta))
by STS, not an arbitrary power of mesh. All these statements
are annealed local estimates at fixed p, not a replacement law.

## CS2. Exact common-scale and fixed-B shape derivative

Let L=s partial_s+beta partial_beta denote common multiplication
of both bare couplings; L B=B, L r=r, L t=t (where t>0). Define

    X = partial_s - (4/B) L,
    c = X r = w-(4/B)r = (2 beta/B)(w-2u).

X B=0. Thus for the whole spatial score derivative we have
partial_s=(4/B)L+X. All terms in STS6, including both moving
conditional marks, are linear in a chosen first derivative,
so this is an exact split of the same combined response.
In particular it is not a new restoration path to integrate
instead of the original s in [0,beta].

For a selected link the conditional score of L is r dot q.
Its STS transport is purely axial, t h_t(x) grad x: the angular
terms cancel pointwise by linearity. For X the exact field
uses c in place of w in STS2, with the same small-t bounded
convention and arbitrary n at zero. On t>=beta,
|c_perp| has Lp norm O(beta^-1/2) and |c_parallel| has
Lp norm O(beta^-1), since each sum's deviation from its aligned
unit-vector multiplicity is the sum of squared staple chords.
The STS radial and angular estimates consequently give local
Lp transport budgets O(beta^-5/2) for the shape axial part and
O(beta^-3/2) for its angular part. The bad event is covered by
bounded fields and the original moment estimate; no pointwise
regularity at t=0 is assumed. The common-scale field has Lp
O(beta^-1/2). After its coefficient 4/B this recovers the STS
spatial mobility scale, not a global physical contraction.
For the shape conditional score the axial variance is O(beta^-4)
in Lp, whereas the transverse variance can be O(beta^-2).

## CS3. Actual entropic score, exact vacuum subtraction

Write Z(t)=int exp(t q_0)dH(q), m=(log Z)' and
g(t)=m(t)-1+3/(2t) for t>=1. STS3 and the gamma representation
there give

    g(t)=O(t^-2), g'(t)=O(t^-3).

For the derivative, m'(t)=Var_t(x)=t^-2 Var(z),
z=t(1-x). Comparing moments through order two to
Gamma(3/2,1) with the weight sqrt(1-z/(2t)) and its
uniformly positive normalization gives Var(z)=3/2+O(t^-1).
This proves the g' estimate without differentiating a mere
O(t^-2) error.

Take the quantum part of the exact generated log factor as
log Z(t)-t, with its aligned value log Z(B)-B. Let
Q_s and Q_beta denote its frozen-complement derivatives after
subtracting the deterministic aligned value, on t>0:

    Q_s=(m(t)-1) (w dot n) -4(m(B)-1),
    Q_beta=(m(t)-1) (u dot n) -2(m(B)-1).

At t=0 use any common unit n, so the separated classical
and quantum terms sum to the differentiable original log Z
score (m(0)=0). The classical norm alone need not be
differentiable there. These are exact pointwise decompositions
of the actual generated score, not claims of differentiability
of the two summands separately at its zero. Q_s differs from
STS's R_e by a deterministic scalar, so the same centered
covariance is obtained.

For a bounded global shape potential use a smooth function
ell(z) on [0,1] equal to (1/2)log z for z>=1/36 and constant
near zero, and put Psi=ell(t²/B²). It is regular at t=0.
In the good event t>=beta, Psi=log(t/B). Exactly L Psi=0 on
the full compact fibre, because the argument is homogeneous
of degree zero. Derivatives of Psi are bounded O(beta^-1)
on the bad event by smoothness and B>=4beta.
On t>=beta,
    partial_s Psi=(w dot n)/t -4/B,
and the analogous temporal derivative uses u and 2/B.
The exact remainder decomposition is

    Q_s=-(3/2)partial_s Psi+epsilon_s,
    Q_beta=-(3/2)partial_beta Psi+epsilon_beta.

The remainder on the good event is respectively
g(t)(w dot n)-4g(B), g(t)(u dot n)-2g(B).
Both are O(beta^-3) in Lp: split the difference into the
O(beta^-1) alignment deficit times O(beta^-2) and the
O(1) strength defect times sup|g'|. On the bad event
the defining Q values and Psi derivatives are bounded and
the original probability is O(exp(-c beta)). Hence

    ||epsilon_s||_p+||epsilon_beta||_p<=C_p beta^-3.

The leading shape term is O(beta^-2) in Lp by CS1 and the
exact derivative of the squared ratio. This estimate is
genuinely one order beyond subtracting only the leading
deterministic 6/B vacuum value in STS5. Further,
    s Q_s+beta Q_beta=t(m(t)-1)-B(m(B)-1)
exactly (including t=0 with the convention above).
The leading shape part cancels identically, NOT by bounding
each local error or imposing independent staple orientations.
At isotropy Q_s+Q_beta=O_Lp(beta^-3). These are local
estimates on the exact summed score; no extensive physical
bound on the remainder sum is inferred.

## CS4. Coherent signed tensor at the isotropic endpoint

At s=beta put B=6beta. On the good event the spatial
shape coefficient is exactly

    -(3/2)partial_s Psi
        = beta/(4 t²) (2 P_ss - P_st -4 P_tt).

This follows from
partial_s log(t/B)=-(partial_s D_e-8D_e/B)/(2t²)
and at s=beta
partial_s D_e-8D_e/B=beta(2P_ss-P_st-4P_tt)/3.
It is order beta^-2 in Lp. Replacing t² by B² here costs
O_Lp(beta^-3) using CS1; retaining the exact denominator
keeps all overlap information. At fixed link direction i
there are three transverse axes, each with its two actual
staples. At the same isotropic field consider three bare
spatial score directions indexed by which transverse axis
is labelled temporal. For each pair its three coefficients
sum to zero: if both staples on one axis the coefficients
are (-4,2,2); if they are on different axes (-1,-1,2).
No spatial rotation of the raw configurations is necessary.
The denominator t² is identical for the three choices.
With the global regularized Psi the cancellation also holds
on the bad event by homogeneity, since each staple weight
is varied twice across the three choices. For any chosen
link inventory of fixed orientation and the same complement,
the entire leading quantum score summed over the three
bare directions vanishes pointwise. This is true for
arbitrary signed mark functions, any fixed volume and
rectangular periods; no probabilistic or independence
argument is needed. See [visual proof](figures/YMCoherentStapleShape.svg).

However each single directional coefficient can have either
sign even in an arbitrarily coherent array. For example set
all staples to identity except one opposite pair on the
chosen temporal axis, taking exp(+theta i), exp(-theta i);
then the nonzero dispersion terms receive negative
coefficients. If the opposite pair lies on a spatial axis,
the leading sign is positive for sufficiently small nonzero
theta (direct coefficients or the exact rational controls).
These are admissible original frozen arrays via the six
distinct opposite links on a nonaliased lattice, as in TG42.
No equilibrium probability or sign of a physical covariance
is inferred from the examples. Thus it is invalid to
replace the directional correction by its zero scalar sum.

## CS5. Consume the cancellation in the complete signed marked response

Fix actual STS6 separated marks with disjoint selected
dependencies, common original complement Q and actual
periodic filter coefficients c_i. Define the Q-measurable
signed weight
    W=sum_i c_i(f_i-E f_i)(g_i-E g_i),
f_i=E[F_i|Q], g_i=E[G_i|Q].
The retained-score part of the FULL derivative is
Cov(W,A_Q); add both moving mark terms of STS6.
No assertion that the STS colour complement is BA93's
original retained grid. Use this exact representation
only when the marks meet its literal dependency guard,
or keep the original extra conditional terms.

The quantum correction to this whole signed derivative
in the spatial direction is exactly
    Cov(W,sum_e Q_s,e)
      = -(3/2) Cov(W,partial_s sum_e Psi_e)
           + Cov(W,sum_e epsilon_s,e).
No per-link absolute covariance sum is taken.
The deterministic aligned contribution has already
canceled. In the common-scale direction the entire first
covariance on the right is identically zero, even against
a coherent W spanning the whole lattice. For the original
spatial restoration its directional part is still present.
At isotropy and a fixed link-direction inventory the
three leading shape score sums have pointwise sum zero.
Thus on a common law and common W their three covariances
sum to zero, before any absolute values. The same holds
in the exact all-coupling score identity, where each
incident staple occurs twice across the three bare
directions. Both moving marks must remain; their
common-scale transport is axial, not zero.

Optional further exact selection, only when an actual
permutation symmetry of the transverse axes preserves
the box, action, inventory and Q: the leading shape sum
for a fixed direction has zero projection onto the
invariant subspace. Its covariance with W then equals
its covariance with W minus its invariant projection.
This follows by the unitary group average and the
three-direction cancellation. It removes an entire
scalar marked channel, not just independent local
terms, on that literal symmetry scope. A fixed physical
temporal filter is not in general invariant under
these permutations. Even at isotropy a rotated
observable is not the same test at fixed couplings.
Do not replace the fixed-time directional response
by the rotation average; even the finite vector
(2,-1,-1) tested against (1,0,0) has nonzero pairing
despite zero sum. No such symmetry is required for
the pointwise common-scale cancellation.

This calculation locates a precise defect in a proposed
scalarization of STS's extensive quantum remainder:
the whole O(beta^-2) leading part is a shape derivative,
not a common-coupling correction; it cancels exactly
in that common channel but generally survives in the
physical directional channel. The O(beta^-3) local
remainders still have an extensive signed covariance;
they are not automatically o(D_j). Nor is the
classical retained interaction bounded by this
calculation. No direct sum of independently positive
local estimates may be substituted for the coherent
signed restoration in TG177.

## CS6. BIDI and verification boundary

Forward: actual original retained staple action and
both moving marks, common-scale cancellation and
explicit directional shape derivative. Shared:
the existing complete signed outer covariance, including
classical, directional quantum, and remaining terms.
Backward: original TG143 / P.408,
E_j>=delta_G D_j-o(D_j) on the hypothetical slow
witness with common positive delta_G. This is still
OPEN. No new mandatory theorem; no alternative
terminal or uniform group/field/continuum claim.
The next useful calculation must establish a physical
bound or genuine defect of the fixed-direction signed
response, rather than count the common-scale identity
again as a mass-gap mechanism.

Formal algebra:
[Lean scalar identities](../../Artifacts/ym-terminal-frontier/CoherentStapleShape.lean).
Exact Python/SymPy verification:
[scripts/check_ym_coherent_staple_shape.py](../../scripts/check_ym_coherent_staple_shape.py).
Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s
Python: 6043 exact symbolic/rational assertions PASS,
including 512 rational six-unit-quaternion arrays, both
signs on coherent arrays, all 15 pair cancellations, and
the direction-sensitive pairing obstruction. Initial local git blob
e4b5e0a0a10eb77d8ba7ccf053213e18701b3a4f differed
by one blank line from commit 1299edac's checker.
Resolved by matching the extra newline and rerunning
all 6043 checks successfully. Local executed Git blob
ebd6f6f5c203742e337a95ae806602bf85652915 now matches
both the committed reported blob and the independently
computed Git SHA-1 of the fetched ASCII file. Visual proof rendered
locally and inspected, committed blob
d7c2826d147955659cbedea79fe853e1cb50534c matches local
SVG. No OpenCV necessary. No Lean/Agda kernel executable
available in local environment, no full continuous
Wilson integration, CI, master mutation, independent
review or standards certification. Both Clay flags false.
