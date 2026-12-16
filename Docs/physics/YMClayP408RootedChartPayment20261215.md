# Rooted local chart, exceptional Gram and paired curvature payment

15 December 2026. Johl Brown / DASHI, ChatGPT-assisted.
Entry #1589 f6959b48e752f167180149049ff8caa4df8a7462.
Reuse original all-group marked UV §3,6,9
(YMClayTerminalAllGroupUniformMarkedUV20261204.md), TG113 GH1–6,
TG160 CW1–7, TG177 OS1–5, TG184 WC1–6, TG185 FT1–7,
TG186 WS1–4, FP1–5 (YMClayP408FastParityGram20261215.md),
TG143 TB1–5 and P.408. Wilson DOI 10.1103/PhysRevD.10.2445;
Faria da Veiga/O'Carroll arXiv:2005.00899 and Biskup
arXiv:math-ph/0610025 Thm 5.8 for inherited pressure/chessboard
provenance. Standard maximal-tree Haar coordinates, unitary telescoping,
conditional covariance, Holder, Taylor/Duhamel derivatives. New DASHI
deduction: rooted cluster-size payment, local tree-log remainder and
normalized derivative bounds, exact exceptional marked Gram extraction.
Retain donor/JMD/reviewer and SourceAttributionPolicy scopes.
Not a global chart construction, RG estimate or mass-gap proof.

## RP1. Exhaustive connected exceptional shells on the original law

Use the admitted original normalized all-set estimate at isotropy:
X_p=beta s(U_p), E exp(theta sum_(p in A) X_p)<=exp(J |A|/24)
for every deterministic distinct plaquette set A. All conditions and
coupling calendar of the cited owner remain required. Let Delta=20
be the nonaliased plaquette link-adjacency degree bound. Mark p bad if
X_p>=u, set lambda=theta u-J/24. Then Pr(A all bad)<=exp(-lambda |A|).
For any fixed root p let C_p be its connected bad component (empty
if root good). A component of size >=m contains a connected m-set
containing p. Choose a deterministic ordered spanning tree of each
such set; its depth-first closed walk of length 2(m-1) recovers the
vertex set. At most Delta^(2m-2) walks are possible, so

 Pr(|C_p|>=m) <= Delta^(2m-2) exp(-lambda m) <= 2^(-m)

if lambda>=log(2 Delta^2). This handles all connected sets, not merely
paths, with no independent plaquette or polymer-law assertion.
For 0<=t<log 2,

 E[exp(t |C_p|) 1_{|C_p|>=m}]
 <= sum_(k>=m) exp(t k) Pr(|C_p|>=k)
 <= exp(-(log 2-t)m)/(1-exp(-(log 2-t))).

A cluster reaching graph distance d has size >=d+1. Arbitrarily many
overlapping roots can be handled by a deterministic union bound or by
nonnegative linear weights; no independence. With polynomially many
roots, fixed physical separation, and original polynomial moment caps,
connected rough-cluster tail contributions are superpolynomially small
in the mesh-first limit. For fixed u and large beta a single bad
plaquette need not have small probability; this controls long connected
exceptional shells, not the union of every bad cell in a physical box.
This is not a statement of locality of all interactions between good
cells. In particular a chain of good cells can remain collectively slow.

## RP2. Exact marked payment, no normalization loss

On the actual law take any real vector W of square-integrable marks,
z=W-E W, Sigma=E zz^T. For an exceptional event B put p=Pr(B)<1,
K=E[1_B zz^T], b=E[1_B z] (use zero if p=0), and Sigma_g=Cov(W|B^c).
Expanding the good mean exactly gives

 Sigma-(1-p) Sigma_g=K+bb^T/(1-p),
 0<=K<=Sigma-(1-p)Sigma_g<=K/(1-p).                 (RP2)

The last step is Cauchy on B, bb^T<=p K; all inequalities are Loewner.
For a fixed symmetric signed filter T, the absolute error in the
UNNORMALIZED good contribution is <=Tr(|T| K)/(1-p).
For a normalized good-only comparison an additional p Sigma_g term
is required (do not conflate the two). The formula extends to a soft
chart weight by introducing an independent uniform auxiliary variable
only for the event split; it changes no original mark or law.
For q>1 and scalar projection f=v^T z,
 E[1_B f^2] <= Pr(B)^(1-1/q) ||f||_(2q)^2.
For a finite fixed signed filter apply this to each eigen-direction.
Together RP1 and RP2 pay the complete centered Gram, including the
between-component correction, for long connected rough clusters on
the existing ordered physical witness with polynomial mark/filter
caps and a positive fixed-j inner-limit D_j. A moving late-j D_j
must retain its explicit denominator. This is actual relative
exceptional payment, not an assumption of a uniformly positive gap.

## RP3. Bounded rooted tree charts from actual curvature

Use a nonwrapping coordinate box with vertices {0,...,R}^4. Let P_v
be the canonical path from the lower corner to v, taking axes in
increasing order. Its prefix tree is acyclic; fix that tree by based
Haar gauge transformations, extend it to a global spanning tree if
desired, with all other original plaquette weights retained. For
an internal positive edge e=(v,v+i), the tree-coordinate holonomy
is P_v U_e P_(v+i)^-1. Bubble the final i step through the later-axis
steps in P_v. Exactly ell_e=sum_(j>i) v_j<=3R elementary square
interchanges are needed. Each interchange ratio is a conjugated
original plaquette or its inverse: telescoping the path ratios
recovers the exact holonomy, with orientation/conjugation retained.
Tree edges have ell_e=0. In normalized quaternion chord norm,

 ||U_e^tree-I|| <= sum_(p in path strip) sqrt(2 X_p/beta).

For SU2 use the principal log x_e, |x_e| in [0,pi]; outside the
single antipodal coordinate singularity choose any log of norm pi
for the bound. Since theta<= (pi/2)*2 sin(theta/2),
 ||x_e||_k <= (pi/2) sqrt(2/beta) ell_e M_k,
 M_k=max_p ||sqrt(X_p)||_k,
 for every fixed k>=1. Inherited single-row moments bound M_k
uniformly. These are original-law annealed bounds on rooted local
tree coordinates, not independent Gaussian coordinates.
For radius 0<r0<=pi/2, a non-tree edge outside the chart implies
some strip plaquette has X_p>2 r0^2 beta/(pi^2 ell_e^2). Therefore

 Pr(|x_e|>r0)<=ell_e exp(J/24-2 theta r0^2 beta/(pi^2 ell_e^2)).

For a fixed box use union over its at most 4(R+1)^4 edges. It is
small as beta->infinity at fixed R, but generally NOT superpolynomial
in a at beta~log(1/a); growing R degrades the bound. RP2 gives the
exact marked cost rather than replacing it by probability alone.
Small curvature does not bound winding holonomies on a periodic torus.
No global capture of TG185's smooth transverse chart is asserted.

## RP4. Actual local action and Haar remainder jets

On the bounded box, in its tree-fixed logarithmic coordinates, an
internal plaquette is a product of four exp(+-x_e), tree links zero.
For a direction v set b_p(v)=sum_(edge occurrences) |v_e|.
For any k fixed directions v_1,...,v_k, the absolute mixed derivative
of its normalized scalar trace at any real x is <=prod_i b_p(v_i).
Proof: each derivative of a matrix exponential has the ordered-simplex
Duhamel formula summed over permutations of insertions, all intervening
exponentials unitary; simplex volume cancels permutation count.
Apply the multinomial product rule across the four factors.
No small-field assumption is needed for this derivative inequality.

Let S_B=beta sum of a deterministic inventory of internal plaquette
deficits, with each row assigned once to an admitted rooted box
containing it. At zero each first derivative vanishes. Subtract the
constant and full quadratic Taylor term of this local sum, and write
R_e,R_o for the even and odd remainders as in FP1. Pointwise, with
D_v the ordinary log-coordinate directional derivative,
 |R_e|<=beta sum_p b_p(x)^4/24,
 |R_o|<=beta sum_p b_p(x)^3/6,
 |D_v R_o|<=beta sum_p b_p(v)b_p(x)^2/2,
 |D_v D_w R_e|<=beta sum_p b_p(v)b_p(w)b_p(x)^2/2,
 |D_v D_w R_o|<=beta sum_p b_p(v)b_p(w)b_p(x).

The last three follow from Taylor of the first/second derivatives
and their parity, using the same mixed derivative bound.
Thus on the original law, for fixed box R and fixed deterministic
bounded directions, with tilde D=beta^(-1/2)D and each fixed k>=1,

 ||R_e||_k, ||tilde D_v tilde D_w R_e||_k=O_R,k(beta^-1),
 ||R_o||_k, ||tilde D_v R_o||_k,
 ||tilde D_v tilde D_w R_o||_k=O_R,k(beta^-1/2).

For example b_p(x) has L^k cap <=4 (pi/2) sqrt(2/beta) 3R M_k.
Use Minkowski on the actual assigned rows; no independence.
The SU2 Haar chart factor on each free non-tree link is proportional
to (sin |x|/|x|)^2. On |x|<=r0<=pi/2 its negative logarithm is
even, O(|x|^2), with bounded Hessian (smooth extension at zero).
Therefore its local L^k value on the chart and normalized second
derivative cost O_R,k(beta^-1). This is the literal product Haar
tree-log Jacobian, not the background-dependent transverse slice
Jacobian of FT1. The latter requires its own global estimate.

For the explicit LOCAL paired remainder K_B=R_e-log cosh R_o,
Holder and |tanh z|<=|z| yield
 ||tilde D_v tilde D_w K_B||_k=O_R,k(beta^-1),
including the negative connected term
 -sech^2(R_o) tilde D_v R_o tilde D_w R_o.
This is a bound on this explicit local function under the original
law; it is NOT a factorization of the full effective action into
independent K_B. The full sign pairing has log cosh(sum R_o,B plus
exterior and Jacobian terms), not sum log cosh(R_o,B). Even disjoint
directions can have a cross reaction. Outer touching plaquettes
must be assigned to boxes containing them or retained exactly.
For a fixed deterministic partition all original rows can be assigned
once, but overlapping tree charts are different coordinate maps and
cannot be multiplied as independent Haar factors. No global Gaussian
substitution follows.

## RP5. Consume only admitted marked shell terms

For the actual centered BC5 weight Phi=u^2-(E/D)v^2, on the original
retained measure the local estimate transfers to any L^k remainder
test H_B by
 |E[(Phi/D) H_B]|<=||Phi/D||_(k') ||H_B||_k.
For separated original private blocks use TG113 GH6/TG160 CW7 on
their admitted original moments and geometry. For long bad
connected shells use RP1–2. These give actual uniform local
normalized derivative bounds and a summable exceptional-cluster
tail. They do NOT control the coherent sum of near-field good
interactions across retained columns. Nor does a fixed-box
O(beta^-1) cap suffice when the number of boxes grows polynomially
in 1/a or the physical mark weight grows. In TG185 the matched
logarithmic kinetic/quartic coefficient has no established positive
reserve; the finite nonconstant reference also has the TG170
massless singlet control. A positive gap cannot be inferred from
these local bounds or from the auxiliary sweep clock (original
column sweep owner).

Controlling statuses: exhaustive bad-component counting and
long connected bad-shell payment DERIVED at inherited all-set
scope; deterministic local plaquette row assignment DERIVED;
bounded rooted SU2 tree-chart action/Jacobian jets DERIVED;
full TG185 smooth chart complement and Jacobian physical payment
OPEN; uniform signed good-shell summation OPEN; uniform
renormalized radial and collective nonconstant-mode control OPEN;
independent strict margin and B2/L5 OPEN. Both Clay flags false.
No additional mandatory criterion. These are partial forward
payments in the existing BIDI weld, not a claimed completion.

## RP6. Verification

Executed scripts/check_ym_rooted_chart_payment.js in available
JavaScript runtime: 22661 exact integer assertions PASS; fetched
committed blob c053114b368862e38ee4d546a183a3e19caa339d
byte-identical to executed source. First invocation had a mixed
BigInt/Number exponent error, corrected before successful run.
Controls: nonuniform finite law and six scalar projections of
the exceptional Gram, Q8 noncommutative canonical path
interchanges in 4D boxes, positive slow transfer. These are finite
algebra/incidence controls, not compact continuous integration,
cluster probability measurements or kernel acceptance.
Lean arithmetic receiver source only. No CI, master mutation
or independent acceptance.


## RP7. Actual full center fibre: connected-surface exchange

Continuation at 8d4797b5. Use BA65/93's all-set moments on the
original full anisotropic law, CT4 and TG177; no identification with
the TG185 antipodal fast-coordinate sign. The classical SO(3) x Z2
formulation belongs to Mack/Petkova and Tomboulis; see the discussion
in arXiv:hep-lat/0108004 (Center vortices on SU(2) lattices).
The new application here is a two-conditional-replica exchange of
exact connected disagreement surfaces and its physical score budget.
Keep original Wilson/Balaban and all prior provenance.

For SU(2) let Q be the complete adjoint link field, on the literal
periodic torus. Choose measurable lifts Uhat_e of Q_e; the original
links are sigma_e Uhat_e with sigma_e in Z2. Haar disintegrates with
uniform finite centre fibres. At fixed Q the exact sign law is
proportional to exp(sum_p w_p t_p(Q) (delta sigma)_p), where t_p
is the original normalized trace of the lifted plaquette and w_p
is s or beta. No positivity of t_p and no independence of the
signs is assumed. Equivalently push forward the sign variables
to c=delta sigma: the counting multiplicity of every element
of im delta is |ker delta|, a common constant. Work on that exact
image, not on independently variable plaquette signs.

This argument also applies analytically to any admitted compact
connected simple G with finite centre Z(G), faithful unitary rho,
and Q the complete G/Z(G) link field: conditional plaquette
centre variables c in im delta have the same multiplicity, with
weight exp(sum_p w_p Re tr rho(c_p Uhat_p)/dim rho).
Centreless groups have a trivial fibre. No general representation
identification or extra group coverage of the rest of L5 follows.

Draw two conditional replicas at the SAME Q; let c1,c2 denote
their centre plaquette fields and d=c1 c2^(-1). The support of d
is the relative disagreement surface, not the negative-plaquette
set of either separate sample. Since delta d=1 on every cube,
join two supported plaquettes if they belong to the same cube.
Each connected component separately satisfies the cube equation:
all supported faces of any one cube are joined. The graph degree
is <=20 (four incident cubes, five other faces apiece) on the
nonaliased four-dimensional torus.

Any such component with fewer than Lmin=min_i L_i faces defines
an exact 2-cochain, even for finite abelian centre coefficients.
Indeed its cocycle evaluates trivially on each coordinate 2-torus:
choose a translate in one of the two complementary directions
which misses all its faces. Such a translate exists since there
are at least Lmin distinct choices. These six coordinate tori
generate H_2 of the torus; H_1 is free, so the evaluations
detect H^2 with these coefficients by the universal coefficient
theorem. Thus its class vanishes. Keep all nonexact components
as exceptional; never independently swap a topological sector.

Let F,G be real original marks which, at fixed Q, depend only on
centre plaquette variables in deterministic face inventories I_F,
I_G. In particular this holds for functions of finitely many
contractible Wilson-loop holonomies with specified spanning
2-chains contained in their respective separated time windows:
central multiplication of the links along a loop evaluates
delta sigma on its spanning chain. Products and finite sums with
polynomial inventory and mark caps are allowed. It does not
automatically hold for winding marks or arbitrary admitted words.
Let m<=Lmin be a positive integer such that no component of
size <m can meet both inventories (e.g. m<=their graph distance).
Good means every disagreement component has size <m.

On Good exchange between c1,c2 every entire component meeting
I_F, retaining all other plaquettes. Both resulting cochains
remain in im delta because each exchanged component is exact.
The map is an involution: disagreement support, components,
and the selection by I_F do not change. In general centre
coefficients the relative value is inverted on exchanged faces,
not deleted. Both original conditional weights have an unchanged
PRODUCT, since on each plaquette the two original trace values
are merely exchanged. The full score sum A1+A2 is unchanged,
for any deterministic plaquette coefficients in A. The F values
are exchanged, while both G values are unchanged, including
nonlinear functions of the indicated holonomies. Thus the
signed product (F1-F2)(G1-G2) changes sign and cancels exactly
on Good at each Q. No reconstruction of a particular link lift
is needed, and all original winding/gauge multiplicities survive
in the conditional pushforward.

## RP8. Quantitative physical payment from the existing all-set estimate

For SU(2) on a disagreement plaquette the two normalized traces
are opposite, so at least one has deficit 1-Re tr >=1.
For a nontrivial finite centre of general faithful G put
epsilon_G=min_(z!=1)||rho(z)-I||_rho>0. The two original
plaquette matrices differ in normalized chord norm by at least
epsilon_G; by the triangle inequality one has deficit >=
epsilon_G^2/8. Denote either lower bound by c_G>0.

On BA65/93's calendar, for sqrt(beta)<=s<=beta, all w_p>=s.
For any distinct deterministic face set I the probability under
either original marginal that all its faces have deficit >=c_G
is at most exp(-lambda |I|), lambda=theta c_G s-J_*.
This uses the inherited moment estimate directly, not a new
conditional moment assertion. In the paired law the marginals
are exactly the original law. For I contained in disagreement,
assign each p to a replica with large deficit. For a fixed
assignment, Cauchy bounds its probability by
exp(-lambda |I|/2), even though the unconditional replicas are
correlated through Q. Union over the 2^|I| assignments gives

    Pr(I subset disagreement) <= (2 exp(-lambda/2))^|I|.

Rooted connected-set counting RP1 with cube adjacency therefore
gives, for P the number of original plaquettes,

    Pr(Bad) <= P * 20^(2m-2) * (2 exp(-lambda/2))^m.     (RP7)

The proof uses an m-set inside any component of size >=m.
If the two physical mark fillings have positive separated
time windows and every side has a positive physical size,
choose m of order a^(-kappa), 0<kappa<1, below the graph
separation and Lmin. At fixed physical period and polynomial
geometry this probability is O(a^K) for every K uniformly on
sqrt(beta)<=s<=beta as beta->infinity. In fact a fixed
s sufficiently large already suffices in RP7. No suppression
of every local defect is needed.

Conditional covariance has the exact replica representation
Cov_s(F,G|Q)=E_pair[(F1-F2)(G1-G2)/2|Q]. By exchange on Good,

    E_Q |Cov_s(F,G|Q)|
       <= (1/2) E_pair[|(F1-F2)(G1-G2)| 1_Bad].          (RP8)

For literal fixed marks with polynomial sup caps, this is at most
2||F||inf||G||inf Pr(Bad); polynomial finite higher moments work
by Holder on the original replica marginals. At finite cutoff
differentiating the conditional pair law gives score
A1+A2-2 A_Q, A_Q=E_s[A|Q], and differentiating the Q marginal
gives A_Q-E_s A. Both are invariant under the same exchange.
Consequently the entire derivative of E_Q Cov_s(F,G|Q) is

    (1/2) E_pair[(F1-F2)(G1-G2)
          (A1+A2-A_Q-E_s A) 1_Bad].                     (RP9)

Here A is the complete original spatial score and F,G are held
fixed. The conditional derivative itself also cancels on Good
before taking its conditional absolute value (use its conditional
score A1+A2-2 A_Q). The bound for either averaged derivative
is 8||F||inf||G||inf||A||inf Pr(Bad). There is no independent
mark normalization or moving conditional mean omitted. Any
explicitly coupling-dependent raw mark needs its literal
additional derivative; the cancellation also applies to that
term if its differentiated marks satisfy the same face guard.

Use the actual separated reflected marks in each signed BC5/
TG177 placement separately with its original support and period.
All admitted polynomial calibration factors are permitted.
For these contractible-loop marks the complete centre-private
term and its strong-path restoration derivative are thus
superpolynomially small mesh-first, hence o(D_j) on the fixed-j
slow witness with positive inner D_j lower limit. Integration over
the strong interval costs only beta=O(log(1/a)). This removes
a whole conditional interacting centre-sign sector, not only
the static winding mixture or a fixed collection of singletons.

## RP9. Weld to the existing physical response, remaining source

Exact total covariance on the same original law is
Cov_s(F,G)=E_Q Cov_s(F,G|Q)+Cov_s(E_s[F|Q],E_s[G|Q]).
RP8–9 pay the first term and its complete derivative in the
above scope; the second retains the full interacting quotient
law and BOTH moving conditional marks. It is not the pure
adjoint Wilson measure with signs discarded. No claim that
the residual quotient law obeys BA93's other grid estimates,
or that Q equals any existing retained chart. In particular
the original retained continuous nonconstant modes and their
signed neutral interaction are not controlled by this exchange.
Do not combine the weak-s BA93 cut with this different Q by
an unproved identification. This is an optional actual
strong-path forward payment to existing TG177/PM/P.408, not
an additional compulsory terminal. B2/L5 remains OPEN and
both Clay flags false.

Testing: local Python exact cubical bit-cochain and rational
[checker](../../scripts/check_ym_center_surface_exchange.py),
13,803 assertions PASS. Executed and uploaded blob
3e6497bb13cdff3adde2f18b51a8055c2eda20b9. Full periodic cubical
incidences, random exact disagreements, componentwise cube
closure, exact GF(2) lifting and nontrivial winding sheet;
six fixed Q8 backgrounds on a restricted four-link centre
inventory with exact paired weights, involution, score sum,
mark exchange, conditional covariance and tangent cancellation.
This is not full conditional enumeration of the large lattice
or numerical integration of continuous Wilson law; the topology,
all-set transfer, general finite-centre extension and physical
limit are analytical. Scalar Lean source appended in the
existing PM module; kernel unchecked. No CI/master mutation
or independent acceptance.


## RP10. Reuse P.30: strong-path localization of the actual moving quotient marks

15 December 2026, entry 8ca55fdb. Re-audit
[the earlier P.30 owner](YMClayTerminalCentralFluxResidual20261207.md),
P.114–118, and [P.52](YMClayTerminalRetainedCollarLocalization20261207.md).
P.30 already supplies partial-shared quotient replicas, exact component
exchange, localized conditional means and the central conditional
coupling Hessian at the admitted isotropic point. RP7–9 transport the
separated center-private response to the admitted strong anisotropic
calendar and differentiate it. The following is the new derivative
weld, not a re-claim of P.30. Preserve P.30 JMD, donor, cochain,
Mack/Petkova, Kovacs/Tomboulis and reviewer provenance.

Use RP7's original finite compact Wilson law mu_s proportional to
exp(s A) mu_0, sqrt(beta)<=s<=beta, with the literal raw mark F
held fixed, bounded by B_F. Write B_A=||A||inf. Let Q be the full
G/Z(G) link field, R a deterministic restriction containing the links
of F and a graph collar of its contractible filling inventory X.
Let m>=1 be smaller than the shortest torus side and the face
distance from X to any face whose quotient legs are not all in R.
Choose m of order a^(-kappa), 0<kappa<1, at fixed positive physical
separations; all mark, geometry and score caps polynomial in 1/a.
The original coupling calendar and BA65/93 moment hypotheses remain
essential. All derivatives below hold R, Q, the lattice and raw mark
fixed. Define f_s=E_s[F|Q], f_R,s=E_s[F|R], and g_s=f_s-f_R,s.

Draw two ORIGINAL replicas independently conditional on R, with
possibly different full quotient fields Q1,Q2. Their unconditional
marginals are each mu_s, not independent in general. Condition
further on Q1,Q2; the centre flux variables have the original
conditional laws of P.114. Their difference remains globally exact.
On shared faces the same section lifts and coefficients apply.
If a disagreement component meeting X reaches outside the shared
collar, its connected prefix contains m supported shared faces.
If it remains inside but has at least m faces, it likewise contains
a connected m-set in the shared collar. Exclude the event Bad that
ANY connected m-set of disagreement faces is contained in the
shared region. By RP8/P.116, Pr_s(Bad)<=epsilon_a where

    epsilon_a = min(1, P * 20^(2m-2) * (2 exp(-lambda/2))^m),
    lambda = theta c_G s-J_*.

The bound counts only faces on which the two quotient backgrounds
agree; there is no roughness inference where they differ. On Good
every component touching X lies in the shared collar, has <m faces,
and is exact by P.115/RP7. Switch all of those components. The two
full quotient arrays remain unchanged, the F values are exchanged,
and the entire original paired weight and A1+A2 are invariant.
Bad and Good are invariant under the switch. This is precisely the
partial-shared exchange of P.115–117 on the strong-path moment
calendar; no independent center or quotient factors are assumed.

For any bounded real test G(Q) held fixed during differentiation,
write B_G=||G||inf and

    T_s(G)=E_s[g_s G(Q)]
          = (1/2) E_pair[(F1-F2)(G(Q1)-G(Q2))].

The identity is P.117's tower/polarization, valid also for arbitrary
measurable G. The switch cancels the signed product on Good at
each s. The pair law relative to its s=0 version has density
proportional to exp(s(A1+A2))/(Z_s Z_R,s), with the normalization
constants understood as ratios to s=0; Z_R,s=E_0[exp(s A)|R].
Its logarithmic derivative is exactly

    A1+A2-E_s[A|R]-E_s A.

All four terms are invariant under the switch: R is unchanged and
the full original score sum is preserved. Thus

    |T_s(G)| <= 2 B_F B_G epsilon_a,
    |d_s T_s(G)| <= 8 B_F B_G B_A epsilon_a.

On the original single-copy Q marginal, differentiation gives

    d_s T_s(G)
      = E_s[g'_s G] + E_s[g_s G (A_Q-E_s A)],
    A_Q=E_s[A|Q],
    g'_s=Cov_s(F,A|Q)-Cov_s(F,A|R).

There is no independent normalization or derivative of G.
Use the dual sign test for g_s, and separately for g'_s, freezing
that test at the s at which the derivative is evaluated. Since
|A_Q-E_s A|<=2 B_A, the combined bounds give

    ||g_s||_1 <= 2 B_F epsilon_a,
    ||g'_s||_1 <= 12 B_F B_A epsilon_a.             (RP10)

This is locality of the actual MOVING conditional mark on the
strong restoration interval, not only of its static value at
isotropy. With ||g_s||inf<=2B_F and
||g'_s||inf<=4B_F B_A by conditional covariance, interpolation
gives superpolynomial Lp errors for any fixed finite p. Complex
marks can use real/imaginary parts or the conjugate-phase dual.
Every quantity uses the original interacting measure. No uniform
worst-background localization is claimed.

The argument extends to every fixed finite derivative order n:
conditional and marginal exponential normalizer derivatives are
conditional cumulant polynomials, uniformly bounded by C_n times
(1+B_A)^n. All logarithmic pair-density derivatives are functions
of the unchanged R, the full score sum and the global normalizer.
Hence every derivative of the pair density is exchange-invariant
on Good, giving |T_s^(n)(G)| <= C_n B_F B_G (1+B_A)^n epsilon_a.
Leibniz on the single-copy marginal and induction with the dual
sign test give ||g_s^(n)||_1 <= C'_n B_F (1+B_A)^n epsilon_a.
This is fixed n, not a growing-order or analytic continuation
claim. No new mandatory gate.

## RP11. Localize the whole signed quotient derivative without a pressure bill

Use the actual separated contractible F,G of RP8–9, with their
fixed deterministic collars R_F,R_G; choose m so collars are
strictly interior to the relevant reflection halves whenever
a reflected pairing is used. Set f=E_s[F|R_F], g=E_s[G|R_G].
At each spatial plaquette p use its literal normalized trace
a_p and a collar R_p of the same mesoscopic radius, and write

    A_loc = sum_p E_s[a_p|R_p].

The exact full quotient score is A_Q=sum_p E_s[a_p|Q].
RP10 gives ||A_Q-A_loc||_1<=sum_p 2||a_p||inf epsilon_a
with a uniform rooted/collar bound; polynomial face count is paid.
This is an approximation of the score on the SAME marginal,
not a replacement of the marginal by the product of local actions.
It also extends P.118's center Hessian row estimate to the strong
path wherever the stated geometry and original moment bounds hold.

By RP8–9 and RP10, for every fixed K>0 on the admitted calendar,

    Cov_s(F,G) = Cov_s(f,g) + O(a^K),
    d_s Cov_s(F,G)
      = Cov_s((f-E_s f)(g-E_s g), A_loc)
        + Cov_s(f',g)+Cov_s(f,g') + O(a^K).        (RP11)

Indeed differentiate the exact total covariance before making
any substitution. The quotient marginal's score is A_Q-E_s A.
The two moving terms are E_s[F|Q]' and E_s[G|Q]'. Replace each
mark, moving mark and the score by its localized representative
using RP10 and the polynomial sup bounds on the other factors.
No derivative of an unspecified error term is taken. The sign
of the three displayed terms is kept until complete assembly.
For F or G with explicit raw coupling dependence, retain its
literal derivative and require the same support/cap guard.

One may restrict the moving local derivative further to contact
scores: choose A_near as the sum of plaquette scores within m
of X, A_far the rest, and enlarge R_F so that all near
dependencies and its buffer are contained. Then

    Cov_s(F,A_far|R_F)
     = E_s[Cov_s(F,A_far|Q)|R_F]
       + Cov_s(E_s[F|Q],E_s[A_far|Q]|R_F).

The first term is superpolynomial in averaged absolute value
by P.116/RP8 summed over remote faces. The second is bounded
in L1 by 2||A_far||inf ||E_s[F|Q]-E_s[F|R_F]||_1.
Thus f'=Cov_s(F,A_near|R_F)+O_L1(a^K) for each K.
The same applies to g. Short/contact nonlinear effects remain
inside these literal conditional covariances. Their sign is
not prescribed.

Apply RP11 separately to all actual signed BC5 or P.408
placements, with literal H/H*, both original blank arcs and
the same period and partition. Keep the filter coefficients
fixed in a coupling derivative (or use the existing quotient
rule on the complete D,E). At fixed j the backward witness has
a positive mesh-first D_j and all calibration caps are
polynomial. The full joint error therefore is o(D_j); strong
interval integration costs only O(beta). The original weak
interval remains on its BA93/94 representation, not silently
replaced by this quotient. No equality of the quotient with
the BA93 retained grid is asserted.

This completes the local center-induced marked/score
representation and its first derivative on the strong path
for the admitted contractible class. It does NOT prove
attenuation of the localized continuous quotient variables.
The shared continuous marginal still contains all induced
interactions, winding/background geometry and neutral long modes.
In particular no independent positive mass term, sign of the
remaining signed covariance or common per-group physical
constant is established. L5.b/c remain OPEN; RP10–11 are a
scoped L5.a payment. All-group source applicability and
general path/winding words remain guarded; no new required
terminal.

Verification: [exact checker](../../scripts/check_ym_center_moving_locality.py)
local single-thread Python timeout 90s: 23,144 rational
assertions PASS. Executed and committed blob
b3410b0a40213bee7c18df1aba17f701c7c5f585, read back exactly.
The finite fixtures test the partial-shared pair derivative,
good switch, adverse coupled sector, dual tests and exact
product rule, not continuous Wilson integration. P.30/RP7
own the actual cubical exchange; higher-order bounds are
analytical and the scalar Lean receiver remains unchecked.
No CI/master mutation or independent acceptance.
Both Clay flags false.
