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
