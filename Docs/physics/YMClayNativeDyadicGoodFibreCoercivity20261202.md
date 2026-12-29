# Native dyadic constrained good-fibre coercivity and response

2 December 2026. Continues the actual original Wilson exceptional-contour proof at a05156774b. This note constructs a volume-independent good-fibre estimate from the actual dyadic holonomy, not an abstract assumed Hessian. It is a mathematical proof with an exact finite stencil regression and a source-written safe Agda incidence certificate, not a full continuum/mass-gap theorem.

## 1. Actual geometry and Haar chart: remove the entire within-block tree

Use fine side L=2M (M>=2), positive links, original normalized product SU(N) Haar, normalized trace deficit d(U)=1-ReTr(U)/N=||I-U||_F^2/(2N). For each even root r, offsets x in {0,1}^4 form a block. Choose the increasing-axis path P_x from root to r+x. Their prefix tree has 15 edges, including the four first selected pair edges. All roots and trees are disjoint. Set gamma(r)=I, gamma(r+x)=holonomy P_x. With original gauge convention gamma(start) U_e gamma(end)^-1, all tree edges become I. The original tree variables can equivalently be gamma at nonroot sites, by recursive inverse U_parent,child=gamma(parent)^-1 gamma(child). This is a triangular product Haar transformation, one left translation per child at fixed ancestors. For fixed tree variables the remaining links transform by bilateral Haar translations. Consequently original normalized Haar becomes product Haar in the tree and off-tree variables; gauge-invariant action and marks do not depend on the tree variables. The second selected edge of each pair now equals W=the actual native coarse holonomy. Those edges cross from one block to the next and are distinct from the tree. In this chart fixing W leaves 45 M^4 free links (64M^4 minus 15M^4 tree and 4M^4 selected crossing edges). No approximation or determinant from this change of variables. This extends the midpoint-only gauge quotient at a05156774b. Reuse Geo.Geometry and BalabanClayGate4SpanningTreeGaugeSliceExact for native formalization.

Define J(W)_e=I on within-block edges and W_{r,i} on EVERY edge crossing from root block r to r+2e_i. This is a pointwise section of the actual block map, agrees with all tree and fixed crossing edge constraints, and its plaquette holonomies are I unless both active axes cross block boundaries, when they are the corresponding coarse plaquette. In particular ||I-J(W)_p||_F <= eta whenever all coarse plaquettes have Frobenius deficit <= eta. No assumption that individual W links are near identity, and flat periodic toron holonomies are permitted.

## 2. Exact short path fillings, without assuming an abstract Poincare inequality

For fine edge e=(r+x,i), let y be its endpoint offset in its own root block. Compare the positive words P_x followed by i, and (ii if x_i=1, empty otherwise) followed by P_y. They have the same endpoint. When x_i=0, move i left past the higher present axes (at most 3 swaps). When x_i=1, move the final i past higher present axes and move both i occurrences past lower present axes (at most 6 swaps). All swaps involve i, so each swap anchor lies at parity offset in {0,1}^4 of the starting root; the same statement holds at periodic wrap. Each swap replaces adjacent different positive axes, with discrepancy one oriented plaquette, conjugated by the prefix path. Thus if P_j are the successive path holonomies,
  P_j P_(j+1)^-1 = H_prefix p^sign H_prefix^-1.
Multiplying these discrepancies in order telescopes to P_source P_target^-1. In root gauge at fixed W, P_source=U_e and P_target=J(W)_e. This gives the exact nonlinear reconstruction
  U_e J(W)_e^-1 = product of <=6 conjugated signed actual fine plaquette holonomies.
The analogous additive signed filling is h_e=(sum signed plaquette curls) on the fixed-coarse root-gauge tangent, because the tree and selected crossing tangent entries vanish.

The local stencil is the finite list of 16 offsets x times four axes i. Counting swap anchors by parity z and orientation, with z in lexicographic binary order, gives these six rows:
  01: 8,0,0,0,4,0,0,0,4,0,0,0,0,0,0,0
  02: 6,0,4,0,2,0,0,0,2,0,0,0,2,0,0,0
  03: 5,4,1,0,1,0,1,0,1,0,1,0,1,0,1,0
  12: 4,0,2,0,2,0,0,0,4,0,2,0,2,0,0,0
  13: 3,2,1,0,1,0,1,0,3,2,1,0,1,0,1,0
  23: 2,1,1,0,2,1,1,0,2,1,1,0,2,1,1,0.
This is a finite arithmetic certificate: bring each successive target letter to the front of the remaining source word by adjacent swaps; the base is the accumulated prefix. The exact procedure is given in YMClayNativeDyadicPathFillingStencilExact.agda (all64Rows, allRowsFill, allAnchorsLocal, rowSix, columnEight, source-written pending kernel). Each fine plaquette anchor belongs to one starting root block, so every column appears <=8 times in the entire torus. Each row has <=6 occurrences. By Cauchy-Schwarz and summation the squared operator bound is 48, uniform M. The native periodic test verifies signed boundary equality, not just row counts.

For arbitrary unitary U, the product telescoping inequality ||I-product g_j||_F <= sum ||I-g_j||_F gives
  ||I-U_e J_e^-1||_F <= sum_{p in filling(e)} ||I-U_p||_F,
  sum_e ||I-U_e J_e^-1||_F^2 <= 48 sum_p ||I-U_p||_F^2.
This is the actual relative chart deviation, not an assumption of global small link angles. A marked relative link deviation >= t in Frobenius norm requires one of <=6 actual fine plaquettes with d_p>=t^2/(72N). Each such plaquette witnesses <=8 distinct marked links. Existing sparse SU(2) chessboard with kappa>0 gives for m specified relative-bad edges a bound min(1,6^m exp[-kappa_beta(t^2/(72N))*ceil(m/8)]). Thus the tree chart's exceptional deviations also have an actual sparse bound on the original fine law, conditional on the prior chessboard domain/applicability. This is not a uniform probability that every edge in an unbounded volume is good.

## 3. Actual uniform small-curvature reference Hessian on the constrained fibre

At fixed W use independent free coordinates U_e=exp(A_e) J_e; tree and selected crossing edges are fixed, A_e=0 there. Let h be tangent, with squared norm sum ||h_e||_F^2. At A=0, differentiate the nonlinear filling identity. If W is flat, every p=I, so all differentiated conjugation terms vanish; unitary factors preserve Frobenius norm. Write Dp[h] for the differential of actual fine plaquette. The row/column estimate gives
  ||h|| <= sqrt(48) (sum ||Dp[h]||_F^2)^1/2.
This also permits nontrivial global flat holonomies and is not the unconstrained Hodge gap.

If coarse curvature <=eta in Frobenius norm, every reference fine p is within eta of identity. Differentiating H p^sign H^-1 yields a term of norm <=||Dp[h]||_F and a commutator term <=2 eta ||DH[h]||_F. The prefix contains at most five edges, hence ||DH[h]||_F <= sum_prefix ||h_e||_F. Each row has <=30 prefix occurrences; every prefix edge starts inside its original root block, since every swap anchor is inside that block. Each column is therefore used <=64*30=1920 times. The prefix incidence operator norm is <=sqrt(30*1920)=240. Product-rule unitary bounds yield
  ||h|| <= sqrt(48)||Dp[h]|| + 480 eta ||h||.
For eta<=1/960 this gives ||Dp[h]||^2 >= ||h||^2/192. The nonlinear Wilson action S=beta sum_p ||I-U_p||_F^2/(2N) has at A=0
  D^2 S[h,h]=(beta/N) sum_p (||Dp[h]||_F^2 + Re <p-I,D^2p[h,h]>_F).
Duhamel differentiation of exp on anti-Hermitian matrices gives ||D exp[h]||_op<=||h||_op and ||D^2 exp[h,h]||_F<=||h||_F^2; multiplication by unitaries preserves F-norm, so ||D^2 p[h,h]||_F <= (sum_{e in p}||h_e||_F)^2. Cauchy-Schwarz and six plaquettes per fine edge give sum_p ||D^2p||_F<=24||h||^2. For eta<=1/9216 (implying eta<=1/960), therefore
  D^2 S(0)[h,h] >= beta/(384N)||h||^2.
This is a nonzero volume-independent actual reference Hessian bound on the fixed native coarse fibre. It is deliberately conservative; no five abstract relative-remainder sockets used. At flat W one has the sharper beta/(48N) from the exact stencil.

## 4. Good-chart Hessian and actual conditional local covariance

Take a Cartesian convex box in orthonormal real Lie-algebra coordinates for each free edge, with Euclidean radius <=r and r below a fixed injectivity radius. Use product of these boxes, including only the good chart U_e=exp A_e J_e. Haar becomes product density j(A_e), j positive smooth on a neighbourhood of the box (standard exponential chart Jacobian, compact finite-dimensional group). Let H_N be a bound on the Hessian norm of log j in that fixed chart; it exists by compactness and is independent of volume and W.

The mixed Duhamel formula for exp at anti-Hermitian A bounds kth derivative in operator norm by the product of the kth direction norms: integrate products of unitary factors and directions over simplices, with the permutation sum canceling simplex volume. The same applies to inverse exp(-A) and right multiplication by fixed unitaries. The third derivative of one normalized trace plaquette in directions A,h,h is bounded by
  (sum_{e in p} ||A_e||_op)(sum_{e in p}||h_e||_F)^2.
Summing plaquettes gives |D^3 S[A,h,h]|<=96 beta r ||h||^2. Thus r<=1/(73728 N) implies D^2 S(A)>=beta/(768 N). For beta>=1536 N H_N the actual chart potential V=S-sum_e log j(A_e) has
  D^2 V >= lambda I, lambda=beta/(1536 N).
All constants are in microscopic dimensionless units. Off-diagonal Hessian blocks vanish for edges not sharing a plaquette; their row and column sums of operator norms are <=18 beta, by the same mixed Duhamel derivative bound, counting other edge occurrences in the six incident plaquettes. Haar Jacobian is diagonal by edge.

For completeness the local covariance bound follows from the finite-dimensional weighted Neumann argument. On the rectangular product box let L=-Delta+grad V dot grad, with normalized density exp(-V), solve L u=G-E G with Neumann boundary and mean zero. For smooth tests and smooth positive density on this finite box the weak solution exists by the ordinary Poincare inequality (density bounded above/below on the finite box); use the differentiated weak equation or smooth Neumann solutions by approximation. Gradient v=grad u satisfies (L on components+D^2 V)v=grad G. Integration by parts on each flat face has zero boundary term: normal component of v vanishes, normal derivative of tangential components vanishes. The box edges have surface measure zero. This is the standard Neumann gradient covariance argument; only the constant coefficient coordinate weights used below are needed. In particular
  <v,(L+D^2 V)v> >= lambda ||v||_2^2.
Let d(e,Y) be graph distance among free edges joined by a common plaquette to the gradient support of G. Use positive edge weights T_e=exp(alpha d(e,Y)) on connected components meeting Y (others have zero response by coercivity). L commutes with T since T is constant in chart coordinates, and T preserves the componentwise boundary conditions. The off-diagonal difference T Hess V T^-1 - Hess V has row/column norm sums <=18 beta (exp(alpha)-1); use Schur and alpha=log(1+1/(55296 N)) to make its norm <=lambda/2. Then
  ||T grad u||_2 <= (2/lambda)||grad G||_2.
Since Cov(F,G)=<grad F,grad u>, for gradient support X,
  |Cov_good,W(F,G)| <= (2/lambda) exp(-alpha d(X,Y)) ||grad F||_2 ||grad G||_2.
This is an actual quantitative good-fibre covariance bound for the original Wilson density restricted to the specified box at fixed small-curvature W, including its actual local Haar Jacobian. It is not a claim about the unrestricted conditional fibre, or about the covariance of functions of W. The box restriction is explicit. Extension to arbitrary measurable good domains, rough coarse backgrounds, or repeated RG requires new source arguments; no use of this bound as if those were already established.

A-side response: for two such chart potentials V0,V1 on the same box, if both obey the displayed Hessian/row bounds, their convex interpolant does too. For a differentiable bounded mark F, d/dt E_t F = -Cov_t(F,V1-V0). If the difference is a sum of local terms D_j, the proved estimate gives
  |E_1 F-E_0 F| <= (2/lambda) sum_j exp(-alpha d(X,supp D_j)) sup_t ||grad F||_(2,t) sup_t ||grad D_j||_(2,t).
This is a concrete localized response estimate for the actual same-chart interpolation, not a claim that the bare coarse law and exact fine effective law have the needed local difference decomposition or summable derivatives. For varying marks include their explicit transport derivative.

## 5. Reverse-solve remaining A/B and terminal frontier

Use actual W1 law of total covariance, not a new receiver:
  Cov(F,G)=E_W Cov(F,G|W)+Cov_W(E[F|W],E[G|W]).
The present estimate addresses constrained good-fibre fluctuations in the FIRST term only. For a recursively transported root test F(BU), the first term vanishes identically: all dependence lies in the second term! Thus no amount of constrained Hessian improvement can by itself prove light101 nonconstant refinement or the physical gap. Gauge fixing and blocking do not eliminate physical coarse modes. At flat background the unrestricted transverse plane wave h_i(x)=v_i sin(2pi x_j/L), i!=j, is divergence-free, orthogonal to exact gradients, and its curl-energy/norm ratio is 4 sin^2(pi/L)->0. The full unconstrained classical Wilson Hessian therefore cannot yield a volume-independent gap by local curvature smallness alone. This is a linearized negative control, not a disproof of quantum mass gap.

The remaining analytic source cut:
* A: compare actual effective K and W_b after integrating all constrained fluctuations, retain relevant/marginal coupling and observable renormalization, then derive localized response/tail from actual relative source derivatives. The good-fibre estimate may supply part of the marked integration estimates, not the necessary RG subtraction. Need estimates on the unrestricted conditional complement including local exceptional terms, not only long bad paths.
* B: iterate actual same-source conditional covariance and derivative transport including coarse-background exceptional contributions. Control the surviving coarse law at a fixed physical terminal scale (actual positive uniform mixing/coercivity, including proof of crossover validity or a different nonperturbative route). Need control on how local gradients propagate through the actual effective action. The existing finite good/bad telescope and real selected limit do the bookkeeping. Good-fibre covariance alone does not control the terminal term.
* A/B: physical scale, UV/IR path, all-sector local support and operator renormalization must be justified. Existing BalabanClayT3PhysicalUniformFluctuationCoercivityExact assumes the actual constrained Hessian and even an inverse identity on all fluctuations (check domain); BalabanClayT3LiteralCommonRadiusWitnessExact assumes physical off-diagonal decay. The present concrete restricted construction is a candidate replacement for that portion, not an inhabited whole legacy record. Existing BalabanC2SmallLargeAllScaleExact assumes one-step coercivity transport; BalabanFiniteRGGoodBadResidualEnvelopeExact is a conditional telescope. The earlier SZZ active-window overlap, actual Hessian running remainder and beta enclosure are still open in inspected sources. No mathematical inference from small-scale Hessian to same-H physical mass gap.
* Terminal: selected limits, full OS reconstruction, actual dense physical spectrum, nontriviality, and all compact-simple groups remain, as in existing roadmap. The source proof here is for SU(N) with a normalized unitary faithful representation; the sparse exceptional estimate used is the existing SU(2) result. Do not infer all-group physical coverage.

## 6. Acceptance boundary

Exact local Python regression scripts/check_ym_dyadic_path_contraction.py (be8e14e806a7839ae9d5e3048008c6b59907fbdd), executed in the local container: M=2 4097 checks, M=3 20737, M=4 65537; 90371 total PASS; maximum row 6 and column 8 at each size. It checks signed path boundaries and native periodic incidence, not continuous Haar, the analytic derivative proof or kernel. The safe Agda stencil certificate 8926fb41e92b2eeb7275a12eda222e817cc45a75 is source-written pending actual kernel execution. Ordinary analytic proof above is not Agda formalized; use actual authorized verification and avoid promoting any remaining theorem. No CI, no new postulates, no Clay promotion.
