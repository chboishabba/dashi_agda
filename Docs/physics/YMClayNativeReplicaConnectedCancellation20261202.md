# Native two-replica connected cancellation and mixed-path source cut

2026-12-02. Continues f4d8e364930f7f0f6701c6a42062fba8a3c6cbd2, PR #1557. Ordinary mathematical construction, not kernel-checked. Retain actual native constrained Wilson Haar fibre and original joint fine/coarse source. No new axiom, no Clay promotion.

## 1. Exact positive replica expansion on the original source

At fixed W use the free root-tree product Haar chart of the buffered collar note. For each finite-range plaquette interaction e write its positive Boltzmann weight as h_e(u_e)=exp(-beta s_e(u_e;W)). The original fibre density is product_e h_e divided by Z. Fixed W and fixed exterior are permitted; exterior coordinates are not swapped. A pair (u,v) has density product_e w_e / Z^2, w_e=h_e(u_e)h_e(v_e). For each e let m_e be the minimum of w_e over all independent swaps of the two replica coordinates at sites of e (finite minimum; continuous positive factors). Then m_e is invariant under any such swap. Set r_e=w_e-m_e>=0. Expand product_e(m_e+r_e) as sum over active edge sets A of product_{e in A}r_e product_{e not in A}m_e. This defines a positive augmented probability law on (u,v,A), with original independent replica marginal. Conditional on (u,v), activations are independent Bernoulli with p_e=1-m_e/w_e. No independence under the unconditional law is claimed.

Let X,Y be the supports of bounded real marks F,G at fixed W. The identity 2 Cov(F,G)=E[(F(u)-F(v))(G(u)-G(v))] follows by independent replica marginalization. For every active set with no hypergraph component intersecting both X and Y, swap u_i,v_i for every i in the union of active components meeting X, including isolated X sites. This is a product-Haar preserving involution. Each inactive factor is invariant by construction; each active factor is invariant because its entire support is either swapped or unswapped (w_e is invariant under a full swap, hence so is r_e). The difference for F reverses and G is unchanged. Thus the signed contribution of this A vanishes exactly. This yields the exact identity with the indicator of X connected to Y inserted in the replica expectation and

  |Cov(F,G)| <= (osc F)(osc G)/2 * P_rep(X connected to Y).

For overlapping supports the bound remains valid with connection of length zero. No choice of an orientation, gauge slice or truncated good measure is introduced beyond the already native product Haar chart. This proves connected cancellation for this specific positive expansion, not for an unspecified defect expansion.

The same construction applies to any positive finite-volume product-reference Gibbs factorization, including effective nonlocal interactions when a genuine factorization is supplied. It can also be applied directly to the original unconstrained fine Wilson action with local coarse marks pulled back through the native coarse map. That latter representation retains original joint law but does not inherit fixed-W chart coercivity.

## 2. Actual local activation oscillation

Write Delta_e=max_{local swaps} log w_e - min_{local swaps} log w_e. Pointwise p_e <= 1-exp(-Delta_e) <= min(1,Delta_e). In the common fixed small coordinate box at a given W, let delta_i be the chart coordinate difference of u_i and v_i. Uniform mixed second derivative bounds on a raw Wilson plaquette term imply

  Delta_e <= C beta sum_{i<j in e} ||delta_i|| ||delta_j||.

Proof: compare orientations by changing one site's swap at a time. Its log-weight difference is a rectangular mixed difference of s_e between the two site values and the two complementary site vectors. Integrate the mixed derivative over the site and complementary line segments in the common Cartesian box. Sum over changed sites, absorbing double counts into C. No first derivative or self-only term survives the rectangular difference. This is source-local; the actual mixed derivatives and finite plaquette incidence belong to the existing Wilson chart. Outside the box use p_e<=1.

CAUTION: at the ordinary Gaussian scaling ||delta||~beta^-1/2, the right side is O(1), not o(1). Rare bad links do not imply subcritical active edges. Even a configuration pair entirely in the good chart can have active interactions. The prior convex covariance theorem is an integrated signed bound, not a bound on this positive connectivity probability. Do not silently insert it as an activation estimate.

## 3. Correlated distinct-site mixed-path compiler

On any graph of degree D, suppose distinct marked bad roots have P(all roots in S bad)<=p^|S|. For a deterministic simple path with n distinct charged roots and nonnegative constants a,b,

  E product_i(a+b 1_bad(i)) <= (a+b p)^n.

Proof: expand over subsets, apply the sparse joint bound, and use the binomial theorem. No independence required. Consequently if an actual connection comparison is bounded by a sum of such simple path products starting in X, its tail at distance d is <= |X| (D(a+b p))^d/(1-D(a+b p)) whenever D(a+b p)<1. Path length/root convention may change a fixed prefactor. The prior mixed bad-root estimate supplies p=(L_R q_c+q_l)^(1/(4R+1)^4) when the base is at most one; the same sparse law for the union of bad roots in two replicas costs at most 2p by summing assignments to replicas. For that union bound independence of fixed-W replicas can be used with fixed-W sparse estimates; for shared random W it must instead be proved by the joint coarse-witness/disjoint fine-collar conditioning argument, counting each rough coarse witness once. Do not multiply unconditional shared-W sparse laws. For the conditional annealed version the two fine fibres are independent given W; choosing a coarse-rough or fine-bad witness per packed root yields base L_R q_c+2q_l.

This compiler requires distinct charged roots (or a proved loop-erasure/resummation). Repeated visits to a bad root do not pay p again. For nonlocal interactions after repeated blocking, the degree/path count must be replaced by an actual summable range-weighted majorant. The existing BalabanFiniteWeightedInfluencePowerExact and BalabanWeightedDysonQuasiLocalSeriesExact on master consume an actual weighted row majorant, not the unproved comparison.

The controlling next source lemma is either (i) prove subcritical actual activation connectivity at a suitable block scale, or (ii) integrate good-chart interactions before taking absolute values and derive a loop-resummed mixed good/bad path domination with D(a+b p)<1. Do not assume (i) follows from (ii), or from one-point tails. The second route is preferred because the native good-chart Neumann resolvent is already source-owned and the bare replica graph may overcount good correlations.

## 4. Consequences and repeated action max-cut

If the comparison supplies C exp(-c d) uniformly in volume for actual connected scores, combine with the existing pointwise R_beta<=C/beta and local classical/quantum Hessians to get R_beta<=C min(beta^-1,beta^2 exp(-c' d)). Summing shells after L=ceil((8/c')log beta) gives, for any fixed q>=0,

  sup_x sum_y (1+d)^q |R_beta(x,y)|
    <= C_q [beta^-1 (1+log beta)^(4+q) + beta^-2],

uniformly in all periodic volumes, on the globally smooth W domain of the quantum expansion. For any fixed 0<mu<c'/3, splitting instead at L=ceil(3 log beta/c') gives an exponentially weighted row tending to zero: near part O(beta^(-1+3mu/c') (1+log beta)^4), far part O(beta^(-1+3mu/c') (1+log beta)^3) by summing the geometric-exponential tail. This consequence is conditional on actual connectivity localization. Averaged rough-W connected score localization is not the rough-W saddle/quantum remainder.

Repeated action: use the exact same source measure at successive pushforwards, not a replacement bare Wilson action. Need a range-weighted interaction decomposition with derivative/oscillation budgets, stability of good-chart coercivity and uniform conditional bad-buffer estimates in the generated class, then actual connected comparison in that class. No such invariant class is constructed by the replica identity. The infinite-volume quantum marginal sign, physical trajectory calibration, A summable refinement, B surviving coarse-law decay, H2/H3/C/H5/H6 and same-H OS remain open. Total covariance separates conditional fibre and coarse-law terms; neither implies the other.

## 5. Verification

Independent local exact finite regression: scripts/check_ym_replica_connectivity_20261202.py. 280 exact rational normalization, covariance, disconnected-mask cancellation and connectivity assertions over binary pair/hyperedge Gibbs fixtures; 48 exact mixed-path envelope and common-latent negative-control assertions; total 328 PASS. These fixtures test finite algebra only, not continuous SU2 Haar or physical subcriticality. Agda executable not available in this environment; ordinary math source written, kernel acceptance and independent analytic review pending. No CI. Both Clay flags false.
