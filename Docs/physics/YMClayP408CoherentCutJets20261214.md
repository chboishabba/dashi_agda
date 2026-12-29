# TG133 — coherent cut directions and signed prefix variation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 5f07ff44a. Reuse [TG68 BC5](YMClayP408RetainedBridgeAmplification20261210.md), [TG130 CH2 and CH6](YMClayP408CutHeat20261214.md), [TG131 SP7](YMClayP408CutPressure20261214.md) and [TG132 HJ1–9](YMClayP408CutHeatJets20261214.md). Wilson DOI 10.1103/PhysRevD.10.2445. Markov polynomial inequality as in TG132. For comparison with independent quadratic forms see Rudelson–Vershynin [arXiv:1306.2872](https://arxiv.org/abs/1306.2872). No independence of the Wilson scores or simultaneous diagonalization is assumed. Preserve JMD and reviewer provenance.

## CJ1. The full matrix bound

Keep the finite original periodic measure W and a centered interior mark F with cap M as in HJ1. Write B=1+beta. Fix a subset I of cut links. First retain any observation R of other cut links, including exact coordinates or their heat observations. Work conditionally on R, with m_0=E[F|R]. Frame each infinitesimal left multiplication on I by any orthogonal change of Lie algebra basis measurable in R. For example retain the observed links of a spanning tree on each cut and transport generators from its root to each chord tail along the observed tree. The simultaneous gauge change is then only a common root rotation per tree. Use whole colour multiplets for invariant projections. The frame is fixed when varying I. A frame depending on the differentiated coordinates is excluded.

Index these real directions by a=(link,colour), write D_a for their derivatives and put

    L_Q = sum_(a,b) Q_ab D_a D_b,      Q real symmetric positive semidefinite.

This sum of squares generates common Brownian rotations of the chosen directions (diagonalize Q and use invariant vector fields). It is self-adjoint on Haar with the heat semigroup given by the corresponding compact group diffusion. Equivalently use independent Brownian drivers along a square root of 2Q in Stratonovich form. Haar invariance follows pathwise by group translations, and symmetry by inversion of the independent symmetric small increments in reversed order. The finite-order identities below hold also for singular Q by positive definite approximation, or directly by the generator formula on smooth functions. No physical transfer or Wilson time parameter is changed.

Let j,r>=1. Before marginalizing the histories, including on each such retained fibre, we have

    ||(L_Q^j W)/W||_(2r) <= [C (B+j)^2 (2rj)^2 ||Q||_HS]^j.       (CJ1)

This is the Hilbert–Schmidt norm of the whole matrix, not a sum of entrywise costs. Here and below constants depend on the fixed group, metric, representation and incidence bound.

Proof. Expand the moment into m=2rj ordered matrix factors, each with two labelled derivative slots. Connect slots on the same link or on links of a common face. A component touched by only one matrix factor kills the integral, even if that component consists of BOTH slots of the factor. In fact all touched link sets of different components have disjoint incident face sets. In each differentiated copy of W divided by W, separate the exponentials of these disjoint face sets, preserving derivative order within each. The one-factor component belongs to just one copy. Its normalized derivative times W integrates to zero over its links by the outer Haar derivative. Other factors are constant in those links. This includes a repeated derivative on one link. Conditional sampling of R cannot affect the calculation. Cancellations are performed before taking absolute values.

The derivative factors are bounded by [C(B+j)^2]^m by the ordered log derivative argument of HJ1. To sum the remaining coefficients, encode a rooted spanning tree of each slot component by parent pointers and a bounded number of choices per arrow. The adjacency relation on direction labels is a union of a bounded number of partial injections: colour the bipartite graph of allowed parent/child pairs greedily by edges, using at most twice its maximum degree. This works also for links restricted to I and includes colour changes. Thus for each code every slot label is an injective partial function of its component root label. There are at most [C m]^(2m) codes.

Regard each |Q_ab| as a function of its one or two root labels. Its counting L² norm is <=||Q||_HS by the injections, also when both slots use the same root. Every root occurs in at least two DISTINCT factors. Sum one root at a time, applying Cauchy to two factors and bounding any others by their L² norms in that variable. The resulting functions of remaining roots keep their other incidences formally even if constant. Iteration gives at most ||Q||_HS^m per code. Dropping the remaining graph restrictions only increases this nonnegative sum. Taking the 2r-th root proves CJ1. In particular a dense rank-one coherent perturbation of unit strength costs one regardless of support.

## CJ2. All suffixes on a common fibre

Observe I first after arbitrary fixed product heat, then append any fixed ordered batches of remaining cut observations. Let Y_i denote I and the first i appended batches and m_i^+ the prediction of F-m_0 given R,Y_i (index zero now includes I). Denote its conditional squared norm by N_i. Apply extra heat exp(u L_Q) only to I at every prefix. The product heat commutes with all invariant derivatives by centrality. For each prefix the density and numerator derivatives divided by its density are the posterior averages of (L_Q^j W)/W and its product with F-m_0. Indeed R and all later observations are held fixed as functions of the other raw links. As in HJ2, on conditioning one may disintegrate the other coordinates first and use only the smooth positive Haar density in I. The added semigroup commutes with its generator. This proves the derivative bounds uniformly at all u>=0.

Write G_i=E[(D m_i^+)(D m_i^+)^T|R] at u=0, with derivatives in the observed I. Haar integration by parts gives N_i'(0)=-2 tr(Q G_i). By the quotient expansion of HJ3 and CJ1,

    |N_i^(j)(u)|/j! <= 4 M² [C (B+j)^2 (j+2)^3 ||Q||_HS]^j.     (CJ2)

Indeed a derivative of order l<=j divided by l! uses r=j+2, costing [C(B+j)^2 (j+2)^2 l ||Q||_HS]^l by l!>=(l/e)^l. The two marked slots cost 4M² and the number of ordered compositions is exponential only.

Put G_(-1)=0, N_(-1)=0 and let b count all prefixes including zero. For any coefficients |c_i|<=1 fixed conditionally on R, form the scalar function

    H(u)=sum_i c_i (N_i(u)-N_(i-1)(u)).

At each u the increments are nonnegative and telescope because the heat experiment is shared across the prefixes. Thus |H(u)|<=N_last(u)<=N_last(0). Only the raw Taylor error incurs the prefix count. Taking order k>=2 on [0,1/(2 C (B+k)^2 (k+2)^3 ||Q||_HS)] and using Markov's inequality as in HJ3 proves

    ||sum_i c_i (G_i-G_(i-1))||_HS <=
       C (B+k)^2 k^5 [N_last(0)+8 b 2^(-k) M²] =: L_R.          (CJ3)

For the dual step test arbitrary symmetric matrices by their positive and negative parts, whose Hilbert–Schmidt norms sum to at most sqrt(2) times the original norm. Zero directions are trivial. The coefficients cannot depend on the extra heat time or the future random observations. They may depend on the conditional matrices at u=0. All estimates hold fibrewise by the explicit disintegration, or first on a countable dense set. No sign choice was differentiated.

## CJ3. The mixed term and what is paid

Let g_i=m_i^+-m_(i-1)^+ for i>=1, s_i the gradient in I of the log conditional density of batch i given the prefix. By CH6 it is the difference of the two posterior means of the original vector of incident Wilson scores. Differentiating conditional centering gives

    G_i-G_(i-1) = A_i - 2 C_i,
    A_i=E[Dg_i (Dg_i)^T | R],
    C_i=sym E[g_i (D m_(i-1)^+) s_i^T | R].                     (CJ4)

Crucially, this uses the whole vector before contraction, keeping different links and colours in both slots. For every fixed symmetric Q,

    sum_(i>=1) |tr(Q (A_i-2 C_i))| <= L_R ||Q||_HS.              (CJ5)

Choose c_0=0 and the signs of the conditional contractions in CJ3. For Q positive, the negative part of tr(Q C_i) therefore sums to at most L_R ||Q||_HS/2. Its positive part can cancel the direct energy and is not separately bounded by this argument. Independent fair signs in CJ3 also give

    sum_(i>=0) ||G_i-G_(i-1)||_HS² <= L_R².                      (CJ6)

Thus arbitrary tests changing with i are paid against their joint square-sum norm. In particular the adverse spectral parts of C_i have squared Hilbert–Schmidt norms summing to at most L_R²/4, by testing each negative eigenspace with its normalized negative part in CJ4. No assertion of a Loewner absolute-value inequality is needed.

For the BC5 bracket use the same R, frames, Q and batches. One can apply CJ3 to the signed combination before dualizing: its supremum on the Taylor interval is bounded by N_last,U(0)+delta N_last,V(0), and its remainder uses M_U²+delta M_V². This bounds the total absolute prefix variation of the signed response against one Q. Comparing just the two adverse mixed parts independently would be insufficient because the V slot is subtracted.

## CJ4. Remove low-rank directions from the actual BC5 integral

At every point t of the original equal-time observation path, the final predictor is the CH6 predictor. For the following application take R to be all observations outside I. Its conditional centering has zero derivative in I. CJ3 with only I left to reveal controls the Gram of the final predictor conditionally on R. The averaged N_last(0) is at most the original N(t) by total variance. For a positive contraction P on the directions of I, of rank <=r, chosen using only R and t,

    E |P^(1/2) D_I f_t|² <=
        C sqrt(r) (B+k)^2 k^5 [N(t)+8 2^(-k) M²].              (CJ7)

This follows by testing against P fibrewise, not by asserting that the largest eigenvectors are deterministic. In particular the estimate holds even for the leading conditional eigenspace. There is no projection cost for the complement's likelihood.

Here is a simultaneous choice covering every link. On each spatial torus choose two edge-disjoint spanning trees T_1,T_2. For existence use Nash-Williams [DOI 10.1112/jlms/s1-36.1.445](https://doi.org/10.1112/jlms/s1-36.1.445). Every proper nonempty vertex subset has at least six boundary edges. Indeed each axis with a mixed coordinate line gives at least two; if an axis has none, the set is invariant along it, so every mixed line on another axis replicates across that entire side. Summing boundaries over a partition into l>=2 parts gives at least 3l crossing edges, enough for two trees. Use I_1=all except T_1 and I_2=T_1, with frames from T_1 and T_2 respectively. Apply CJ7 twice, using all complementary observations each time. Although the frames are random and different, the original squared norm is the exact sum of the two unprojected squares.

For example, in each transported mask project onto the span of restrictions of any r_0 spatial Fourier waves, with their real and imaginary parts, all spatial orientations and colours separately on each slice. This has rank <=12 dim(G) r_0 per mask, regardless of dependencies on restriction. Orthogonalize on the actual mask. It is a projection of the transported derivatives, with no claim of identification with the physical momentum of the marked state. Alternatively any complete nontrivial 369 character multiplets of an actual unitary action on the retained frame coordinates can be selected under the same rank budget. No commutation with the Wilson transfer is used.

Set k=ceil(log²(1/a)), r>=1 a common rank cap per mask, and t_r=1/(sqrt(r) k^8). Integrating CJ7 on [0,t_r] costs O(1/k) times the initial norm plus a superpolynomial absolute error on the inherited calendar. Consequently on [t_low,min(t_r,t_high)] in [HJ6](YMClayP408CutHeatJets20261214.md) one may replace both gradient vectors by their orthogonal complements to these same chosen subspaces at cost o(D_j) in the signed integral. This uses orthogonal projections, the two disjoint masks and E_j=O(D_j). The bound is useful for r much smaller than n/k^4. It is a deduction on the diagonal observation path, without adding a second physical heat process.

## CJ5. A necessary distribution of the first-contrast energy

In fact write G_(i,V)(R,t) for the final conditional colour Gram on mask i. CJ3 gives an upper bound L_i(R,t) on its Hilbert–Schmidt norm with b=1. For an interval [0,s], put

    L = sum_i int_0^s E L_i dt,
    J = sum_i int_0^s E tr G_(i,V) dt = (D_j - N_V(s))/2.

If J>0, the sum of the leading r eigenvalues in each fibre contributes at most sqrt(r) L to J. More sharply, for threshold h>0 the total trace from eigenvalues exceeding h L_i is <= L/h by summing squares. Thus if J>=gamma D_j for fixed gamma>0, then on this interval at least half of J comes from eigenvalues <=(2L/J) L_i, and a uniform rank cap below (J/(2L))² cannot carry half the loss (here the rank cap is uniform per fibre). Since L<=C s k^7 (D_j+superpolynomial error), a loss of fixed relative size by s=k^(-8) needs at least order k² directions to account for half of it. If the loss occurs later this inference is unavailable. This is a constraint on the denominator itself, independent of any desired lower bound for U.

A remaining obstruction is explicit. A matrix increment can vanish with A_i=2 C_i large. For example the scalar derivative update d -> d+z with z=-2d preserves its square and has z²=-2dz. This is an algebraic check only. CJ5 controls the net combination, not those separate positive terms. Neither the conditional rank bound nor a rotated family of projections excludes a diffuse denominator response. The next calculation is to estimate the common complement contribution to the U,V difference by Haar differentiation of the temporal neighbours in CH6, preserving the two cut incidences and the spatial term at nonzero observation time. BC5 and B2/L5 remain open. A0.1 source applicability, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Finite checks](../../scripts/check_ym_coherent_cut_jets.py) and [scalar source](../../Artifacts/ym-terminal-frontier/ScalarScoreTimeBudget.lean). No kernel or independent acceptance claim.

## CJ6. Evaluate the temporal-neighbour correction on the original measure

Use defining SU(2), unit quaternion metric. Fix deterministic raw left generators v_e on the three outgoing directions at every site of a chosen cut. On each side take m steps in a blank pad, with zero extension at distance m. Use disjoint collars for the two cuts. Let v_r be deterministic arrays at each signed time r, v_0=v, v_(±m)=0. Transport each generator down its own temporal line by conjugation to the frame at r. The resulting spatial vector field D has no temporal component. All its coefficients depend only on temporal links, hence its divergence against product Haar vanishes. Let Z=D log W.

For any noisy observation of the cuts, the difference between Z and the original cut contraction v dot T has zero conditional expectation, also after multiplication by the interior F. Indeed its terms differentiate only the unobserved spatial links in the blank collars. Haar integration there hits neither the mark nor the observation. Consequently

    v dot grad f_t = Cov(F,Z | Y),   E[Z|Y] = E[v dot T|Y].       (CJ8)

This is valid for partial observations containing the differentiated links. The repeated half contributions have the same signs as in CH6. There is no need to delete the spatial force at positive noise.

Write c_(ij) for the original mean normalized trace on an ij face and c_(0i) for the temporal counterpart. The exact unconditional squared score cost is

    E Z² / beta =
      sum_(r=-m)^(m-1) sum_(x,i) c_(0i) |v_(r+1,x,i)-v_(r,x,i)|²
      + sum_(|r|<m) sum_x sum_(i<j) c_(ij)
        [|v_(r,x,i)-v_(r,x,j)|² + |v_(r,x+j,i)|² + |v_(r,x+i,j)|²]. (CJ9)

To prove this, integrate the divergence of W Z D, giving E Z² = -E D² log W. A temporal face sees only its parallel spatial pair. After temporal alignment the differentiated trace is that of exp(s u) P exp(-s w). A spatial face based at x has this same form for its two outgoing insertions, and two further single-edge terms at distinct tails. Independent Haar gauge rotation at each cut tail kills every Hessian cross term with distinct tails: temporal transport takes the simultaneous rotation back to that tail, and the adjoint mean is zero. For two insertions at the same tail the simultaneous rotation averages P to its real part. Thus the negative second derivative of the normalized trace contributes Re(P)|u-w|² by the quaternion product rule. For a single insertion it is Re(P)|u|². Summing gives CJ9. This averaging is valid for deterministic raw arrays. A frame chosen from the observations must not be frozen in this expectation.

On a spatially cubic periodic lattice let c_s,c_t denote the spatial and temporal means, positive at large beta by the original moment bound. At each tail the spatial matrix is c_s (5 I - 11^T) on the three directions, with eigenvalues 2 c_s and 5 c_s. The off-diagonal survives. For each eigenvalue d the optimal collar cost coefficient for the cut datum is exactly

    d + 2 b_m,    b_1=c_t,    b_(l+1)=c_t (d+b_l)/(c_t+d+b_l).   (CJ10)

Minimize c_t|v-w|²+(d+b_l)|w|² over the next value w. This proves the recursion with a deterministic linear minimizer. The sequence decreases to (sqrt(d²+4 c_t d)-d)/2 by the fixed-point equation. Relative to the one-step coefficient d+2 c_t this gives a strict reduction for m>=2. For example as the means tend to one, the common-outgoing direction has limiting cost sqrt(12) instead of 4. The other direction has sqrt(45) instead of 7.

Because the optimized extension is linear in v, CJ8–10 give a simultaneous quadratic bound on the posterior score martingale. For a prefix already containing these differentiated coordinates and any subsequent reveals, the sum of the unconditional matrices E[s_i s_i^T] is bounded above by beta times the CJ10 matrix minus the initial posterior score second moment. This follows by telescoping the matrix martingale of conditional means of the optimized Z in each basis direction. The same matrix bound holds for the expected final conditional covariance of the optimized scores after subtracting the final posterior mean square. Neither bound can be multiplied by an observation-dependent gradient inside the expectation. The remaining calculation is the weighted Hessian integration by parts with the predictable gradient left inside, including derivatives of that gradient. This is the obstacle to using the strict reduction as a signed relative BC5 estimate.

## CJ7. Keep the predictable gradient inside the identity

There is an exact weighted version with a different cost. Denote a prefix by R' and by p its density. For the differentiated links already observed, realize Y=X Z_noise by independent right heat increments. Fix the noise during spatial differentiations. Let v(Y) be a smooth field in those observed directions, depending only on the prefix. Use a fixed linear extension as above, with v now substituted at the cut. Let Z_a be the raw score for the extension of basis vector a and H_ab the symmetric second log-weight variation with coefficients held fixed. Differentiating the full product W along these constant extensions and testing against functions of R' moves just the cut derivatives onto the test. The other variations integrate out. Repeating twice is legitimate since the temporal transport coefficients have zero spatial derivative. Thus in invariant components

    E[Z|R']=grad log p,    Cov(Z|R')=Hess log p - E[H|R'].         (CJ11)

Symmetrization removes the skew connection term for a bi-invariant metric. Here Hess is restricted to the differentiated links. Testing CJ11 with v=grad m for the previous predictor and applying integrated weighted Bochner on these same links gives

    E Var(v dot Z | R') =
      E[||Hess m||² + Ric(v,v) - H(v,v)] - E[(Delta_p m)²],      (CJ12)

where Delta_p m = Delta m + grad log p dot grad m. This is the periodic noisy-cut counterpart of [TG106 PF2](YMClayP408PerronFlux20261213.md). In detail, integrate the Bochner identity for Delta_p applied to |grad m|²/2 against p, holding the other prefix variables fixed. The gradient-of-Laplacian pairing integrates to minus the square of Delta_p m. The next score increment tested against v has squared expectation bounded by the left side by conditional Jensen. In particular

    |E[g_i v dot s_i]|² <= E[g_i²] E Var(v dot Z | R').

One can use an extension with a deterministic pointwise bound here. For a general quaternion P the commutator need not vanish, so the safe bound for two moving insertions is (|u|+|w|)². Taking only the zero-extension cut gives |H(v,v)|<=18 beta |v|² by four spatial faces per link, at most four moved links per spatial face and two temporal incidences. Ric=2 in this convention. CJ12 therefore bounds the vector score interaction by a prefix Hessian cost plus (2+18 beta) times the prefix gradient energy, retaining the negative squared divergence. No factor for the number of earlier links enters the coefficient. The deterministic means c_s,c_t in CJ9 cannot be substituted here. The next target is the sum of these Hessian-minus-divergence costs with the innovation weights in the signed U,V pairing.
