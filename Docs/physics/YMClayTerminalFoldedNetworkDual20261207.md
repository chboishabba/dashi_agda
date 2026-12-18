# P.39 — full folded-cell energy-dual localization on the logarithmic physical calendar

7 December 2026. Johl Brown / DASHI; original Wilson/Balaban, classical Haar orthogonality, discrete heat kernels, path comparison and polynomial localization credited separately; separate JMD/meta-introspector and reviewed donor provenance retained. Entry #1557 f7dde89168548a5ecceb5527161512125350f146; #1536 4a6e4cca, #1444 9e51dfa5, #1567 02411d66, #1559 463365c7, #1579 9bc73b53, #1580 07cda3bb, #1582 1cc10fb7, #1551 4a13daf2 metadata checked. Reopened actual P.130, P.25 and P.38 sources; reuse P.140-151 and P.152-156, no change of original law or active score carrier. The user-supplied P.38 proof corresponds to the entry commit.

Scope: fixed compact connected simple G and its original faithful representation, literal endpoint separator with nonaliased periods >=3, admitted original all-set sparse-action moment with uniform J_m and theta>0 as in P.16/§9/P.131. In addition the maximum number n_max of open sites per cell axis satisfies log(max(2,n_max)) <= C_cal beta for large beta, with a fixed finite C_cal. This is the size bound appropriate to fixed physical-size cells and a positive logarithmic inverse-coupling calendar; explicitly retain it when attaching to the actual selected clock. Constants may depend on G, J_m, theta, C_cal. Arbitrarily growing total volume is allowed because events are tested cellwise for each local source, not simultaneously over all cells. No assertion for super-exponentially growing cells, arbitrary calendars, or arbitrary state-dependent sources. Ordinary proofs below are source-written, independent analytical and formal kernel review pending.

## P.157 — all-row weak Haar floor on the active folded graph

At fixed retained q take the actual active pinned score F_v of P.148/P.152. In a plaquette touching an active crossing the open vertices are one vertex or two adjacent vertices (coordinate-wise product of open intervals). Its eliminated support consists of its two crossing edges, plus the open-to-open edge if there are two open vertices. Every such support has >=2 distinct original links. Two distinct elementary plaquettes on nonaliased periods cannot share two distinct links: two adjacent perpendicular legs uniquely determine the elementary square, and two opposite parallel legs uniquely determine its square (period >=3). Consequently the eliminated supports of active plaquettes are all distinct. This statement is about the original positive link coordinates, regardless of orientation used in the trace.

The actual first score is F_v=-sqrt(beta) sum_p Re tr_rho((D_p v)P_p), including both seam endpoints and upper anchors. Each summand is Haar-pure in its eliminated support as in P.129; averaging over any one of its eliminated variables makes it zero (the derivative of any invariant representation summand is zero). Thus different active plaquette summands are orthogonal under product Haar. At fixed q, product Haar makes P_p Haar by integrating any one eliminated edge. Put H(d)=integral_G (Re tr_rho(d U))^2 dHaar(U). This is a positive definite quadratic form on the Lie algebra: if H(d)=0, the continuous function is identically zero by full Haar support, and its derivative at U=exp(t d), t=0, is Re tr_rho(d²)=-||d||_rho², forcing d=0. Finite dimensionality gives H(d)>=c_G||d||². The full Haar Gram of the active score is therefore >=c_G beta sum_p ||D_p v||²=c_G beta v*L v. There are no singleton-staple cancellations on this particular carrier. This does not contradict P.134's counterexample on a different, arbitrary retained set.

Apply the existing P.130 local density/colour comparison to the actual score, with its original normalization:

    A >= c_G beta exp(-912 beta) L / 457.                 (157.1)

Dropping positive seam energies from L leaves the mixed-boundary three-dimensional faces (upper anchors retained) of P.141. The scalar path Poincare bound also holds for covariant differences by orthogonality of transports and telescoping to the upper anchor, so L>=c_G (n_max+1)^(-2) I. Thus A is positive definite on the active block at every finite q, and for a fixed D_cal>456+C_cal, enlarged for constants,

    ||v|| <= C_G exp(D_cal beta) sqrt(v*A v).             (157.2)

This is an intentionally exponentially weak bound. It is NOT a physical floor and will be used only on a distant truncation remainder. Free-tail active coupling remains removed exactly by P.131, and nothing is asserted about a full free-tail inverse.

## P.158 — deep regular faces: clean-plane network with bounded routing congestion

Call a face bulk when each of its three transverse open lengths n_i has n_i-1>=b, where the fixed integer b is chosen below. Its regular vertices have each transverse open coordinate >=2 (P.152). On this rectangular regular subface all internal nearest-neighbour probe differences and all upper anchor rows are the actual unique regular probes of P.152. Choose fixed delta_* small enough for P.152's true-form lower comparison. A row is bad when h_p(q)>delta_*, where h_p is the original conditional mean chord. For any set of k distinct plaquettes, the existing all-set sparse moment and conditional Jensen give

    Pr(all k bad) <= exp[(J_m-theta beta delta_*²/2) k].

Indeed h_p²<=E[c_p²|q], c_p²=2s_p, and conditional exponential Jensen transfers the all-set moment to sum h_p². This uses no independence or factorized law for the retained q.

Partition each regular interval into consecutive blocks of lengths b,...,2b-1 (split m>=b into floor(m/b) intervals, distributing the remainder), take products. In each block count all regular probe rows incident to it, including upper anchors and crossing rows. There are <=C b³ such rows. Pick K with (K+1) theta delta_*²/2 >3 C_cal+1, then b=2K+1. On the good network event each block has <=K bad rows. At most C(n_max+1)^3 blocks in the four faces of one cell. Union over the choices of K+1 rows in one block and over blocks gives, for some c>0,

    Pr(network fails in that cell) <= C_b exp(-c beta).   (158.1)

The constants may be large but fixed; there is no requirement that all rows of an exponentially large cell are good. Do not apply a union bound over unbounded total volume.

In a block and for each of its three axes, choose one perpendicular coordinate plane containing no bad internal edge. Each bad internal edge excludes at most one such plane for that axis; there are >=b>K choices. The three selected planes intersect at a representative point. For two adjacent blocks across axis i their transverse intervals coincide. Among >=b² straight i-directed lines joining their two clean i-perpendicular planes, each bad row in the union (including the interface) excludes at most one line; there are <=2K exclusions. Choose a clean line. Join its two endpoints to the two representatives within the respective clean planes (ordinary Manhattan paths), obtaining a good path of length <=C b. For a block at the upper end of axis i use the same argument to reach an actual upper anchor: >=b² lines, each with its terminal anchor row, <=K excluded, and the plane joins to the representative. Include the terminal edge to zero. Every chosen path stays in its own block or the pair of adjacent blocks. Each original row is used by at most a fixed number of coarse edge/anchor paths since the coarse degree and number of blocks touching an edge are bounded. Path CS and orthogonality of q transports give, writing r_B=||v_rep(B)||,

    E_coarse(r) <= C_b sum_(regular good p) ||D_p v||²
                 <= C_G,b v*A v.                         (158.2)

Here E_coarse is the scalar rectangular mixed-boundary nearest-neighbour form with an upper anchor in every axis. The last inequality is exactly P.152 on the union of selected good probe rows. It uses the original compact conditional law, not independence of the coarse representatives. The inequality of norms | ||v_x||-||v_y|| |<=||v_x-transport v_y|| avoids any path-holonomy assumption.

For the scalar coarse operator M_c, the P.144 three-dimensional heat bound, and contraction, imply for any nonempty set S of coarse sites

    ||1_S M_c^(-1) 1_S|| <= integral_0^infty min(1,C |S| t^(-3/2)) dt
                          <= C' |S|^(2/3).

Proof of the integrand: the norm of the compressed heat kernel is <=1 by contraction and <=C |S| t^(-3/2) by the entrywise bound and row/column sum. Integrate using the actual positive definite finite mixed-boundary operator. Therefore ||1_S r||²<=C |S|^(2/3) E_coarse(r).

For a fine subset Q in bulk regular faces suppose every block meeting Q has all its internal probe rows good. From any fine point of Q to its representative use a path of length <=C b inside the block. Square and sum, paying at most (2b)^3 points per block; (158.2) and P.152 give

    ||1_Q v||² <= C_G,b (1+#blocks(Q))^(2/3) v*A v.       (158.3)

If Q lies in a folded graph ball of radius r about a bounded local stencil, #blocks(Q)<=C(r+1)^3: each of the at most four faces is a three-dimensional rectangular lattice, and a folded step changes the original tail position by at most two lattice steps (including a seam). Periodic wrapping can only reduce the count, or split into a bounded number of coordinate boxes. So ||1_Q v||<=C(r+1) sqrt(v*A v). This works deep in the face, not merely within r steps of an upper anchor. The threshold delta_* for the cell-wide network is FIXED; the smaller shrinking threshold used in the local comparison below is separate.

## P.159 — seam and thin-face extension in the true energy dual

Partition the active graph into bulk regular vertices Rg from P.158 and all other vertices I. Every I vertex has a same-face path of length <=d_b=max(3,b) to Rg or an actual upper anchor: on a bulk face increment each of its transverse lower-first coordinates from 1 to 2; on a nonbulk face choose a short transverse interval n_i<=b and follow it to its upper anchor. Paths remain in I until hitting Rg or an anchor; if they meet Rg earlier stop. On any principal subset Q of I, extend vectors by zero outside Q and stop paths at the first exit from Q. Each path lies within d_b of its start; bounded original degree and fixed d_b bound congestion by a finite C_b. Telescoping and vector CS, including the actual anchor edges, give

    L_Q >= c_b I.                                        (159.1)

This is a principal comparison on an irregular strip, not a lower comparison of the full L or A independent of depth. It handles seams and even faces with no regular vertices; it does not require unique seam probes. Choose delta=beta^-1/4; for large beta C_G delta<c_b/2. On any Q whose incident plaquette mean chords are <=delta, the exact P.148 stencil bound implies ||A_Q-L_Q||<=C_G delta, hence A_Q>=c_b/2 I. Write M>=24 and any uniform upper bound required for A. The positive Neumann series for the inverse,

    A_Q^-1=M^-1 sum_(j>=0) (I-A_Q/M)^j,

converges in operator norm and has finite-range powers. For subsets X,Y of Q separated by graph distance s, it gives

    ||1_X A_Q^-1 1_Y|| <= (2/c_b)(1-c_b/(2M))^s
                         <= C_b exp(-c'_b s).            (159.2)

No entrywise positivity or scalar domination of the true matrix is assumed.

Fix a bounded original source stencil in one cell, let B_r denote its graph r-neighbourhood, r>=1, and take T=ceil(C_T beta) with C_T so large that c'_b T >= (D_cal+2) beta. On the local good event require h_p<=delta for every row incident to B_(r+T+C b+4), where C b covers the diameters of the bulk blocks meeting this ball. At most C_G,b(r+T+1)^4 original rows are tested; the sparse moment with the shrinking threshold gives failure probability <=C(r+T+1)^4 exp(J_m-theta sqrt(beta)/2). Intersect with the cellwise good network event (158.1). Then for every bulk regular subset in B_(r+s+2), 0<=s<=T, P.158 supplies a relative norm bound C(r+s+1) sqrt(E), E=v*A v.

Set Q=I intersect B_(r+T), X=I intersect B_r. If X is empty no extension is needed. The exact principal equation is

    A_Q v_Q = (Av)_Q - A_(Q,Rg) v_Rg - A_(Q,I minus Q) v_(I minus Q).

The first term has norm <=sqrt(M E) because A is PSD and bounded. For the regular forcing term split its output support in Q into shells by integer distance to B_r. On shell s its norm is <=M times the norm of regular v on the one-neighbour enlargement of that shell, hence <=C(r+s+1)sqrt(E) by (158.3); the local goodness hypothesis includes every requisite block. Applying (159.2) and summing gives <=C sum_(s>=0) exp(-c'_b s)(r+s+1)sqrt(E) <=C_b(r+1)sqrt(E). The last forcing term lives at distance >=T-1 from X (empty if Q is the whole irregular graph). Its norm before inversion is <=M||v||; (157.2) and (159.2) bound its contribution to X by C exp(-c'_b(T-1)+D_cal beta)sqrt(E)<=C sqrt(E). Combining with the regular part proves the actual local dual estimate, ALL folded locations,

    ||1_(B_r) v|| <= C_G,cal (r+1) sqrt(v*A v).           (159.3)

It holds pointwise for every q on the described event, every vector v (including q-dependent ones), for any r with polynomial beta growth, with exceptional probability bounded by

    C exp(-c beta)+C(r+T+1)^4 exp(J_m-theta sqrt(beta)/2).

This explicitly pays the previous seam and deep parallel-component issue by an energy-dual bound, not by asserting cancellation of each commutator. The global weak floor was used only behind an exponential truncation over O(beta) fine steps. The larger good ball is not the support radius of the constructed source lift.

## P.160 — all-frequency localized true-score minimizer and full ultra-soft cut

For a bounded-stencil unit retained source k in one affected cell, set b=Bk, b0=D*Jk, with exact operators P.148. For an incoming right anchor source use b=CWz and its original reference mixed plaquette derivative as in P.154. These columns have bounded support and pointwise norm; no arbitrary state-dependent collective source assertion. Reuse P.154's Chebyshev construction on L: u=p_m(L+eta)b0, m=ceil(C eta^-1/2 log(1/eta)), with ||u||<=C eta^-1/4 and ||b0-Lu||<=C eta^(3/4). The reference operator and b0 use only original retained transports, so for local k the coefficients of u are functions of a bounded-stencil enlargement by O(m) of original retained links. In particular u is q-measurable, smooth at each finite cutoff, and supported in a deterministic graph ball B_r, r=m+O(1), enlarged to contain b-Au. This is a genuine local original Haar lift, not a localization of a changing eigenbasis. Use the negative sign -u for the variance-minimizing eliminated direction (P.121).

On the good event of P.159 the P.148 local defect bound yields

    ||b-Au|| <= C(eta^(3/4)+delta eta^(-1/4)).

Dualizing (159.3) on the support of b-Au gives the FULL inverse-weighted error

    ||A^(-1/2)(b-Au)|| <= C(r+1)(eta^(3/4)+delta eta^(-1/4)).      (160.1)

This is stronger than the low-band estimate; it controls the energy distance from u to the true simultaneous pinned minimizer. Take eta=beta^-1/8, delta=beta^-1/4, r=O(beta^(1/16) log beta). The square is <=C beta^-1/16(1+log beta)^2. On the bad event use the actual pointwise conditional projection bound b*A^-1 b<=Var(F_source|q)<=C beta for bounded-stencil unit sources and u*A u<=M||u||²<=C eta^-1/2. Thus ||A^-1/2(b-Au)||²<=2C beta+2C eta^-1/2 on the bad event, giving a superpolynomially small exceptional remainder. No inverse norm is charged to that event.

Write U for the linear-in-source map k->u(q;k), V=B-AU, and let e_beta=C beta^-1/16(1+log beta)^2+o(beta^-K) (any fixed K for the exceptional part). A local source touches only a bounded number of cells. Anneal the PSD residual Gram V*A^-1 V and apply P.136 independent retained-tail gauge averaging (or retained head for the incoming right source). The polynomial construction is gauge equivariant because L,B0 and their reference transports are equivariant. The bounded-dimensional tail blocks give

    || E V*A^-1 V || <= e_beta.                            (160.2)

This is uniform for deterministic collective sources of arbitrary support on the admitted endpoint-cell calendar. For the full q-dependent collective source one cannot replace its norm by an annealed block diagonal operator without further control.

On the ultra-soft band (0,kappa], the triangle inequality in conditional Hilbert space gives

    ||A^-1/2 1_(0,kappa](A)b||
      <=sqrt(kappa)||u||+||A^-1/2(b-Au)||.

With kappa=beta^-1/4 and the above eta, the first squared term is O(beta^-3/16). Gauge-anneal again as in P.136. Hence

    || E B*A^-1 1_(0,beta^-1/4](A) B ||
       <= C beta^-1/16(1+log beta)^2+o(beta^-K).            (160.3)

The incoming right anchor source map satisfies the corresponding bound in its deterministic retained-head parameter norm. Together with P.151 this pays the complete normalized pinned feedback convergence ||E(G-G0)||->0 on this logarithmic fixed-physical-size endpoint calendar. Free-tail blocks remain exactly decoupled. It does not pay an arbitrary retained readout, a uniform frozen-q estimate, or arbitrary state-dependent source norms. The proof uses P.130's local Haar comparison and the admitted sparse all-set moment; if their analytical verification or the actual selected calendar attachment fails, the corresponding conclusion stays conditional on those inputs.

## P.161 — signed finite-range quadratic response with controlled remainder; exact remaining physical cut

Use the exact completed-square identity for the original true conditional covariance:

    G_app = B*U+U*B-U*A U,
    G-G_app = (B-AU)*A^-1(B-AU) >=0.                      (161.1)

By (160.2), ||E(G-G_app)||<=e_beta. G_app is a genuinely finite-range bilinear source pairing at radius O(m) because A and B are finite range in direction indices and U has finite propagation; A and B entries may still depend on retained q across the cell. For two deterministic local sources with disjoint enlarged stencils the G_app cross entry is identically zero. For these sources conditional PSD CS and annealed CS give E|k*(G-G_app)l|<=e_beta||k||||l||. This is actual connected two-source feedback control with the sign of the error retained. In the original conditional score Hilbert space the local lift F_k-F_(Uk) approximates the simultaneous optimal residual in annealed L2 by sqrt(e_beta)||k||. Its conditional mean given q equals the original marginal score exactly by Haar IBP. The unpenalized variance excess is exactly (161.1); no penalty or reference Gibbs law. Thus the actual P.121/Schur score-lift receiver has a uniform localized approximate minimizer on this calendar. This does not control the full retained conditional covariance C_RR, its all-order connected cumulants or the sensitivity of all generated A,B coefficients to far retained variables. In particular do not confuse G_app with the full generated action Hessian, whose missing-information term is C_RR, not G.

Remaining terminal cut: (i) surviving connected retained score/mark forcing, including orthogonal complement to the eliminated score span and the actual signed Hessian of generated marginal; (ii) strict retained physical variance/BP margin on the same physical endpoint readout, or original direct normalized P.45 marked decay (P.156 auxiliary ascent already written; actual physical visibility/transfer attachment not automatic); (iii) actual thermal occupation or direct ordered periodic exclusion; (iv) same selected actor and independent analytical/formal acceptance, reviewed A/C scope and OPE/native replay separately. No mass gap follows merely from (160.3), convergence of G to reference, or a small local score-lift error. A massless Gaussian comparator can have good local score comparison without an IR gap. The direct P.45 path remains sufficient by itself; do not impose the auxiliary BP route as a mandatory additional theorem. Both Clay flags remain false.

Executed local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_folded_network.py: 207800 exact assertions PASS, local Git blob 43f6e6ca2958be4e83c869f1cf3a6e7c5b3271ba. Controls cover finite clean-plane routing and anchor paths with sparse defects, irregular-to-regular/anchor paths (including thin faces), original endpoint active-plaquette eliminated support uniqueness, and rational exponential-shell estimates. They are not continuous Wilson integration, independent verification of the analytical bounds, or Agda/Lean kernel acceptance. No CI, master write, merge, or Clay promotion.

## External and master cross-check (same tranche)

Targeted master check recovered the original SU(2) one-link coherent-staple owner Docs/physics/YMClaySU2OriginalOneLinkCoherentStapleTail20261109.md, blob 8c4ad880791410ff9653941bbe92bffdd91caadb; P.130's actual later proof was read on #1557 rather than assumed present on master (master path returned 404). No exhaustive master audit claimed. Classical path congestion comparison and Nash heat-kernel methods: Diaconis and Saloff-Coste, Nash inequalities for finite Markov chains, doi:10.1007/BF02214660; Aldous and Fill, Reversible Markov Chains and Random Walks on Graphs, §8.1. No novelty claim for those methods. The source-specific weld is original regular Haar probe energy, clean block route comparison, weak Haar floor behind the exponentially local seam extension and the actual score-energy minimizer. External comparison: Hao Shen, Anisotropic lattice Yang-Mills: mass gap at semi-strong couplings, arXiv:2611.39042 (28 November 2026), Theorems 1.1–1.2 concern arbitrary paired-plane couplings with the remaining couplings small, not the isotropic continuum calendar. Bhattacharjee et al., One Cube Estimate Implies the Yang-Mills Mass Gap, Hexagon 2610.00341v7, https://hexagonmath.org/2610.00341v7, reports new bad-block islands, averaged cube criteria, path smoothing and metric composition, but explicitly leaves the cube estimate along the entire tuning and nontrivial continuum existence open. Preserve the donor's own authorship and limitations. Neither is used as an unproved premise for (157.1)–(161.1). The actual strict fixed-physical-size retained margin remains the next physical producer; do not turn the new coordinate energy-dual result into a transfer gap by analogy.
