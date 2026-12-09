# P.40 — exact generated-cell boundary cycle quotient and collective connected jets

7 December 2026. Research direction and DASHI source-specific construction: Johl Brown / DASHI, assisted mathematical derivation. Preserve separate JMD contributions, meta-introspector and each reviewed donor's provenance; do not identify these contributions with DASHI's. Original Wilson, Lüscher and Bałaban lattice/RG constructions retained. Classical graph maximal-tree gauge fixing is not new (see N.E. Ligterink, N.R. Walet, R.F. Bishop, Towards a Many-Body Treatment of Hamiltonian Lattice SU(N) Gauge Theory, Annals of Physics 284 (2000), 215–262, arXiv:hep-lat/0001028); classical Haar invariance, cellular topology, log-partition cumulants and Hölder are prior mathematics. The source-specific weld is the identification of the independent crossing-link boundary graph of the actual P.140 endpoint CELL factor, its explicit boundary 2-cells, full current conditional covariance and exact orbit cancellation, attached to the existing collective source budget. No claim of priority for general graph holonomy or cumulant calculus.

Entry #1557 2b88775d10255660d9a1678ef54e7391542095b8; #1536 a6c7d9b1, #1444 ae7fc107, #1567 cfa7821b, #1579 9de3ebd1, #1559 5b6cd709, #1582 84d800f8 metadata checked; newest open-PR list inspected. Reopened actual P.26, P.29, P.31 and master YMClayOriginalF19CMP119MarkedActionHessianTower20261122.md (blob 58423ce719e0167adf35febd510a4e1b5038b613). Existing signed two-source tower, normalization and P.119 collective sub-Gaussian bound are not new. P.39 source and supplied receipt retained; no assertion of independent verification of P.157–161. The new exact descent does not need its quantitative estimate. This is a new cell-factor observation, not a replacement for the original pinned score coordinates, actual retained readout, or physical transfer.

## P.162 — original cell crossing graph and exact independent path-gauge action

Unwrap one open rectangular cell C with integer coordinates y in product [1,n_i], n_i>=1. Empty cells contribute no factor. Each crossing link is represented by a node alpha=(y,d), where d is a unit signed outward normal along axis i and y_i is the corresponding first/last open site. Orient the crossing matrix U_alpha from the retained endpoint a=y+d to the open endpoint y (invert the original positive link for the upper crossing). These are distinct original eliminated Haar variables. This orientation is used only in this change of variables and does not silently turn the P.39 incoming right scores into original positive left scores.

Every plaquette with both retained and eliminated links has one or two adjacent open vertices, since membership in C is a coordinate-wise interval condition. Exactly two of its four edges cross the boundary. Its other retained path Q_e from retained endpoint a to b has length one or two, and its open path V_e from y to z has length one or zero, respectively. This partitions the original plaquettes: retained-only rows, all-open rows, and the mixed rows just described. In particular a mixed row need not contain an active outgoing link. Fix an orientation e=alpha->gamma for each mixed row and use cyclic real trace/inversion to write its original loop as

    P_e=U_alpha V_e U_gamma^-1 Q_e^-1.

If y,z are adjacent along a tangential axis on the same signed face, e is a same-face edge. If y=z and the two normals lie on distinct axes, e is a seam edge. These are all the edges. For n_i=1 the opposite normals on that axis are distinct nodes but no seam directly joins them; both meet the other axes. On a periodic cell whose opposite retained planes are identified, keep the unwrapped copies of boundary vertices in this graph and evaluate the actual retained words with their original periodic aliases. The original crossing link variables remain distinct (periods >=3); no new independent retained copies or duplicated original rows.

The actual generated factor is

    Z_C(q)= integral exp[-S_open(W)-beta sum_e s(U_alpha V_e(W) U_gamma^-1 Q_e(q)^-1)]
                       dH(U) dH(W).

S_open is the original all-open action; V_e is made of the original open variables W, including their original shared incidences. Retained-only action rows remain outside this cell factor, counted once in the complete marginal. The displayed formula is the literal original conditional integral. As an auxiliary finite source family one can allow each Q_e to vary independently; the physical family is precisely its pullback by the actual path map q->Q(q). No independent physical Wilson plaquette law assumed.

For arbitrary h_alpha in G put Q'_e=h_alpha Q_e h_gamma^-1. The change U'_alpha=h_alpha U_alpha sends each P'_e=h_alpha P_e h_alpha^-1, leaves all-open rows fixed, and preserves product Haar of the crossing variables. Hence exactly

    Z_C(Q')=Z_C(Q).                                      (162.1)

This is a path-graph gauge invariance at independent crossing nodes, possibly larger than the image of the original retained site gauge. It is an invariance of this CELL factor on its auxiliary Q family, not of arbitrary changes to every other factor. Distinct nodes at the same retained vertex may be transformed independently in the integral. There is no need that their transformations be realizable as an actual global retained gauge. Whenever two actual retained configurations have path arrays related by this action they give the same cell factor. The result does not make the retained-only factors invariant under an arbitrary such change.

## P.163 — complete relative cycle observation and local generating geometry

Choose a root and a spanning tree in the crossing graph. For each node alpha let T_alpha be the ordered tree transport from root to alpha (T_root=1). Set h_alpha=T_alpha. Equation (162.1) normalizes every tree edge to identity and sends a chord e=alpha->gamma to

    H_e=T_alpha Q_e T_gamma^-1.

Two path arrays give the same graph gauge orbit iff their entire rooted chord tuple is the same up to a SINGLE simultaneous conjugation. Forward follows from transformed tree transports; backward normalize both trees and use the common root conjugation to match chord arrays, then undo the normalizations. Thus Z_C factors through the full relative holonomy tuple modulo simultaneous conjugation, with an exact evaluation by tree normalization. It need not separate every orbit (the scalar integral may have more symmetries). Individual conjugacy classes or characters are not asserted sufficient. Retain simultaneous transport of all loops, not independent choices of their orientations.

There is an explicit cell complex proving that all chord loops are generated by local boundary cycles with their based transports. Let B=product [1,n_i] as a compact real box, allowing singleton axes, and let B^+=B+(1/2) B_1 where B_1 is the unit l1 ball in R^4. Its boundary is the locus dist_1(x,B)=1/2. The clamp to B is unique coordinatewise. On a boundary region the positive distances along the active outward normals sum to 1/2; at most one sign per axis occurs. Fix the corresponding boundary coordinates of the clamp and subdivide the remaining intervals at integers. The resulting cells are products of an ordinary coordinate cube and a simplex of outward normal weights. Singleton intervals are treated as points, with both outward signs admitted in separate cells. Faces agree by setting one weight to zero or restricting a cube factor. The 1-skeleton is exactly the crossing graph, realized at y+d/2: cube edges keep the normal, simplex edges join different axes at the same y. The 2-cells are (a) same-face squares, (b) tangential seam rectangles, (c) triangles of three normals at a common y. The compact convex B^+ has interior; radial projection from an interior point gives a homeomorphism of its boundary with S^3. Its connected 1-skeleton together with these 2-cells is simply connected (attaching cells of dimension >=3 does not change the fundamental group). This is an ordinary finite geometric construction for the actual unwrapped cell, including thin faces and corners.

Under Q_e's actual retained paths the square boundary is the ordinary retained plaquette, a seam rectangle is the boundary of two retained plaquettes along the two faces, and a seam triangle is the boundary of three retained plaquettes meeting at the triple outside corner. Verify by writing endpoints y+d, y+e, y+f: seam paths pass through y+d+e, etc.; the triangle fills with the three squares incident to y+d+e+f, and shared edges cancel in opposite directions. The seam rectangle uses the two squares formed by its tangential step and each of the two normal corner legs. All these fillings use retained links only; use actual periodic aliases when evaluating. In the nonabelian case this says the loop holonomy is an ORDERED product of based conjugates of the filling plaquette holonomies (choose a spanning tree on the filling disk, then cancel interior edges). Simply connectedness gives the same reduction for every chord loop by elementary 2-cell moves, retaining conjugating paths. This is not an assertion that unbased plaquette conjugacy classes determine all loops, that the transported loops commute, or that the tree gauge has uniformly bounded physical derivative cost.

This identifies the true generated cell orbit geometry: no extra independent winding generator on a single unwrapped cell boundary, but arbitrary relative noncommuting retained curvature remains. Global retained torus winding and the coupling of multiple cell factors are NOT eliminated. The per-cell map is compatible with P.156's actual factor incidence, not a replacement retained law.

## P.164 — exact current covariance quotient and signed longitudinal cancellation

Use g=beta^-1/2 and normalized representation metric as P.119/P.148. For row current j=(j_e) in the retained root frames of the mixed plaquettes define the real random variable

    X_j=sqrt(beta) sum_e Re tr_rho(j_e P_e),
    C_Q(j,l)=Cov(X_j,X_l | q).

A retained deterministic left source k gives j_e=g^-1 (d_t Q_e)Q_e^-1 at zero, an ordered signed transported sum of at most two original directions. Call this J_full k (positive sign here; P.148 uses J=-j for its B pairing). The entire retained score's conditional random part from this cell is X_(J_full k), since retained-only rows are constants conditional on q and all-open rows have no retained derivative. Thus the actual missing-information covariance is the sum over the cells of J_full* C_Q J_full, by exact conditional product (not G=B*A^-1B). The means need not be zero for arbitrary j.

For a crossing direction z, oriented at its retained endpoint, let

    (D_full z)_e=z_alpha-Ad_(Q_e) z_gamma.

The actual eliminated score for the crossing variables in these coordinates is -X_(D_full z). Its conditional mean is zero by original Haar invariance. Consequently the generated first derivative annihilates im D_full exactly. Its full conditional covariance on crossing coordinate scores is D_full* C_Q D_full, and the mixed retained/crossing block has negative sign -D_full* C_Q J_full. These are exact conditional Hilbert identities. They include BOTH signs of crossing variables, not a claim that their span equals P.39's original active pinned span. We can use them for actual Haar changes without importing that prior estimate to a different score matrix.

The mixed-row eliminated support sets have cardinality two or three and are distinct, including upper and lower seams. The P.157 Haar purity proof applies to arbitrary fixed row currents: product Haar makes each P_e Haar, every summand has zero Haar conditional average on each eliminated variable (including trivial representation summands), and distinct supports are orthogonal. The proof of P.130 is a finite local support/colour variance inequality for any sum of such Haar-pure functions, not restricted to derivatives of an action: its conditional product and marginal density comparisons use only their supports. Applying it here gives

    C_Q(j,j) >= c_G beta exp(-912 beta) ||j||² /457.        (164.1)

This intentionally weak finite-q bound shows there are no accidental row-current kernel directions on this auxiliary carrier. The exact crossing score kernel is ker D_full, equivalently parallel Lie sections on the graph. In a tree frame these are precisely the root vectors fixed by the adjoint actions of every chord holonomy. They are not identified with the physical Hamiltonian kernel.

Define the actual quotient variance by
    R_Q(j)=inf_z C_Q(j-D_full z,j-D_full z).
The infimum is attained by finite-dimensional orthogonal projection in the positive C_Q inner product. R_Q(j)=0 iff j in im D_full; in the reference Euclidean metric its remaining coordinates lie in ker D_full*. This exact quotient, including its cross terms, is distinct from the original pinned Schur G and cannot be substituted for it. It is not yet a uniform lower or upper comparison on the remaining physical cycle sector.

More importantly the generated logarithmic factor is exactly constant on the path-gauge orbits, not merely small in first order. For any smooth multiparameter physical retained array q(t), perform the tree normalization h_alpha(t)=T_alpha(Q(q(t))) pointwise in parameters before differentiating. All derivatives of log Z_C(q(t)) then equal derivatives of the same exact cell integral with normalized chord tuple H(q(t)) and identity tree edges. A pure path-gauge curve has zero generated response at every order. In mixed derivative identities keep the derivative of the parameter-dependent transport: differentiating a longitudinal vector field includes its connection/commutator contact, not a claim that the raw coordinate Hessian has a null vector in an arbitrary chart. For example along Q_e(t)=exp(gt z_alpha) Q_e exp(-gt z_gamma), compact differentiation of (162.1) gives exactly

    E[S''_path|q]-Var(X_(D_full z)|q)=0.

Higher derivatives cancel the full conditional cumulant/ordered-contact combination along this same orbit. This pays all orders of the purely path-gauge response and exact reduction of the general cell response to transported cycles. It does NOT say that the raw C_RR covariance is zero on longitudinal sources. The direct action jets must cancel it with the correct signs. No uniform tree derivative norms or transverse decay are inferred from exact descent.

## P.165 — actual all-fixed-order collective generated-jet bounds

For the full original Wilson law and ANY literal retained link set Q, use the actual normalized collective likelihood of P.119–120. Take m fixed deterministic directions k_1,...,k_m on retained links (or full original directions for a general likelihood readout), with ordered product exp(g t_1 k_1)...exp(g t_m k_m) per original link. Let S_I be the mixed derivative at zero with respect to a nonempty subset I of distinct labels. Each original first jet S_{i}=F_(k_i) is centered sub-Gaussian by P.119, with ||F_(k_i)||_r<=C sqrt(r)||k_i|| for r>=2. For |I|=h>=2, ordered differentiation of the four matrix legs, submultiplicativity of matrix norm up to the fixed representation constant, and beta g^h normalization give

    |S_I| <= C_(G,h) beta^(1-h/2) sum_p prod_(i in I) a_(p,i),
    a_(p,i)=sum_(e in p)||k_(i,e)||.

By Hölder on plaquette indices and ||a||_h<=||a||_2 for h>=2, and original incidence sum_p a_(p,i)^2<=24||k_i||²,

    ||S_I||_infty <= C'_(G,h) beta^(1-h/2) prod_(i in I)||k_i||.    (165.1)

No l1 cost, volume factor, or cell-depth factor. The constants depend on fixed order; no summability in order is asserted.

Put r_Q(t)=E[exp(S(0)-S(t))|Q]. At each finite cutoff, compactness and positivity allow differentiation. The exact logarithmic derivative is the partition formula

    partial_[m] log r_Q(0)
       = sum_(partitions pi of [m]) (-1)^|pi| cumulant_Q(S_I : I in pi).

It follows by the multivariate expansion of the logarithm of the conditional exponential, with labeled blocks corresponding to derivatives of S(t). For m=2 it is the original P.120 signed covariance/direct-Hessian identity, with no claim of novelty. For any fixed m and p>=1, each conditional joint cumulant of h variables is a finite sum of products of conditional moments with coefficients (|sigma|-1)!(-1)^(|sigma|-1). For each term apply unconditional Hölder and conditional Jensen: if the h arguments Y_i have finite L^(ph) norms, the product of conditional moments has L^p norm <=prod_i ||Y_i||_(ph). This follows by applying Hölder within each moment block, and then across the blocks with exponents h/|block|, using conditional Jensen. The original sub-Gaussian singleton bound and (165.1) pay every term. Consequently, for beta>=1,

    ||partial_[m] log r_Q(0)||_p <= C_(G,m,p) prod_i ||k_i||.       (165.2)

Terms with higher contact blocks retain their explicit factors beta^(1-|I|/2) if desired; in particular all direct blocks of order >=3 are small, but the all-singleton cumulant may survive. The estimate holds on the actual retained marginal, arbitrary literal depth and deterministic collective source support. It pays bounded signed multilinear connected jets in this norm, not absolute rooted interaction sums or exponential spatial decay. At finite physical block deformations whose normalized coordinate norms diverge, the right side is not automatically uniform. Nor does a bound in L^p of the vacuum Gibbs law control arbitrary normalized low-band vectors. No implication of a strict infrared mass from this estimate.

## P.166 — terminal reverse cut (updated roadmap)

P.39's original pinned score-lift result remains a source-written supporting estimate on its admitted calendar and needs independent verification. P.162–164 pay exact full cell orbit/cycle descent and all-order cancellation of path-gauge directions; P.165 pays actual fixed-order collective generated connected jets without a support-volume factor. The remaining source is now the JOINT relative-cycle interaction (including intercell transport, retained-only rows, noncentral cycle conditional covariance, and physically calibrated marks), not another coordinate inverse. Need a uniform actual physical block contraction/variance margin on those cycles and same-actor visibility, OR directly the original normalized P.45 marked spectral exclusion. Neither exact finite descent nor (165.2) supplies weighted connected decay or a strict retained infrared margin. Preserve P.26's absolute Dobrushin obstruction, P.29's actual thermal/marked normalization and P.156's conditional auxiliary BP ascent. For the cube route the required producer is a strict P.156 endpoint cube margin on the actual pushforward law, including multiplicities and inverse transport of marks; no separate independent cycle law. For P.45 use the literal selected periodic actor and compact bump suppression at fixed smear, preserving limit order. Do not require both sufficient routes. Independent analytic review, exact-head kernel acceptance and A/C reviewed scope/selected-actor/OPE/native correspondence remain distinct. Both Clay flags false.

Local executed check: OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_crossing_cycle.py, 296083 exact assertions PASS, local git hash-object b3afb641da8bacf98a7fe674ab23a8bd33a9ec92. Covers all 81 four-dimensional box shapes with transverse sizes 1..3, graph-vs-original mixed plaquette incidence, cycle-space rank over F2 and boundary path readback, plus exact finite S3 partition invariance under tree normalization and relative-conjugacy counterexample. F2 rank alone is not the nonabelian/topological proof; the convex boundary argument above supplies that ordinary proof. Finite group is a diagnostic, not continuous compact-simple Wilson integration. P.165 analytic source-written, not a claim of independently verified estimates or kernel proof. No CI, master write or merge.
