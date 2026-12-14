# TG137 — antipodal centre selection and the paired four/six-loop response

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 86b819d89a7446697bf240bedd13445086fb1704, 725 commits, mergeable at inspection. User's explicit cross-pollination: "re five edges -- our antipodal five?" Reuse original Johl Brown (JMD) antipodal-five construction, [BalancedTernaryAntipodalOrbitExact](../../DASHI/Foundations/BalancedTernaryAntipodalOrbitExact.agda), [DirectionalAntipodalFiveCompletenessExact](../../DASHI/Mathematics/CrossPollination/DirectionalAntipodalFiveCompletenessExact.agda), [PointedAntipodalDepthWeightedSynthesis](../roadmaps/PointedAntipodalDepthWeightedSynthesisP020261207.md), [YM centre/sign audit](YMClayP0CentreSignWaveSameOSOwnersGeometryAudit20261123.md), and [original YM metric frame §7](YMClayTerminalMetricSourceHalfCylinder20261204.md). Master inspected owner blobs c85cd0c5ae106a0e55dc796f7bfd10113ecdd830, 43700267b3f3b79171b4a70a1f30e0ad794e6ae6; earlier exact metric checker 7bdc51cd455163a6317447735a4d3860c753c79b. Use [TG136 BP1–6](YMClayP408BipartitePosterior20261214.md), [TG135 RP5–9](YMClayP408RecursivePressure20261214.md), [TG130 CH5–7](YMClayP408CutHeat20261214.md), [TG132 HJ6](YMClayP408CutHeatJets20261214.md). Classical C2 characters and centre parity, Haar averaging, SU(2) irreps and Schur orthogonality are prior mathematics (Serre, DOI 10.1007/978-1-4684-9458-7; Hall DOI 10.1006/jfan.1994.1064); Wilson DOI 10.1103/PhysRevD.10.2445. New DASHI weld: distinguish the actual actions and use the centre character in the differentiated orbit expansion and first conditional-density correction, retaining four- and six-loop marks. Preserve donor/JMD/meta-introspector/reviewer attribution. No new compulsory criterion.

## AL1. Same character mechanism, distinct carriers

The original planar nine SSP states modulo v->-v have a fixed centre and four pairs. Its five orbit labels are not five edges, not five SU(2) representations, and not five physical dimensions. The original metric frame uses quadratic q(v)=v^T T v, which descends to that quotient. The existing centre/sign audit separates the doubled orientation label and physical zero. The new action here is central multiplication by -I on group coordinates at a vertex. It is free on an SU(2) link, not the SSP fixed-centre involution. Both use the classical C2 even/odd projectors; the map identifying their character values is NOT an equivariant bijection of carriers. Do not equate spatial inversion, group inverse, centre multiplication and physical time reflection.

For an irrep of SU(2) of degree l (dimension l+1), rho_l(-I)=(-1)^l I. In a gauge integral choose the central gauge transformation at one vertex. Its integrand is multiplied by (-1)^(sum incident l). Haar invariance forces it to vanish if that exponent is odd. The set of edges carrying odd l is therefore an even-degree subgraph. In the admitted bipartite graph its edge count is even: sum its degrees over just one colour class counts each edge once. Equivalently apply -I simultaneously at every vertex of that class. This selection is preserved by invariant y derivatives since they commute with central translation. Fundamental-only odd edge count vanishes at ALL orders. It does not say that every odd number of edges with mixed representations vanishes: the correct guard is the odd-label incidence boundary. Closed centre-even loops, including length six, are not killed. For the SSP parallel use the existing even/odd consumer descent, not an invented quotient of the actual Wilson gauge fields.

## AL2. Retain all six-loop terms

Use the even nonaliased cuts of BP3 with side lengths >7, z=exp(-3t). Each nontrivial edge in the orbit expansion carries an irrep l>=1. Its heat power is z^(l(l+2)/3). Leaf integration vanishes; surviving square supports have one common representation, with fundamental power z^4 and next power z^(32/3). No size-five support survives by BP3. On six-edge supports, if all labels are fundamental, the even-degree condition implies a single simple six-cycle: two edge-disjoint cycles would require at least eight edges. Exactly one l=2 and five fundamental labels would have five odd edges and is forbidden; one l>=3 costs >=z^10, and two or more l>=2 cost exponent >=4+16/3>8. On a seven-edge support all fundamental labels vanish by AL1; at least one nonfundamental costs exponent >=6+8/3>8. Uniform heat series convergence controls the fixed-support sums and fixed invariant observation derivatives. Supports of size >=8 are bounded by the CH7 convergent deletion series. Graph quotient and log denominator corrections for a square or six-cycle are O(z^8) or smaller, using the deletion estimate 1+O(z^4) for a fixed support. They are independent of the differentiated edge in the deletion quotient, as in BP3.

For each unoriented simple loop C of length k in {4,6}, write h_C(x)=chi(x_C), with defining trace, independent of start and orientation. Let G_C(y)=grad h_C(y) in the actual product metric. The two-valent Schur contraction along a simple cycle gives h_C(x)h_C(y). Thus uniformly per edge,

    D_e log r_x(y) =
        z^4 sum_(P square contains e) h_P(x) D_e h_P(y)
      + z^6 sum_(C six-cycle contains e) h_C(x) D_e h_C(y)
      + O(z^8).                                           (AL1)

Both planar and nonplanar six-cycles retained, once per support. No spin-network truncation at finite heat outside the admitted small-z range. The original interacting input law stays unchanged.

## AL3. First conditional-density correction has the same parity

Let D be the union of two loop supports that share an edge, of size <=12, and R be the observations outside D. Work conditional on the raw input x and R. Telescope the CH7 deletion ratios over D. Their leading term is the sum of all square weights completed on adding the deleted edges; each such square intersects D. Quotients of removed neighbours are 1+O(z^4) at fixed support, so cross terms are O(z^8). BP3 bounds the remaining ratios by O(z^6) after the square term. Hence against product Haar on D,

    r_x(y_D|R) = 1+z^4 sum_(S square intersects D) h_S(x) h_S(y)
                    + O(z^6).                            (AL2)

The conditional density is normalized: each displayed square has a private Haar variable in D. Only boundedly many squares enter. R-values are held fixed. Average (AL2) over the actual posterior x|R to get the deleted-observation marginal, with the same expansion. For bounded raw loop h_A and f=E[F|raw cuts], let c_A(y)=Cov(f,h_A(x)|y). The exact likelihood quotient expansion yields

    c_A(y) = c_A(R)+z^4 sum_(S intersects D) k_(A,S)(R) h_S(y)
                          + O(z^6 E[|f||R]),             (AL3)

where k_(A,S) is E[f h_A h_S|R]-E[f h_A|R] E[h_S|R]
 -Cov(f,h_S|R) E[h_A|R]-E[f|R] Cov(h_A,h_S|R).
All coefficients bounded by C E[|f||R]; bounded likelihood ratios control the remainder including products of first corrections. No raw interior mark variance. This is the third centered joint moment of f,h_A,h_S; keep its sign. The same estimates hold for complex f with the appropriate conjugates in squared norms.

Under independent central translations of individual y edges in D, each fundamental loop h_A and each invariant derivative carries the sign character of its support. Thus G_P dot G_Q for two squares carries character P symmetric-difference Q. If P=Q this is empty. If P!=Q and they share an edge, distinct elementary squares in the simple nonaliased cubic graph share exactly one edge, so their symmetric difference has six edges. No square S intersecting D can have S intersect D equal to that character: nonempty versus empty in the first case, <=4 versus 6 in the second. Therefore every first-order z^4 correction to the conditional Haar integral of the square-square pairing (from either coefficient or the observation density) vanishes exactly by its nontrivial centre character. This is the stronger use of the antipodal selection rule, not only the support count of BP3.

## AL4. Pay the enlarged observed Gram, keep the physical covariance

The actual noisy gradient is

    grad f_t = A_4+A_6+e,
    A_k=z^k sum_(C length k) c_C(y) G_C(y),
    E||e||² <= C n z^16 N(0).                            (AL4)

Conditional Cauchy against the raw-cut predictor f and bounded score remainder gives the last inequality. Bounded incidence controls the number of overlapping pairs by O(n). For each pair use the same D,R as above. Under product Haar on D, distinct simple loop characters are orthogonal by an edge unique to one of the two supports. Their squared norm is one, and each is an eigenfunction of minus the product Laplacian with eigenvalue 3k. Thus their gradient inner product integrates to 3k on the diagonal and zero otherwise, including mixed lengths. This holds over D because D contains the entire two loops. One-dimensional cycle supports are counted only once.

For square-square terms the first-order correction cancels as in AL3, leaving O(z^6 E[|f||R]^2) per unscaled pair. Restoring c_P(y)^2 instead of c_P(R)^2 on diagonal costs O(z^6 E[|f||R]^2) or better since each linear square term averages to zero against Haar. The prefactor is z^8. For square-six terms the leading Gram is zero; the first correction can survive and is bounded by O(z^4 E[|f||R]^2), prefactor z^10. For six-six terms use the ordinary RP9 O(z^4) correction, prefactor z^12. Hence the absolute expectation error after all pairs is <=C n z^14 N(0) at small z. Conditional Jensen E E[|f||R]^2<=N(0) is essential. This uses the actual common posterior, not independent marked sectors. In particular

    E||A_4+A_6||² =
        12 z^8 E sum_P |c_P(Y)|²
      + 18 z^12 E sum_C |c_C(Y)|²
      + O(n z^14 N(0)).                                  (AL5)

Do not discard the six-loop channel when the bound n z^12 need not vanish.

For q_0=n^theta, t_0=(1-theta)log(n)/24, the integrated squared residual in AL4 costs O(N(0) n^(2 theta-1)). Cauchy against the full gradient, whose integrated squared norm is N(0)/2 by CH2, gives o(N(0)) for theta<1/2. The Gram error in AL5 costs O(N(0) n^((7 theta-3)/4)), hence the entire reduction holds for 0<theta<3/7. Above the TG136 t_new the total upper interval is already paid by BP5. On the inherited slow-witness calendar E_j=O(D_j), keeping both marks' physical pads and the common posterior, we obtain

    E_j-delta D_j =
       2 int_[t_low,t_0] (J_U-delta J_V) dt
       + 24 int_[t_0,t_new] z^8 E sum_P
           (|Cov(f_U,h_P|Y)|²-delta|Cov(f_V,h_P|Y)|²) dt
       + 36 int_[t_0,t_new] z^12 E sum_C
           (|Cov(f_U,h_C|Y)|²-delta|Cov(f_V,h_C|Y)|²) dt
       + o(D_j).                                         (AL6)

The square coefficient agrees with BP6: h_P=2-2 X_P/beta gives 96/beta². The six-loop trace is a genuine new retained consumer, not determined by individual plaquette traces. Mixed first correction can have character match (two adjacent squares and their exterior six-cycle); it is NOT annihilated by the general C2 rule. To go farther must retain/pay its actual signed coefficient and other order-eight terms, or use another physical route. This is not a new compulsory criterion. The paired conditional physical response and lower integral remain on the heat route, and common B2/L5 margin remains open. Both Clay flags false, no source, all-group, same-H or independent acceptance promotion.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_antipodal_loop_score.py: 1,838 exact assertions PASS, executed Git blob bdb47b9090cb89d9078aa0d150f34893de0c4e6a. Enumerated three small nonaliased graphs, label parity and low heat degree, square-pair character mismatch, exact rational posterior quotient controls and exponent algebra. These finite tests do not verify continuous Wilson integration or all analytic estimates. No Lean/Agda kernel replay, no manual CI or master mutation.
