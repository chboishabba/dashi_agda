# TG126 — whole spatial walls and diffusive conditional updates on the original period

14 December 2026. DASHI, ChatGPT-assisted. Entry #1589 d59e75fd4. Reuse [BC1–5 and TG68](YMClayP408RetainedBridgeAmplification20261210.md), [BA16](YMClayP408FullSpatialBidi20261210.md), [P.408 family.3 and SY2](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [RL4–5](YMClayP408ReflectedLaurent20261214.md) and [RD1–4](YMClayP408ReflectedDyadicTransport20261214.md). Wilson DOI 10.1103/PhysRevD.10.2445, Lüscher DOI 10.1007/BF01614090. The local projection and polynomial method follows Gosset and Huang, [Correlation Length versus Gap in Frustration-Free Systems](https://doi.org/10.1103/PhysRevLett.116.097202), and the bounded-conflict loss proof follows Anshu, Arad and Vidick, [Simple proof of the detectability lemma and spectral gap amplification](https://arxiv.org/abs/1602.01210). The conditional Haar implementation, endpoint identity, joint relative calendar and application to the actual signed Wilson marks below are repository deductions. Keep original donor/JMD/reviewer attribution. No auxiliary spectral gap assumed.

## SW1. Exact local transport with complete spatial interactions

Use the full finite periodic Wilson product-Haar probability of TG68. Let F be the centered signed first contrast V or second contrast U in one half of length T, S its two endpoints. Include all contacts in its dependency interval. Write M=E[.|S], Theta for the actual conjugate reflection and use real notation. Then

    ||M V||²=D,   ||M U||²=E,   E[(Theta F)F]=||M F||².

The same proof applies to an admitted path contrast with literal reflection, or componentwise to the adjoint pair. Require a positive temporal buffer d from the support to both cuts. No sliced multiplication is substituted for a general operator.

Choose an even cyclic list of at least six spatial walls, alternating A and B, with adjacent gaps between l and L microscopic steps. No divisibility of T by the spacing is required. P_A and P_B condition on just the indicated spatial slices, integrating all other links including temporal links. Given A, the open A-to-A arcs are independent complete bridges. Each includes the temporal links on its bounding steps and exactly one B wall. The conditional law of that wall at distances r,s from fixed x,y is

    K^r(x,z) K^s(z,y) dm(z) / K^(r+s)(x,y).

This keeps the magnetic factors at z and the actual endpoint transports. The joint A,B density is proportional to the product of all consecutive K powers including the closing arc. Multiplication by an overall transfer normalization cancels. No independence within a spatial slice.

For each A gap define P_i to integrate just its open interior, conditioning on the entire complement. Their commuting product equals P_A. Similarly for B. One layer expands a temporal dependency interval by at most 2L on each side, by conditioning only gaps meeting that interval. While the enlarged interval is strictly inside the half, the layer preserves M on the current mark: the unused gap projections can be omitted, and S is measurable in the complement of each used gap. This does not require S to belong to either wall list.

Set V0=P_B P_A, R=V0* V0=P_A P_B P_A, 0<=R<=I. For integer n with (2n+2)2L<d and any real polynomial p of degree <=n with p(1)=1,

    H_loc=V0 p(R) F,     M H_loc=M F.                         (SW1)

Indeed V0 R^n has only 2n+2 alternating layers after idempotence. H_loc depends solely on B walls inside the half. Its reflected partner uses the reflected wall schedule. Hence all endpoint cross Grams for the jointly processed marks are unchanged. This includes the actual signed BC5 squares even when a filter has negative coefficients. No localization is asserted for a sharp spectral projector.

## SW2. Total innovation across slabs of full spatial volume

For H=V0 g let I(H)=sum_i ||(I−P_i)H||² over BOTH gap lists. Then

    ||H−P_A H||² <= I(H) <= 4 (||g||²−||H||²).              (SW2)

For the first bound telescope the commuting A projections, whose product is P_A. The B terms vanish. For an A gap i start after the A layer when its residual is zero. Process the B gap projections one at a time. A disjoint noninteracting gap commutes with P_i by conditional product factorization, so cannot increase that residual norm. A conflicting B gap increases it by at most the norm of the current projection increment. Only the two neighboring B gaps can conflict: any others are separated by retained spatial slices, and no original action row meets both interiors. Each B gap is charged to at most two A gaps. Square using Cauchy and sum, then telescope squared projection increments by orthogonality. The argument is valid for continuous compact fibres without any finite local dimension assumption.

More explicitly, conditional on A expand the B-only function H in the orthogonal product decomposition H_J over subsets J of B walls, each active coordinate centered under its actual bridge. Then

    I(H) = sum_(J nonempty) |J| E |H_J|².                    (SW3)

Each A-gap projection deletes exactly the terms containing its B coordinate. Thus this controls the total number-weighted conditional innovation, with no factor for the number of walls, sites, links, or spatial volume. The common term H_empty=P_A H remains. Its variance under the actual interacting A marginal need not be small.

## SW3. Genuine long positive updates at fixed physical clock

Take k>=1, h=V0 R^k F, B0=||F||². These are actual positive conditional averaging operators, though the input is signed. For x in [0,1], let cos(theta)=2x−1. BA16 applied to 2k independent fair signs of sum S_2k gives

    x^k = E T_(|S_2k|/2)(2x−1).

Replace terms of order >n by 1. The resulting p has p(1)=1, sup |p|<=1 and uniform error <=2 tau, where tau=Pr(|S_2k|>2n)<=2 exp(−n²/k) by the elementary cosh bound. Use SW1, then Cauchy on the two reflected factors:

    ||h−H_loc|| <= 2 tau sqrt(B0),
    ||Mh−MF|| <= 2 tau sqrt(B0),
    |E[(Theta h)h]−||MF||²| <= 4 tau B0.                    (SW4)

The last statement does not interpret the long h as half-supported. For separated different marks the error is <=4 tau ||F|| ||G|| with the same schedule depth and appropriate reflected placement. The temporal clock and period never change. Auxiliary updates are not physical time powers.

Write N_s=<F,R^s F>. For s=2k+1, ||h||²=N_s and SW2 gives

    I(h) <= 4(N_(s−1)−N_s) <= 4 B0/s,
    I(h)/N_s <= 4[(B0/N_s)^(1/s)−1]      if N_s>0.           (SW5)

The absolute bound uses x^(s−1)(1−x)<=1/s. The relative one uses Hölder on the positive spectral measure. It is relative to the transported full norm, not automatically to D.

Take B0=||U||²+||V||² in the direct sum and 0<epsilon<1. If D>0 and

    1 <= k <= n² / log(8 B0/(epsilon D)),

SW4 recovers each reflected square within epsilon D and N_s >= (1−epsilon)D for the pair by Cauchy. Thus SW5 holds with B0/N_s replaced by B0/((1−epsilon)D). In particular, with fixed physical padding, fixed L and polynomially capped B0/D and inverse epsilon at each fixed physical period, n of order 1/a permits k of order a^(-2)/log(1/a). The relative total innovation is O(a² log²(1/a)). More generally use the displayed finite bounds with the actual wall spacing. This is a growing number of whole-volume updates with all temporal links integrated. It does not assert this many all-time column sweeps in family.3. Take the mesh limit first. No blanket cap for unadmitted words, shrinking buffers or moving denominators.

## SW4. Exact short representative and the remaining common wall

SW1 also permits an exactly half-supported version. For 0<eta<1 put

    p(x)=T_n(2x/(1−eta)−1) / T_n((1+eta)/(1−eta)).

On [0,1] its modulus is <=1, on [0,1−eta] it is <=2 exp(−2n sqrt(eta)), since arcosh((1+eta)/(1−eta))=2 atanh(sqrt(eta)). For g=p(R)F, H_loc=V0 g on the joint pair, split SW2 at 1−eta. On the upper band 1−x <= eta x/(1−eta). On the rest use the squared tail. Hence

    I(H_loc) <= 4 eta ||H_loc||²/(1−eta)
                  +16 exp(−4n sqrt(eta)) B0.                  (SW6)

Here ||H_loc||²>=D+E directly from SW1. Choose sqrt(eta)=log(16 B0/(epsilon D))/(4n) when below one. The second term is <=epsilon D. This controls a single localized representative as well as SW3's positive update route.

For a concrete mesoscopic choice at fixed physical period and padding with polynomial caps, take L of order 1/(a log²(1/a)), with comparable minimum gap by rounding a uniform even subdivision. Then n of order log²(1/a) fits. With epsilon=a² in fixed reference units, only O(log²(1/a)) spatial slices remain, and the total conditional innovation divided by the transported squared norm is O(1/log²(1/a)). No spatial truncation is required. The absolute upper-band cost still contains ||H_loc||², which can be much larger than D.

Apply P_A once more with one extra layer of padding. Then H_empty has exactly the same endpoint prediction as H_loc. Even the mixed reflected products with H_loc−H_empty vanish by conditional independence at S. Hence a private innovation lower bound alone cannot give a BC5 lower bound. On the A walls the remaining scalar is explicitly the integral of H_loc(z_B) against the product of the normalized bridge densities in SW1. Its law is the cyclic A-wall product of the true K^(r+s) kernels. The unresolved part is the relative reflected second versus first contrast of these common predictions.
## SW5. Uniform over shifted short partitions and the three BC2 allocations

Let C be ANY list of spatial walls with maximum gap <=l. For a B-only mark H, each open C gap either misses all B walls, giving zero innovation, or contains exactly one B wall and lies inside its enclosing open A gap (adjacent A walls are at least l away from B). No two disjoint C gaps can charge the same B coordinate. Conditioning on the complement of the smaller gap leaves more information. Thus, for each such partition with the SAME H,

    ||H−P_C H||² <= sum_(C gaps i) ||H−P_i H||² <= I(H).       (SW7)

This controls a supremum of squared L² distances, not an expectation of a pointwise supremum. It includes jittered and nondivisible wall schedules. For H_loc with one extra layer of padding, the complete C projection also preserves the endpoint prediction. Consequently the second shifted wall change may be small in normalized path norm and is exactly invisible in the reflected prediction.

More explicitly fix the signed interior first difference of TG65, and the three actual cut pairs S_t with allocations (0,b), (b/2,b/2), (b,0). Take d to be the smallest buffer over all of them. Write M_t for the corresponding prediction and c_t=1,−2,1. Apply the SAME local filter followed by P_C in the common interior. Then M_t P_C H_loc=M_t F simultaneously. For each t let x,y be the endpoints of the shortest common chosen C-wall interval containing the new mark, of length w, with remaining pads r_t,s_t to S_t. Integrate the new mark on this interval conditionally on x,y to get f(x,y). The signed response is exactly

    E_j = sum_t c_t || K^(r_t) [K^w · f] K^(s_t) ||²_HS / Z,

where the dot is pointwise, r_t+w+s_t=T, and the middle norm squared divided by Z is D_j. This follows by the original two-boundary disintegration separately at each cut. The same f works for all three, since conditioning on the inner pair shields the interior from either exterior. There is no remaining cost of changing the internal wall list, and no favourable sign from that change. The dependence on how the two OUTER pads are allocated remains exact. Next estimate the antisymmetric response of these two pads on the common, almost predictable wall function. A bound only on the sum of internal innovations would discard precisely the surviving response.

For the two-state control with eigenvalues 1 and 1−1/n², b=2n and both outer pads positive of order n, the original E/D=(1−lambda^b)²/lambda^b tends to zero. SW1 keeps it exactly. Thus none of these smoothing estimates establishes the common margin. B2/L5 open. A0.1, A0.2/C1, B1/B3 same-H scope, G1 and V1/V2 unchanged. Both Clay flags false.

[Checker](../../scripts/check_ym_staggered_wall.py) passed 4,176 exact assertions. Nonuniform positive periodic transfer fixtures with unequal gaps, nonlinear wall functions, projection loss and actual trace normalization, a 96-step two-state linear spin sector with endpoint predictions, reflected contrasts and long powers, and rational Chebyshev controls. No continuous Wilson equilibrium calculation or kernel replay.
