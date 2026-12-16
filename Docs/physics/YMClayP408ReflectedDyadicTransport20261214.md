# TG125 — reflected matched-pad collective scale transport

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 02925a1c996813c853bbc7c21a67f9753d3cde87, 712 commits, mergeable at entry. Reuse [TG123 MD1–6](YMClayP408MatchedDyadicTransport20261214.md), [TG122 CTW1–5](YMClayP408GeneratedCollectiveTransport20261214.md), [TG121 GS1–5](YMClayP408GeneratedSlabNearBand20261214.md), [TG113 GH1–6](YMClayP408GeneratedColumnHessian20261214.md), [TG110 MC4–7](YMClayP408MatchedCurvature20261213.md) and [P.408 transverse.1–3, WholeCut/P.220 separated original whole-word conditional covariance](YMClayTerminalFixedSmearUrsellCylinder20261208.md). The existing P.408 separated-support halo calculation (also summarized in Paper 8, specialist f5616193) already pays an absolute eliminated private cross covariance on fixed-smear words; do NOT claim that mechanism as new. New DASHI weld is its use with TG123's matched-pad near-band receiver, retaining the exact original reflected signed norm rather than the Jensen variance, with the explicit relative budget and reflected retained second difference. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher, Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories, DOI 10.1007/BF01614090; Osterwalder–Seiler, Ann. Phys. 110 (1978) 440–471, DOI 10.1016/0003-4916(78)90039-8. Classical conditional covariance, Schur row bound, reflection and positive transfer calculus. Preserve donor/JMD/meta-introspector/reviewer attribution. No new mandatory gate.

Concurrent [TG124 RL1–5](YMClayP408ReflectedLaurent20261214.md) landed at 4bc4b134574816a723f20088b1c8727135f29a2f before publication; preserve it. RL4 independently pays separated private covariance for its Laurent lower/upper certificates. The present receiver uses the TG123 upper near-band matched signed norms, with a coefficient-l2 volume-free Schur bound in the admitted plaquette span rather than the RL4 family-count/sup-norm estimate. RL5's lower certificate and RD4's near-band upper certificate are alternatives, not additional compulsory gates. Entry calculation based on TG123, publication parent TG124.

## RD1. Exact original reflected norm, no Jensen variance

On MD1's original full 2T period, i,j>=1, b positive even, T=i+j+b, Z=Tr K^(2T), B=K H K, X=K^(i-1)(B K^b-K^b B)K^(j-1)/sqrt(Z), D=||X||². Use real spatial plaquette marks h_alpha(t)=sum_p alpha_p beta s_p(t) with deterministic alpha. For complex marks use the literal adjoint/conjugation and reflection, keeping the same Hermitian metric. Take m_l=2^l m0, stride b, d_l=m_l b, w_l=2+(2m_l-1)b. Choose u_l,v_l>=0, u_l+v_l=T-w_l, u_l<=i-1, v_l<=j-1 as in MD1. Define F_l^+ on the first half by

    F_l^+ = (1/m_l) sum_(r=0)^(m_l-1)
        [h_alpha(u_l+1+r b)-h_alpha(u_l+1+(r+m_l)b)].

The original inserted kernel of this BARE path mark is exactly K^u_l B_F K^v_l, by the transfer multiplication insertion B=K H K. This is also the kernel of the exact generated mark by GS1, but the bare mark has smaller literal support and requires no contact subtraction. Reflection Theta about the two original endpoint slices maps the mark to the complementary half, including adjoint for complex marks. Conditional on the endpoints the two original halves are independent under the actual normalized Wilson bridge (or use the adjoint transfer trace identity). Therefore

    ||Y_l||² = E_period[(Theta F_l^+) F_l^+] >= 0,          (RD1)

where Y_l=K^u_l B_F K^v_l/sqrt(Z). For real marks Theta acts by time reflection; for complex marks it also conjugates. F_l has mean zero by translation symmetry. No assumption of self-adjoint B_F. Thus by MD1

    D_nu H_l² <= E_period[(Theta F_l^+) F_l^+],
    H_l=g_(m_l)(z^b) S_(m_l)(z^b), z=exp(-a nu).            (RD2)

Both actual arcs and normalization retained. Neither the TG122 local contact difference nor TG121 polynomial replacement is needed on this route. At strictly separated supports CTW2 would also give the same connected covariance for the generated marks when its guards hold. RD1 is stronger than the Jensen upper cap as a receiver, not a new mass-gap assertion.

## RD2. Pay only the separated private covariance

Add a common blank lower bound u_l,v_l>=L_l, integer L_l>=0. Feasible iff L_l<=min(i-1,j-1) and T-w_l>=2L_l, since the allowed remaining pad total lies between 2L_l and i+j-2. Maximal such L_l is min(i-1,j-1,floor((T-w_l)/2)). The bare spatial face centers on the first half lie between u_l+1 and T-v_l-1. Their reflected centers have cyclic distance from this union at least d_sep,l=2(min(u_l,v_l)+1)>=2(L_l+1). Both arcs counted. For general stencils subtract their actual radius; here the spatial plaquette is on its center slice.

Use MD2's actual nonincident family of bounded-width and bounded-congestion full-time coupled column blocks; Q is conditional expectation onto their common exterior, with the original retained marginal. Conditional on that exterior each bare face depends on at most one selected block. Different blocks' conditional covariance is zero. By GH2 for p=1, the expected absolute conditional covariance for two faces in one block is <=C exp(-sigma d_t). At every target time there are only boundedly many such faces. Summing the tail on the two cyclic arcs gives a Schur row/column bound <=C' exp(-sigma d_sep,l) on the matrix restricted to cross-support pairs (decrease sigma if needed). Uniform inherited moments and block bounds are the actual GH2 admission. No mixing of Q is assumed, no pointwise operator norm estimate.

The deterministic coefficient vector on either reflected window has squared norm 2||alpha||²/m_l. The law of total covariance, or orthogonal projection, yields the exact split

    ||Y_l||² = R_l + P_l,
    R_l=E[(Q Theta F_l^+)(Q F_l^+)],
    P_l=E Cov(Theta F_l^+,F_l^+ | Q),
    |P_l| <= (2 C'/m_l) ||alpha||² exp(-2 sigma (L_l+1)).     (RD3)

For complex marks interpret covariance in the reflected conjugate convention. Q commutes with reflection and time translation if the chosen full-time inventory is invariant under them (for spatial link directions reflection fixes the inventory); for the split itself commutation is not required. No positivity of R_l or P_l individually is assumed. This is an exponentially small absolute private cross payment, not an exponential estimate of the complete covariance and not the private equal-window variance. No iteration of a Hessian bound on successive generated measures.

## RD3. Actual retained dyadic scale transition

For an admitted translation/reflection invariant inventory and real h_alpha, define the centered retained time covariance C_Q(t)=Cov(Q h_alpha(0), Q h_alpha(t)). Time translation and reflection invariance give the exact expression

    R_l = (1/m_l²) sum_(r,s=0)^(m_l-1)
      [C_Q(t_rs)-2 C_Q(t_rs+d_l)+C_Q(t_rs+2d_l)],
    t_rs=2(u_l+1)+(r+s)b, d_l=m_l b.                      (RD4)

Arguments are modulo 2T; no stationary Perron replacement. The minus signs come from the two signed reflected windows, not from independent orientation averages. All three terms are separated on both arcs. A constant covariance cancels exactly. This is the actual second difference of the retained connected response, with both orientations and its cross-column interactions included. In contrast to MD4's ordinary variance telescope, the reflected cross terms use the actual matched pad at each scale and need not telescope. Their sum must be bounded in its full signed form. The MD4 variance cap can still be used if helpful. TG110 MC4–7 remains stationary microscopic control and cannot simply be inserted for this retained physical periodic response.

## RD4. Relative receiver and physical blank calendar

Summing RD2–3 over l<J and keeping the full signed R_l gives

    D_nu sum_l H_l²
       <= sum_l R_l + 2 C' ||alpha||² sum_l exp(-2 sigma(L_l+1))/m_l.  (RD5)

For a common L<=min_l L_l the private budget is <=4 C'||alpha||² exp(-2 sigma(L+1))/m0, since sum 1/m_l=2(1-2^-J)/m0. This replaces MD6's algebraic absolute private/contact cap, without changing D, the physical clock or the band. In particular choose L>=tau/a for fixed tau>0 when both original pads and all retained window widths permit it. With

    log_+(||alpha||²/[m0 D sum H_l²])=o(1/a),

the relative private expenditure tends to zero on the same selected calendar (or use the exact weaker condition that the exponential times this ratio tends to zero). At fixed late index with a strictly positive limiting normalized D and polynomial coefficient norm, and a nonvanishing H_l, this guard follows; do not interchange the ordered limits or assert such positivity/calibration for every witness. For a moving late witness with exponentially tiny D, or when the matched physical blanks are unavailable, payment is NOT automatic. Relative private budget is conditional, not universally closed.

For D>0 define R_ref=(sum_l R_l + actual or upper private payment)/(D sum H_l²). By CTW5, q>=tanh²(ba nu/2)(1-R_ref)_+. Thus sufficient remaining physical calculation is sum_l R_l <=(1-epsilon) D sum H_l² after private payment on a common admitted calendar, or another direct P.408 route. The surviving retained second difference cannot be bounded by GH2/GH5 or MC4–7 alone; local conditional attenuation and direct generated interaction locality do not exclude slow collective modes. The positive two-state slow control lambda_n=1-1/n², b=2n has collapsing q even when there are no private variables; its reflected pairing keeps the slow spectral mass. Source/all-group/full fixed-smear coverage, same-H and independent acceptance remain unchanged. B2/L5 OPEN. Both Clay flags false.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_reflected_dyadic_transport.py: 6,809 exact rational assertions PASS; executed Git blob b6b61f560a94b033f8527eef76cb8ac4d9eed7e7. Tests exact reflected transfer norm for positive two-state transfer, unequal pads, both periodic arcs, spectral gain, independent retained/private product chains with an interaction mark RX, signed Schur tail, contact deletion, dyadic budget and blank feasibility, and five slow controls. Finite fixtures do not prove GH2 or integrate continuous Wilson equilibrium. No Lean/Agda executable found in local runtime; no kernel replay, manual CI or master mutation.
