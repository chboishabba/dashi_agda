# TG123 — matched late padding and retained dyadic signed transport

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 98523344cc5cb0c0e45f59ce49e7c9c9b86a4ec7. Reuse [TG122 CTW1–5](YMClayP408GeneratedCollectiveTransport20261214.md), [TG121 GS1–5](YMClayP408GeneratedSlabNearBand20261214.md), [TG113 GH1–6](YMClayP408GeneratedColumnHessian20261214.md), [TG110 MC4–7](YMClayP408MatchedCurvature20261213.md), and BC5. Wilson, Confinement of quarks, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher, Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories, DOI 10.1007/BF01614090. Conditional variance, Haar averaging of two translates, and spectral calculus are classical. DASHI extension: a same-partition one-insertion matched-pad comparison and an explicit private-versus-retained dyadic expenditure using the actual coupled-column law. Preserve donor/JMD/meta-introspector/reviewer attribution. No new compulsory criterion.

## MD1. One matched signed insertion, both orientations

Keep CTW4's original full period, positive K, i,j>=1, b positive even, T=i+j+b, Z=Tr K^(2T), width-two B=K H K and X=K^(i-1)(B K^b-K^b B)K^(j-1)/sqrt(Z), D=||X||². For m>=1, stride s>=2, displacement d=k b, k>=1, B_A=m^-1 sum_l K^(ls) B K^((m-1-l)s), B_F=B_A K^d-K^d B_A, w=2+(m-1)s+d<=T.

Choose u,v nonnegative integers with u+v=T-w, u<=i-1, v<=j-1; this is possible because T-w<=i+j-2. Put Y=K^u B_F K^v/sqrt(Z). Set r=min(lambda_p,lambda_q)/max(lambda_p,lambda_q) for unequal positive eigenvalues. In the joint transfer eigenbasis,

    |Y_pq| r^ell = |X_pq| g_m(r^s) S_k(r^b),
    ell=j-1-v if lambda_p>=lambda_q, else i-1-u,

where g_m(x)=sum_(l<m)x^l/m and S_k(x)=sum_(l<k)x^l. This follows by factoring the larger multiplier from the time-average and contrast and canceling the matched total powers; ell>=0. Equal positive multipliers give zero in both; both zero also give zero. For a zero smaller multiplier the same cross-multiplied identity holds by polynomial continuity, and only positive r>=z is needed for the near band. Thus for z=exp(-a nu),

    D_nu <= ||Y||²/[g_m(z^s)² S_k(z^b)²]
         <= Var_period(F)/[g_m(z^s)² S_k(z^b)²].              (MD1)

The second inequality uses the single length-T bridge with u,v blank padding and the width-w signed insertion: Y is K^T times the conditional mean of F on endpoints, divided by sqrt(Z). Reflection endpoint marginal K^T(x,y)^2/Z is exactly the full original period. F has mean zero. No sum over two extremal pad placements and no factor two. The TG122 norm version remains an alternative and might sometimes be sharper than this variance cap. This is a comparison of actual signed insertions, not a stationary replacement.

## MD2. Use actual nonincident full-column conditioning

Fix a TG113 GH1 nonincident family of bounded-width, bounded-congestion coupled blocks of full time histories in a fixed spatial direction, with original omitted-root forest, invariant under time translation (or assume an admitted such inventory). Let Q be conditional expectation on their common complement, with the original full periodic marginal. Each bare spatial face h_p=beta s_p depends, conditional on the complement, on at most one selected block, since no original plaquette touches distinct blocks. If it touches none it is Q-measurable. For different blocks the conditional covariance is exactly zero. For the same block GH2 at p=1 gives

    E |Cov(h_p(t),h_q(t') | Q)| <= C exp(-sigma d_t(t,t')),

where constants are uniform under the original moment admission and bounded block width/congestion; overlapping temporal stencils cost the ordinary uniform moment bound, absorbed in C. At any given target time each selected block touches only boundedly many spatial faces (count all orientations). Thus the matrix M of expected conditional covariances has row/column sums bounded uniformly, by summing both cyclic arcs. For any deterministic finite spatial coefficients alpha and temporal coefficients a_t,

    0 <= E Var(sum_t a_t h_alpha(t) | Q)
       <= C ||alpha||_2² sum_t |a_t|².                      (MD2)

This applies to the actual signed sum before taking the square, not individual normalized private covariances. It does not require the retained marginal to mix. No iteration of GH5 under a new effective measure. TG110 MC4–7 is stationary and does not directly supply a uniform moving periodic retained covariance.

For the TG122 exact generated g, and placements with cyclic separations >=2 after merging duplicates, CTW1 now gives the identity

    Var(sum a_t g_alpha(t))
      = Var(Q sum a_t h_alpha(t))
        + E Var(sum a_t h_alpha(t)|Q)
        - Delta_alpha sum |a_t|².                          (MD3)

The latter two terms are bounded in absolute value by C' ||alpha||² sum |a_t|²; keep their signs. If every assigned singleton link for the nonzero marks belongs to the eliminated union, then Q is a sub-sigma-algebra of every W_p, Qg_p=Qh_p, and their difference in MD3 is exactly E Var(sum a_t g_alpha(t)|Q)>=0. This extra guard may restrict the participating face orientations for a fixed-direction block family. Without it MD3 is still exact but no nonnegative private difference is asserted. Do not infer the contact Delta PSD for arbitrary link selections. If no admitted family, retain CTW1 directly.

## MD3. Dyadic allocation: private expenditure is not paid anew per scale

Choose stride s=b, m_l=2^l m0 for l=0,...,J. For l<J the signed F_l=A_(m_l)-tau_(m_l b) A_(m_l) uses d=m_l b and w_l=2+(2m_l-1)b<=T. All positions distinct with cyclic separation >=2 on this guard. Q commutes with time translation on the original periodic law because its inventory is all-time and invariant. For any stationary-in-time real or complex path sequence U (periodic stationarity suffices), A_(2m)(U)=(A_m(U)+tau_(mb)A_m(U))/2. Consequently

    Var(F_l(U)) = 4[Var(A_(m_l)(U))-Var(A_(2m_l)(U))].       (MD4)

The same holds for Qh and for (I-Q)h. This is exact Hilbert norm polarization, not independence. The conditional residual is orthogonal to Qh; MD2 bounds its initial average variance by C||alpha||²/m0. Define H_l=g_(m_l)(z^b) S_(m_l)(z^b), so H_l=m_l g_(m_l)(z^b)^2. Combining MD1 across scales gives

    D_nu sum_(l<J) H_l²
       <= sum_(l<J) ||Y_l||²
       <= sum_(l<J) Var(F_l(g))
       = 4[Var(A_m0(g))-Var(A_mJ(g))].

Using MD3–4, the last expression equals

    4[Var(Q A_m0(h))-Var(Q A_mJ(h))]
    +4[E Var(A_m0(h)|Q)-E Var(A_mJ(h)|Q)]
    -4 Delta_alpha (1/m0-1/mJ).                            (MD5)

Thus

    D_nu <= 4[Var(Q A_m0(h))-Var(Q A_mJ(h))
                    + C'||alpha||²/m0] / sum_(l<J) H_l².  (MD6)

The signed contact is explicit and only one private initial variance budget is needed. If Qg=Qh use directly the positive orthogonal residual of g and its initial bound. For single scale MD1 and MD3 can be used with s other than b. Every term is on the same actual original periodic law and physical clock; no repeated conditional surrogate generated action or missing complementary arc. All m and d must fit in the original bridge. The retained term is the exact loss between two successive scales' averages, not the whole static covariance, and equal-energy static contributions cancel.

## MD4. Remaining decisive calculation

Divide MD5 or MD6 by the actual D>0. A sufficient route is an upper bound strictly below one for this ratio, with a common positive ba nu on the selected physical calendar. Then use CTW5's q>=tanh²(ba nu/2)(1-R)_+. Private absolute budget is O(||alpha||²/m0), not a claimed o(D sum H_l²). The exact signed retained drop can be studied directly rather than requiring attenuation of every covariance separately. Neither TG110's stationary microscopic window nor TG113's direct generated Hessian tail controls propagation through retained chains at physical scales; neither supplies a relative late denominator. Two-state slow lambda_n=1-1/n², b=2n has q tending to zero. A time-constant retained mode cancels, but a genuinely near-static moving mode does not. B2/L5 remains OPEN. No full fixed-smear word/all-group promotion, same-H/source/trust unchanged. Both Clay flags false.

## Verification

Local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_matched_dyadic_transport.py: 15,459 exact rational assertions PASS, executed blob 8dbad71d0c1aa8e768664d3f24861a34cf061733. Diagonal spectral entry tests include unequal pads, both orientations, zero/equal multipliers, multiple widths and band thresholds; six finite periodic retained-phase/private-bit history laws test the contact and dyadic identities; five slow controls. No continuous Wilson integration, no local theorem-prover binaries, no kernel replay, no manual CI or master mutation. These finite controls do not prove GH2 or the uniform physical retained estimate.
