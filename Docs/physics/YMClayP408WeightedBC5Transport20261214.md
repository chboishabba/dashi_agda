# TG116 — weighted two-wall score regression and bounded BC5 contrast certificate

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 4ae0fb646897a4dd03f3b230bbcaf92a3ea0d68f. Continue [TG115 BW1–5](YMClayP408BidirectionalSignedCut20261214.md), [TG114 SM1–6](YMClayP408SeparatorMarkHessian20261214.md), and [TG68, AZ2, BC5 and TG10–11](YMClayP408RetainedBridgeAmplification20261210.md). Brown's supplied weighted-lumpability discussion and #1597 affine packet work motivate the distinction between support, metric and physical transport. Classical finite Markov-chain lumpability (Kemeny and Snell, Finite Markov Chains, 1960), weighted orthogonal regression, Moore–Penrose inverse, Hilbert–Schmidt joint spectral calculus, Cauchy–Schwarz and Jensen are prior mathematics. Wilson, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090; existing donor/JMD/meta-introspector/reviewer provenance preserved. New DASHI weld: exact normalized two-wall first-order score receiver and a bounded dual lower certificate for the actual BC5 quotient, including noncommuting coarse/detail transport. No new compulsory spectral criterion.

## WT1. Weighted acquisition of the actual first-order consumer

Use TG115's original periodic two-wall packet W=(S,M), with original separated endpoint scores A=s^0_e, B=s^0_f, a=E[A|W], b=E[B|W], a_S=E[A|S], b_S=E[B|S]. All derivatives at fixed finite cutoff on the literal additive real slice marks F=U,V. Write m_F=E[F|W], m=E[F|S] and N_m=E_pi m². For N_m>0 put r_m=m/sqrt(N_m), z_m=(m_F-m)/sqrt(N_m), alpha=a-a_S, beta=b-b_S. Here beta in this paragraph denotes a centered score, not Wilson coupling. All conditional fibre inner products are under the actual W|S law. Differentiating the exact normalized wall integral at fixed literal wall coordinates gives

    d_m=(D_e r_m,D_f r_m)=k_m-c_m,
    k_m=E[(D_e m_F,D_f m_F)|S]/sqrt(N_m),
    c_m=E[z_m (alpha,beta)|S].                           (WT1)

The first term includes the original contact and private conditional response, not a frozen mark. In particular D_e m_F=D_e F-Cov(F,A|W) since D_e F is S-measurable, and similarly for f. The scalar N_m is fixed under endpoint-coordinate differentiation. No pointwise division by m is used, and a common law is used for both marks. The zero-numerator case E=0 is already a zero physical ratio (and need not normalize u).

Let A_S^feat: R² -> L²(W|S) send t to t_1 alpha+t_2 beta. The actual weighted Gram G(S)=E[(alpha,beta)^T(alpha,beta)|S] is shared by U and V. Even when singular, c_m belongs to its range: if G t=0 then t_1 alpha+t_2 beta=0 almost surely and t dot c_m=0. Hence the orthogonal visible score projection is

    P_score z_m = A_S^feat G^dagger c_m,
    ||P_score z_m||²_(W|S) = c_m^T G^dagger c_m <= E[z_m²|S].   (WT2)

Orthogonality proves this by testing against the two columns of A_S^feat. The conditional score span has rank at most two for one fixed pair of endpoint directions, irrespective of wall dimension; for a finite deterministic inventory retain its joint score span (rank at most the number of directions). Both marks' cross-response vectors are exactly preserved by this one metric projection. This is an observable receiver conditional on S, NOT a claim that acquiring the conditional moments on the interacting Wilson wall is inexpensive or that this fibrewise span is invariant under physical transfer. Keep k_m and endpoint scores as additional consumers. General path marks require the corresponding contact guard.

The precise connection to TG115 BW4 is

    2 J_grad - J_score
      = R [ W_u-W_v ],
    W_m = 2 E_pi[d_(m,e)d_(m,f)]
          - E_pi[r_m² a_S b_S].                         (WT3)

This is the original complete signed mixed Ward combination in normalized first-order coordinates. No denominator estimate beyond E,D>0 is used in the identity. It does not yet identify this mixed Ward combination with the full beta derivative of BC5.

## WT2. Actual discarded weighted detail budget

For any retained subpacket sigma field B0 between S and W, let P0=E[.|B0], the orthogonal projection in the original probability metric. It is also orthogonal conditional on S and for every endpoint-only positive tilt. The normalized wall covariance satisfies the exact identity

    c_m = E[(P0 z_m) P0(alpha,beta)|S] + delta_m,
    delta_m=E[((I-P0)z_m)(I-P0)(alpha,beta)|S].           (WT4)

The cross terms vanish by conditional orthogonality; no kernel lumpability hypothesis is required for this one-step conditional Gram identity. For a component alpha_e=alpha or beta,

    ||delta_(m,e)||²_L²(pi)
      <= E[Var(z_m|B0) Var(alpha_e|B0)].                (WT5)

Indeed the conditional cross covariance is bounded by conditional Cauchy, then conditional Jensen in the projection to S. Define d_m^c=k_m-E[(P0 z_m)P0(alpha,beta)|S], retain the same r_m,a_S,b_S, and use W_m^c obtained by substituting d_m^c in WT3. Since d_m=d_m^c-delta_m,

    |W_m-W_m^c|
       <= 2[||delta_(m,e)|| ||d_(m,f)||
             +||d^c_(m,e)|| ||delta_(m,f)||].           (WT6)

All these norms are on the original endpoint probability pi; z_m and d_m are already normalized. Thus the signed Ward error is at most R times the sum of these bounds for the two normalized marks, or use their exact signed difference before bounding. If the declared score features are B0-measurable, delta_m=0 even if the wall marks have large private variation. More generally the fibre projection WT2 preserves the pairings exactly without requiring a sigma-field representation of every score value. This is the correct weighted retained-detail budget; replacing the score Gram by unweighted edge support does not establish WT5. It does not furnish a physical-scale upper bound on these normalized variances or on the retained signed WT3 response. No separate uniform bound on an auxiliary wall kernel is made compulsory.

## WT3. Bounded physical forward/backward contrast and its dual

To link a weighted projection directly to physical BC5, return to the same original positive injective compact transfer K at finite cutoff, on the AZ2 admitted physical carrier. Let L0=K^b (b even, physical cell length b a), and J=H L0-L0 H, R0=L0² H+H L0²-2 L0 H. Include the actual outer pads l,r and common partition Z. Define Hilbert–Schmidt kernels

    X=K^(l+b/2) J K^(r+b/2)/sqrt(Z),
    Y=K^l R0 K^r/sqrt(Z).

Then ||X||²_HS=D_j, ||Y||²_HS=E_j. For literal slice marks this is TG68's exact endpoint isometry: f(S) maps to K^L(x,y) f(x,y)/sqrt(Z), L=l+2b+r, Z=Tr K^(2L), using the actual positive transfer kernel on its admitted quotient/reference space. If starting from raw spatial links restrict to the admitted gauge-invariant endpoint subspace. No identification of two arbitrary unrelated conditional metrics.

On HS define commuting positive operators L X=L0 X, R X=X L0 (R here denotes right transport, not the scalar BC5 quotient). Their bounded contrast C is defined by joint spectral calculus

    C_ij=(lambda_i^b-lambda_j^b)/(lambda_i^b+lambda_j^b),  |C_ij|<1.

No bounded inverse of L+R is assumed; the ratio extends to a bounded operator on HS because its spectrum has no common kernel by injectivity. Direct AZ2 matrix multiplication yields

    E_j/D_j = int 4 t/(1-t) d rho_X(t),
    t=C_ij², rho_X=|X_ij|²/D_j.                         (WT7)

In particular with x=X/sqrt(D_j), q=||C x||², Jensen gives

    E_j/D_j >= 4 q/(1-q).                              (WT8)

Here 0<=q<1, including exact degeneracies, and the unbounded function is integrated against the actual padded X spectral weights; its integral is finite by the actual Y norm. This is not the gap of the physical Hamiltonian replaced by an auxiliary Markov kernel. It is a direct sufficient lower certificate for the ORIGINAL BC5 ratio with full normalization, arbitrary admitted padding, and no fixed-j limit interchange. The operator C is not asserted to be Markov. For any HS test z with (L+R)z nonzero,

    q >= |<z,(L-R)x>|²/||(L+R)z||².                  (WT9)

Indeed (L+R)C=L-R and Cauchy–Schwarz. The supremum over all z equals q, since the self-adjoint positive injective L+R has dense range. This dual avoids applying an unbounded inverse; choose actual finite consumer tests and use the full weighted norm of their sum-transport. A test with certified lower bound c>0 supplies E_j/D_j>=4c/(1-c) directly on that calendar. No such uniform Wilson test has yet been acquired. Small q alone does not imply small E_j/D_j, because the multiplier in WT7 is unbounded near t=1.

## WT4. Approximate weighted commutation is enough on one witness

Let P be any orthogonal retained projection in HS, Q=I-P, transported by the above endpoint isometry if defined as a conditional projection in the original periodic endpoint metric. Orthogonal projections P0 on W require their induced endpoint counterpart to be specified; do not identify them by name alone. The exact form splitting is

    q = ||C P x||²+||C Q x||²+2 Re <P x,C² Q x>,
    P C² Q = [P,C²] Q.                                (WT10)

In particular positive lower floors g_c,g_d for the two restricted C² forms and an absolute cross norm epsilon give q >= g_c||Px||²+g_d||Qx||²-2 epsilon||Px||||Qx||. If both floors positive and epsilon<sqrt(g_c g_d), this gives a positive floor equal to at least the smaller eigenvalue of the 2-by-2 symmetric matrix with diagonal g_c,g_d and off-diagonal -epsilon. Exact commutation makes the cross zero. This is the analogue of Brown's weighted Dirichlet split, now on the actual bounded BC5 contrast. Unlike a Markov Dirichlet form, the null space of C² contains all equal-energy transitions, not merely constants; sector-floor hypotheses must be applied on the admissible witness domain, including their leakage into this null space. No floor on all mean-zero endpoint functions is claimed.

A weaker witness-only receiver needs no discarded-sector floor: set eta=||P C Q x||. If ||P C P x||>=k||Px|| on this witness, then

    q >= ||P C x||² >= (k||Px||-eta)_+².               (WT11)

Here eta=||[P,C]Qx|| and only the actual normalized discarded component enters. Thus a retained weighted mismatch surviving leakage is enough for the original physical margin via WT8; exact Wilson lumpability or a uniform detail gap is unnecessary on this route. On the usual stationary single-slice Markov carrier exact strong lumpability is equivalent to invariance of block-constant functions and, by reversibility, commutation with the conditional projection. This fact alone does not identify that projection with the periodic endpoint P, or bound its C-commutator. If a stationary slice quotient is used, the Perron conjugation and endpoint kernel isometry must both be respected.

## WT5. Negative control and disposition

Take a product of two positive reversible two-state chains with nontrivial eigenvalues lambda_n=1-1/n² and 1/2, and retain the first bit. The full chain has complete support and exact strong lumpability; the detail gap is at least 1/2. The retained first-bit mode nevertheless has eigenvalue lambda_n. For H equal to the first-bit sign multiplication, BC5 transitions have energy ratio lambda_n (the second bit is a spectator). On b=2n and a=1/n the actual ratio is (1-lambda_n^b)²/lambda_n^b ->0, even with exact commutation and a positive detail floor. This is a finite transfer control, not Wilson gaplessness. It excludes promotion from weighted lumpability alone.

WT1–6 supply the exact normalized first-order response and a conditional two-wall detail budget with rank-deficient weighted score acquisition. WT7–11 supply a direct original BC5 bounded dual certificate and weaker witness-only transport requirement, independent of the not-yet-proved complete coupling-response linkage of BW4. The actual uniform Wilson visible mismatch, relative discarded leakage (or direct dual test), and physical common B2/L5 margin remain OPEN. The quantitative WT5–6 wall payment and linkage of BW4 to the full coupling derivative also remain open on that alternative. No new compulsory criterion; original P.408/thermal routes remain. A0/C1/G1 and reconstruction/independent acceptance unchanged. Both Clay flags false.

Verification: local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s python scripts/check_ym_weighted_bc5_transport.py: 2,566 exact rational assertions PASS. Executed Git blob 1ae2d1206386627b0a368a55ddc1e84f3d28759d. 24 nonuniform score fibres (including rank-deficient cases), four subpacket partitions per fibre, 64 spectral padding/cell fixtures (zero D skipped), arbitrary noncommuting orthogonal projections, exact dual certificate including the attaining finite test, five product-chain slow modes. This tests finite algebra, not continuous Wilson integration, endpoint Ward integration or uniform physical estimates. Lean scalar source only; Lean/Agda executables unavailable. No manual CI or master mutation.
