# TG115 — bidirectional signed two-wall response and original mixed Ward cancellation

14 December 2026. Johl Brown / DASHI, ChatGPT-assisted. Entry #1589 11b2d6e9063c41ebc0eee425be309fde950394ab. Continue [TG114 SM1–6](YMClayP408SeparatorMarkHessian20261214.md), [TG113 GH1–6](YMClayP408GeneratedColumnHessian20261214.md), [BC5/TG68/TG74](YMClayP408RetainedBridgeAmplification20261210.md) and P.63 raw separators. Inspiration: Brown's supplied affine acquisition report, [#1597 b4a801a0 exact kernel/image refinement](https://github.com/chboishabba/dashi_agda/blob/b4a801a0fcbbac365684012125eced256072a2b9/DASHI/Reasoning/AffinePacketQuotientAcquisitionExact.agda). This uses its consumer-relative bidirectional distinction principle, NOT its F3 finite-dimensional rank bound on the continuous Wilson carrier. Wilson, Phys. Rev. D 10 (1974) 2445, DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090; classical tower conditional covariance/cumulance, integration by parts, Hilbert adjoints and Cauchy–Schwarz. Original donor/JMD/meta-introspector/reviewer provenance retained. The source-specific mixed Ward combination below is a DASHI deduction; not a new general probability identity.

## BW1. Recombine the generated action before taking an absolute bound

Use TG68's literal real slice-multiplication marks on the complete original two-arc periodic raw Wilson law. Keep both spatial endpoint slices S and normalized Haar derivative labels e,f on opposite slices. Require both arcs longer than the original plaquette stencil and enough blank room for a wall between the two endpoint score supports. All derivatives are at fixed finite beta and cutoff. As in SM1, u=E[U|S], v=E[V|S], E=E_pi u², D=E_pi v², R=E/D when D>0, Phi=u²-R v². Let s^0,H^0 be the ORIGINAL score and Hessian and Q any intermediate literal retained inventory containing S.

The exact generated score s^Q=E[s^0|Q] and Hessian H^Q=E[H^0|Q]-Cov(s^0,s^0|Q) give by the conditional covariance tower

    H^S_ef=E[H^0_ef|S]-Cov(s^0_e,s^0_f|S).

On these separated endpoint link directions H^0_ef=0 identically: no original plaquette contains both. Hence H^S_ef=-C_ef(S), C_ef(S)=Cov(s^0_e,s^0_f|S). This holds on the original product-Haar representation of the full periodic law before gauge quotient, retaining all time links in their exact conditional integration. In particular

    E[(Phi/D) H^Q_ef]-E[(Phi/D) Cov(s^Q_e,s^Q_f|S)]
       = -E_pi[(Phi/D) C_ef].                               (BW1)

The direct induced Hessian and all earlier conditional scores are recombined exactly, not estimated separately. No inverse-polynomial denominator assumption, no TG113 decay constant, no approximate generated iteration is needed for this equality, even at moving late j. This does NOT control those two individual terms, other Hessian entries or their signed sum quantitatively.

## BW2. Two-sided wall packet carries the raw cross response

Keep one literal raw spatial wall on EACH periodic arc, outside the endpoint score stencils. Let M denote the two walls and W=(S,M). The original action is nearest-time in spatial slices, with temporal links allocated to their incident intervals; conditional on spatial wall links, the remaining interiors on either side of the walls have no common original action row. Equivalently one may condition all necessary raw boundary links on a padded wall, provided the separated score stencils are not cut. With S also fixed, the regions near the first and second endpoint are conditionally independent. Let A=s^0_e, B=s^0_f, a=E[A|W], b=E[B|W]. The original full conditional law of M given S is retained, including both return arcs. Then

    C_ef(S)=Cov(a,b|S)=E[(a-E[A|S])(b-E[B|S])|S].           (BW2)

All cross terms in each actual endpoint score are retained. This is valid for fixed deterministic linear combinations supported in the respective separated stencils. Conditioning only one arc would not establish the factorization. If a complete real slice contrast F is U or V, it is a SUM of terms supported in one private region or measurable on W, so Cov(A,B|W)=0 and cum(F,A,B|W)=0 by conditional independence and additivity. Conditional total cumulance (expand all three centered variables) therefore yields

    cum(F,A,B|S) = cum(m_F,a,b|S)
      +Cov(b,Cov(F,A|W)|S)+Cov(a,Cov(F,B|W)|S),             (BW3)

where m_F=E[F|W]. In the two-history pair formulation BW2 is equivalently half the expectation of the product of the two conditional prediction differences on independent wall completions at the SAME S. BW3 retains the conditional three-copy zeta consumer of TG114, including the two covariance corrections; replacing it by a cubic in predictions alone is incorrect. No conditional contraction of the wall distribution has been assumed.

## BW3. Joint signed covariance/cubic Ward identity

For the original additive literal slice contrasts F=U,V, D_e F and D_f F are S-measurable (zero except an endpoint placement); D_e D_f F=0. Since H^0_ef=0, the original SM6 differentiated conditional mean simplifies exactly to

    D_e D_f u = cum(U,A,B|S),   D_e D_f v = cum(V,A,B|S).

For general extended path insertions these derivative contact guards must be checked; they are not asserted by analogy. Put a_S=E[A|S], b_S=E[B|S], and use the endpoint probability pi with score s^S. Treat the scalar R as fixed in endpoint-coordinate derivatives. Mixed Haar integration by parts in the two distinct endpoint labels gives E_pi[D_e D_f Phi]=E_pi[Phi(a_S b_S-H^S_ef)]. Substituting BW1 and differentiating the squares gives the exact combined signed identity

    J_cov - 2 J_cub = 2 J_grad - J_score,                   (BW4)

where J_cov=E_pi[Phi C_ef]/D,
J_cub=E_pi[u cum(U,A,B|S)-R v cum(V,A,B|S)]/D,
J_grad=E_pi[(D_e u)(D_f u)-R(D_e v)(D_f v)]/D,
J_score=E_pi[Phi a_S b_S]/D.

This is a quantitative-target reduction: the joint combination on the left is now a first-derivative signed Gram and endpoint-score pairing on the right. It is NOT an independent bound on either J_cov or J_cub and not yet an identification of this Ward combination with the entire coupling derivative of R or the physical BC5 loss. The other literal response terms remain as in NS1/CS4 and the chosen physical route.

## BW4. Acquire only the signed covariance distinctions

If E>0 define p=u²/E, q=v²/D, the two normalized endpoint densities relative to pi. Set dmu=(p+q)dpi/2, h=(p-q)/(p+q) on their support (zero elsewhere). Thus mu is a probability, |h|<=1, E_mu h=0, and for ANY square-integrable endpoint response T,

    E_pi[(Phi/D)T] = 2R E_mu[h (T-E_mu T)].

In particular |J_cov|<=2R ||h||_L2(mu) sqrt(Var_mu C_ef). This removes every endpoint-independent common component, without estimating C_u and C_v separately, and requires no lower bound on D beyond positivity. The normalized tilt mu retains the exact conditional law of the interiors at each S. The variance is under this moving witness law, not the original-law GH5 estimate. For E=0 the signed pairing vanishes directly. Also ||h||²=(1/2) int (p-q)²/(p+q) dpi lies between H² and 2H², H²=1-int sqrt(pq) dpi, by factoring the difference of squares. No small affinity deficit is assumed.

For a declared finite inventory of scalar or matrix entries T of the complete BW2 conditional cross responses, let V be their centered linear span in L2(mu). Replacing h by its orthogonal projection onto V preserves every pairing exactly; the invisible subspace is V-perp, and the displayed bound sharpens with ||P_V h||. Cubic/gradient consumers with DIFFERENT weights must retain their own components, not divide by u or v at their zeros. Include the nonlinear products as actual consumer functions before forming a linear span. This is a consumer-relative exact quotient, not a physical state reconstruction.

The affine inspiration admits a precise Hilbert counterpart on explicitly represented finite feature carriers with the actual tilted metrics: for each arrow A_cd and its metric adjoint A_cd*, start with the declared consumer span V_c^0, enlarge simultaneously by all incoming images A_bc V_b and outgoing pullbacks A_cd* V_d. Every strict round increases total dimension, so finite-dimensional closure is reached in at most sum dim H_c strict rounds. At stability A_cd V_c subset V_d and A_cd* V_d subset V_c; hence A_cd V_c-perp subset V_d-perp and P_d A_cd=A_cd P_c. The least compatible visible family follows by induction, hence greatest jointly invisible family for these operator/adjoint preservation conditions. This is NOT the stronger A K_c=K_d predecessor-surjectivity law of #1597; no claim of invertibility, exact predecessor lifting of configurations, polynomial acquisition of the actual continuous conditional kernels, or shrinking norm of a retained mode. In infinite-dimensional bounded Hilbert carriers take closed span of all finite transported consumer words, with no finite stabilization guarantee. For conditional expectation arrows use a single consistent tilted joint law, not incompatible frozen metrics. Exact retention is separate from contraction.

## BW5. Slow witness obstruction and disposition

For the TG114 positive symmetric two-state transfer with eigenvalues 1, lambda_n=1-1/n², b=2n, zero outer pads, h_slice=diag(1,-1), R=(1-lambda_n^b)²/lambda_n^b ->0. In the configuration basis the second contrast matrix is diagonal and the first contrast matrix off-diagonal (reflection parity and the global spin flip, or direct multiplication). Their common endpoint squared densities p and q have DISJOINT supports, despite strict positivity of the unmarked transfer. Thus ||h||²_L2(mu)=1 exactly at every n. One cannot assume the two normalized mark laws become close, nor infer positive physical margin from exact quotient or bounded signed density. This is a local transfer countercontrol, not a Wilson counterexample.

BW1 removes separate direct-tail/late-denominator payment for the cross-endpoint recombination only. BW2–3 localize the remaining conditional score and cubic response to the actual two-wall packet, BW4 trades their specified joint combination for signed first derivative and endpoint-score terms, and the normalized consumer bound pays any exactly common endpoint-independent response. The uniform physical magnitude/sign of the varying conditional response (or signed first-derivative/score combination), full actual coupling-response linkage and common E_j>=delta_G D_j-o(D_j) remain OPEN. No new compulsory Hessian criterion. A0/C1/G1, reconstruction, general late normalization and V1/V2 remain separate. Both Clay flags false.

Verification: local OPENBLAS_NUM_THREADS=1 timeout 90s python scripts/check_ym_bidirectional_signed_cut.py: 996 exact rational assertions PASS, executed Git blob 283bbcc05127825238992fdf63e029eae47460fd. Twelve synthetic nonuniform nearest-neighbour periodic binary fixtures with two wall cuts, conditional covariance and complete total cumulance, source mixed derivative algebra, normalized signed weight, constant cancellation and variance bound; six exact physical-clock two-state BC5 controls with disjoint squared endpoint likelihoods. Synthetic nonuniform fixtures are not translation-invariant Wilson BC5 marks. Haar Ward identity is analytical, not verified by the discrete checks. Local two-anchor diagram rendered and inspected. No continuous Wilson integration, no kernel replay, manual CI or merge.
