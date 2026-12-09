# P.23 — normalized conditional-pair action overlap into the physical retained window

7 December 2026. Johl Brown / DASHI, separate JMD/meta-introspector provenance retained. Entry #1557 b6dae67279bbe5567cfa7d65d0b48fcfdfab6c86. Follow the selected-actor completion plan B1/B2, not an additional Clay terminal. Reopen literal original stationary transfer §§2,7,11,12,17,18, original local charged swaps P.12–13, P.14 crossing obstruction, P.20.2 normalized local first moment (already present, not a new proof here), P.20.5, P.21 and P.22. Master search and existing Schur owner used; no new continuum or alternate physical transfer. Ordinary conditional-expectation/data-augmentation covariance identities (Liu, Wong, Kong, Biometrika 81 (1994), 27–40, doi:10.1093/biomet/81.1.27), Hellinger/Bhattacharyya affinity, Cauchy–Schwarz/data processing and standard tree gauge fixing are prior mathematics. Wilson/Lüscher/Bałaban, BBLR P.22, reviewed October donor and native DASHI charged-swap and projection owners retain attribution. The specific normalized two-ended pair-action comparison and its retained-window weld below are the DASHI derivation. No claim of independently audited donor, new physical mass or formal kernel acceptance.

## 1. Actual conditional posterior refresh, not a new time dynamics

At finite cutoff and spatial volume, take the original stationary physical Wilson path from -b to b, with actual temporal links retained. X=X_0 has stationary boundary law pi; Z=(X_-b,X_b) are the original full bounding slices. For a gauge-invariant retained readout C=C(X), disintegrate pi=integral nu_c d pi_C(c). Given X=x, denote the conditional law of the full remaining history (including bounding slices and temporal links) by L_x; lambda_x is its Z-marginal. At finite cutoff the original positive compact Wilson path density and ground-state weight give positive endpoint densities against product Haar, so lambda_c=integral lambda_x d nu_c(x) dominates them. No uniform lower density assumed. Use the original raw-link carrier and gauge-invariant physical f; conditioning on full raw endpoint slices is legitimate on that same law. Write k_x=d lambda_x/d lambda_c. Then the posterior law of X given c,z is k_x(z) nu_c(dx). Define

    R_c(x,y)=int k_x(z) k_y(z) d lambda_c(z).

Tonelli and conditional variance prove the exact identity

    V(f)=E Var(f(X)|C,Z)
        = (1/2) int d pi_C(c) int nu_c(dx) nu_c(dy)
                     R_c(x,y) |f(x)-f(y)|².              (P.67)

The unweighted pair form (R=1) equals ||(I-E_c)f||². This is an identity of conditional resampling forms; not a physical Markov evolution or a coarse Markov assumption. By P.21's actual two-ended predictor, if f is normalized and in H_a spectral band [0,m], where H_a=-a^-1 log P on the actual stationary physical space, then

    V(f) <= E Var(f(X)|Z) <= tanh(ab m).                  (P.68)

This uses enlarged conditional information (C,Z), so no new product/independence premise.

## 2. Same-retained pair swap: normalization cancels at the correct level

For x,y in the same actual retained fibre, draw two independent full conditional histories gamma~L_x, gamma'~L_y. This is conditional independence given x,y, not unconditional independent original replicas. Let J=L_x tensor L_y. Let S_{x,y} be a measurable involution on their non-middle coordinates, preserving the actual product reference Haar, fixing x,y, and exchanging the two Z observations. For chart-based maps this requires a genuine exact inverse and Jacobian (or use the Radon–Nikodym form including the Jacobian); do not assume a partial switch exchanges the full bounding slices. Require the pair rule to be equivariant under replica exchange so the following tail is symmetric. Let Delta be the logarithm of the original pair-density ratio log(dJ/d(S_*J)) at the original pair. Under a Haar-preserving involution, Delta is the change of the sum of the actual negative log unnormalized source weights under S. Both conditional normalizers, one for x and one for y, cancel exactly. All boundary h factors, spectators and both time arcs retained.

By Cauchy–Schwarz with lambda_c probability measure,

    R_c(x,y) >= (int sqrt(k_x k_y) d lambda_c)².

The latter equals the Hellinger affinity between lambda_x tensor lambda_y and lambda_y tensor lambda_x. Projecting J and S_*J to the two Z observations cannot decrease affinity (Cauchy–Schwarz on fibres). Therefore

    R_c(x,y) >= E_{J} exp(-Delta/2).                     (P.69)

In particular, E_J exp(-Delta)=1, but no upper tail or inverse normalizer bound follows merely from that equality. For any L>=0, t=exp(-L/2),

    R_c(x,y) >= t Pr_J(Delta<=L).                         (P.70)

This is a pair-level normalized overlap lower bound, not a worst-exterior minorization. It pays no separate ratio of partition functions or unconditional rare-event substitution.

### An actual source map and its signed original row cost

The literal full swap of ALL non-middle variables (including both temporal link sets at the middle, and the full bounding slices) is a Haar-preserving involution satisfying the hypotheses. Since x,y stay fixed, all middle-only spatial action rows are unchanged; all rows off the middle and endpoint h factors swap between the two copies and cancel. The only changed rows are the original temporal plaquettes incident on the middle spatial links, on both sides.

More generally use the existing local rooted tree chart: for each middle boundary x choose its deterministic middle-site gauge g_x (root identity for each chosen tree). Apply this gauge at time zero to the histories, leaving outer endpoint gauges untouched; the transformed middle field is tilde x, and only the temporal links incident on that slice are transformed among the non-middle coordinates. Swap all transformed non-middle histories, then undo g_x or g_y in the respective target copy. With fixed x,y these translations/inversions of compact group factors preserve product Haar, and conjugation of the ordinary swap by these two fixed gauge maps is an involution with the same endpoint exchange. All original action and endpoint weights are gauge covariant. This uses rooted gauges as a reference for the pair geometry, not a quotient replacing the physical measure. Tree links agree (identity); additional retained links agree only if the actual readout and common root frame force literal equality. Arbitrary equality of a gauge-invariant readout does not imply equality of raw non-tree coordinates. No claim of measurable global smooth gauge on every orbit; fixed-tree gauges are explicit.

For a changed temporal plaquette on either side, orient cyclically/conjugate so its deficit has the form s(x_e A_e)=1-Re tr(rho(x_e)rho(A_e))/d_rho. Here A_e uses the actual non-middle variables, with the aligned gauge. Write d_e=||rho(tilde x_e)-rho(tilde y_e)||_HS/sqrt(d_rho); use the same normalized norm for A and A'. The exact signed pair action change on this row is

    Delta_{e,side}= beta Re tr[(rho(tilde x_e)-rho(tilde y_e))
                                  (rho(A_e)-rho(A'_e))]/d_rho,

hence

    |Delta_{e,side}| <= beta d_e ||rho(A_e)-rho(A'_e)||.   (P.71)

This is bilinear in two differences. It vanishes identically where aligned middle links agree, regardless of the size of the exterior. Since rho(A)=rho(tilde x)^* rho(U) for the actual temporal plaquette U=tilde x A, the triangle/unitary norm bound gives

    |Delta_{e,side}| <= beta d_e(d_e+sqrt(2s(U))+sqrt(2s(U')))
                     <= beta(2 d_e²+s(U)+s(U')).         (P.72)

The second step is two Young inequalities. It is valid for every faithful unitary representation and compact simple G at finite cutoff; no globally convex group chart or local gradient escape rate. A fixed contractible relative tree patch with explicit original plaquette fillings (P.12–13) can bound d_e² by a finite multiple of its actual spatial plaquette deficits in the two histories; keep true overlap multiplicity. This gives a real local component cost bound and no cost on exactly matched middle coordinates. The P.14 crossing-cylinder obstruction still applies: for arbitrary same-C pairs differing on extensive support, the full swap cost may grow with volume. Do not use this raw cost as a uniform whole-fibre L. Need actual relative localized transport/signed cancellation or weighted crossing comparison on the remaining support; if a local swap does not exchange the specified Z, P.69 for that Z is not available. One may refine C to condition on a single component and use a genuinely proved relative tensorization/frame or path comparison; no claim of those aggregate constants. New equation (P.72) is an action bound, not a proof of the required normalized tail estimate.

## 3. Relative spectral risk: consume P.20–21 without an unweighted probability mistake

Let the full pair experiment consist of c, x,y independently from nu_c, then histories from L_x,L_y. Define the actual normalized-state tail

    r_L(f)=E[1_{Delta>L}|f(x)|²].

Use (P.67),(P.70); on the bad event, |f(x)-f(y)|²<=2(|f(x)|²+|f(y)|²), and replica symmetry makes the two contributions equal. Thus

    t ||(I-E_c)f||² <= V(f)+2t r_L(f).                  (P.73)

For normalized f on the actual low band,

    ||E_c f||² >= 1-2 r_L(f)-t^(-1) tanh(ab m).           (P.74)

Only one relative weighted tail budget is needed. No pointwise uniform posterior minorization, gradient gap, or globally small exterior-information operator is demanded. The square-root likelihood weight and original conditional pair construction are essential. An unweighted pair probability cannot replace r_L.

Explicit weld to already-paid exceptional sectors: let A be a dense or surface-excess union event in the fixed physical window from P.20.5/P.21, with conditional probability <=p given its common exterior F_U. If the actual chosen retained C is measurable in F_U (e.g. the free interior does not alter its literal retained variables; prove this for a proposed chart), then Pr(A|C)<=p by tower. First-copy weighted probability is <=(sqrt(p)+sqrt(tanh(ab m)))² by P.21. Second-copy probability weighted by |f(x)|² is <=p: given c, the second history is independent of x and its marginal is the original path law conditioned on C=c. Thus

    E[1_{A(gamma) or A(gamma')} |f(x)|²]
       <= (sqrt(p)+sqrt(tanh(ab m)))²+p.                 (P.75)

If the retained readout is NOT exterior-measurable, this second-copy bound is not supplied by P.21; it must be proved by a separate relative estimate or retained as part of the actual tail. In particular do not assume an averaged nonlinear retained chart has this property. This handles the cross-weight in the pair experiment rather than applying the first-copy estimate twice incorrectly.

For fixed local contractible witnesses, P.20.2 already proves uniform normalized first coupling-action moments on actual spatial translation eigenstates, after comparing physical time offsets in the growing microscopic cube. Use that result for first-copy fixed support terms of P.72 (Markov tail at fixed witness inventory). It does not give a second-copy moment weighted by f(x)² on a same-C pair, or uniformly control an extensive or growing witness inventory. On the remaining thin/mixed components and neutral retained modes the exact open source task is an optimized admissible pair map and/or relative overlap comparison with limsup r_L(f)<=epsilon<1/2 for a FIXED L on the normalized collapsing band (or sufficient equivalent form). If Delta>L is covered by the P.75 union plus a residual thin/mixed event, only the latter normalized tail must be paid. If no cost-uniform map exists on whole fibres, use the relative component strategy with actual coverage or direct periodic signed P.45. No arbitrary full-support swap or deterministic local-path measure domination asserted.

## 4. Joint retained-window cut with an explicit physical threshold

Use P.15/P.21 on the SAME C and actual physical T=P^B, aB->tau>0. For N>=2 let W_N(T)=I+2 sum_{j=1}^{N-1}(1-j/N)T^j. If E_c W_N(T) E_c<=M E_c, then for normalized f in the low band P.58 gives ||E_c f||²<=M/w with w=W_N(exp(-aB m)). Combine with (P.74):

    1 <= 2 r_L(f) + t^(-1) tanh(ab m) + M/w.           (P.76)

For a putative collapse sequence m->0, with ab bounded, fixed L and common M,N, a sufficient contradiction is limsup r_L(f)<=epsilon and

    2 epsilon+M/N<1.                                     (P.77)

No intermediate alpha selection or separate full conditional gap. It is enough to rule out actual translation eigenvectors in the putative collapsing band (symmetries commute with P), if the normalized tail is only proved on those; still keep the retained window on the same C for those witnesses, and use the appropriate selected limit attachment.

For a quantitative finite-cutoff certificate, if r_L(f)<=epsilon on the band of energies <=m, assume 2epsilon+M/N<1 and write margin d=1-2epsilon-M/N>0. For every x>=0, 1-e^-x<=x, so

    w >= N - (N²-1) aB m/3.

Also tanh(ab m)<=ab m. If the actual uniform half-window ab<=tau_0, slab duration aB<=tau_1, choose

    m_0=min(t d/(4 tau_0), 3 N d/[4 (N²-1) tau_1]).

If these hypotheses hold throughout that band, any normalized band vector with m<=m_0 gives M/w <= (M/N)/(1-d/4)<=M/N+d/3 (M/N<=1, 0<d<=1), and t^-1 tanh<=d/4, contradicting P.76. This is a conditional physical floor, no numeric m_0 asserted on Wilson. It makes explicit which strict positive margin is needed. The first physical duration tau_0 can be chosen independently of the retained window duration tau_1 but both estimates must refer to the same law and readout.

The actual retained window M<N remains a nonperturbative requirement: P.73 does not make it true, and the massless retained and hidden-mode controls remain. Stationary low-band exclusion still needs the exact selected order weld if using this path. Direct literal periodic P.45 remains primary if it avoids that mismatch; no auxiliary BP or stationarity substituted. P.22 fixed-physical BBLR split and squared leakage are independent alternative tools. A/C reviewed same witness retained, actual OPE replay/native correspondence and trust scope separate. Both Clay flags remain false.

## 5. Execution and scope

scripts/check_ym_conditional_pair_overlap.py executed locally under OPENBLAS_NUM_THREADS=1 timeout 90s: 52716 exact Fraction assertions PASS. Local git hash-object eb315ffbf940e9e87c53b8fbe56f2cf70c86bc15 (readback verified by commit). Four exact positive reversible finite group-walk transfers, actual two-ended conditional laws, four retained partitions, complex finite vectors, conditional posterior-pair equality, swapped normalized density affinity, marginal data-processing Cauchy–Schwarz, normalized risk inequality, retained-window comparison and window polynomial bound. Initial harness error due to empty sum integer division producing float; corrected Fraction seed and reran. No continuous Wilson Haar numerical integration, actual tuned L or epsilon or M, selected order correspondence, independent analytic validation, Agda/Lean kernel acceptance or CI. Existing BalabanP33EffectiveSchurGapStepExact extended with denominator-free proof bodies, not new postulates or proof-level promotion. No merge/master write.
