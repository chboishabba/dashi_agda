# TG160 — Collective Wilson columns and the original signed midpoint Gram

14 December 2026 · Johl Brown / DASHI, ChatGPT-assisted. Entry [PR #1589](https://github.com/chboishabba/dashi_agda/pull/1589) d0367a969de326de07632ebd95d5b6e2f7814897. Continue the actual B2/L5 obstruction of [TG159](YMClayP408LocalActorCrossings20261214.md), not a new phase observer or a new mandatory criterion. Reuse [TG112](YMClayP408AllTimeColumnSoft20261213.md), [TG113 GH1–6](YMClayP408GeneratedColumnHessian20261214.md), the original [P.408 transverse.1–3](YMClayTerminalFixedSmearUrsellCylinder20261208.md), [TG143 TB1–5](YMClayP408TerminalBandCut20261214.md), [TG145](YMClayP408LocalAcceleration20261214.md), [TG152](YMClayP408MidpointVirial20261214.md), [TG154](YMClayP408PerronRowOccupation20261214.md) and [TG155](YMClayP408MixedRowThermalFold20261214.md). The uniform original Wilson moment, forest switch and nonincident family hypotheses are inherited at their exact admitted scopes. Keep the original attribution and source policy. Classical ingredients: Doob's L^p maximal inequality (J. L. Doob, Stochastic Processes, 1953), martingale difference orthogonality, conditional expectation, Cauchy–Schwarz and ordinary finite telescoping. Physical source: Wilson DOI 10.1103/PhysRevD.10.2445; Lüscher DOI 10.1007/BF01614090. New DASHI weld: a collective annealed private-column estimate with a common variance budget and a rare-event fourth-moment budget; localization of collective generated marks with their actual exterior marginal; transport of the complete signed midpoint Gram. No separate stationary-to-periodic interchange, claim of new Yang–Mills gap, or independent proof acceptance.

![Visual proof: same original clock, one switched block at a time, retained exterior interaction](figures/YMCollectiveColumnWeld.svg)

## CW1. Orthogonal hybrid decomposition on the original pair law

Work at finite original nonaliased periodic cutoff. Select m deterministic nonincident coupled column blocks B_j as in transverse.1–3 and GH1, with complete retained exterior sigma field Q and exact normalized original law mu. Given Q the complete histories of the selected blocks are independent; each block keeps all its internal interactions. Do not replace the original marginal of Q by a product. Write P_Q for conditional expectation. Let F,G be the complete real or complex marks supported in disjoint temporal intervals, with their actual retained dependencies. Use the Hermitian covariance. Choose at least K admitted nested switches for each block with both periodic blank arcs present. All marks below are finite-cutoff bounded, or integrable at the moments stated for the covariance theorem.

Reveal whole selected block histories in a deterministic order: F_j=E[F|Q,X_1,...,X_j], F_0=P_Q F, F_m=F. Put d_j F=F_j-F_(j-1), similarly for G. These are martingale differences, and the cross terms for distinct j vanish conditional on Q. Given Q take two original independent copies X,Y. Retain the first-copy prefix in both evaluations and set

    d'_j F = d_j F(Q,X_1,...,X_(j-1),Y_j),
    Delta_j F = d_j F-d'_j F.

Future histories have already been integrated in F_j with their exact conditional law. In particular the current-block variable in d_j F is used only in F's original temporal support: conditional independence given Q makes the averaging independent of the current history. The corresponding assertion holds for G. The exact identities are

    Cov(F,G|Q) = sum_j E[d_j F conjugate(d_j G)|Q]
               = (1/2) E_pair[sum_j Delta_j F conjugate(Delta_j G)|Q],
    E_pair sum_j |Delta_j F|² = 2 ||F-P_Q F||_2².             (CW1)

The second line uses the shared first prefix and conditional centering. No independence of F and G, nor of their past prefixes, is asserted. For each j, freeze the first prefix and apply the original signed switches to that block alone. The other blocks are conditional spectators. The magnitudes of the two mark differences are invariant under the switches, and their signed product reverses exactly as in GH1. Taking conditional covariance absolute values after conditioning on Q and the prefix and then integrating yields

    E |Cov(F,G|Q)| <= (1/2) E_pair sum_j |Delta_j F Delta_j G| P_j,  (CW2)

where P_j is the original GH1 orbit factor for block j. Both whole-copy marginals in this expectation are the original Wilson law. In particular the original action moment bound applies to the orbit costs, not to a synthetic law of hybrid marks.

## CW2. One variance budget and one rare-event budget

Let R be an upper bound for the actual GH1 constants R_j=8 b_j(4 J W_j+1)/theta, where W_j is block width (number of columns) and b_j its weighted forest congestion; J,theta are the original admitted moment constants. Choose K switches per block. The transverse.1–2 calculation gives a bad event for block j of probability at most exp(-K); outside it P_j<=alpha=exp(-K exp(-R)). Let Bad be the union, p=min(1,m exp(-K)). This is an ordinary union bound on the original pair law; no independence of these events is needed. The split is made AFTER the signed orbit estimate (CW2), not inserted into its signed integration. On the good event apply Cauchy–Schwarz to the sum and then to the pair expectation. The contribution is at most

    alpha ||F-P_Q F||_2 ||G-P_Q G||_2.

It is important that there is no factor m here even when a mark depends collectively on every selected block.

For the rare term use the fourth-moment budget of the entire mark, not the sum of norms of constituents. For F write L=||F||_4, S=sum_j |d_j F|² and A=sum_j E[|d_j F|²|Q,X_<j]. Let M_*=max_j |F_j|. The exact real square telescoping identity, also for complex F using real parts, is

    S = |F|²-|F_0|² -2 Re sum_j conjugate(F_(j-1)) d_j F.

The last sum is a martingale, whose second moment is bounded by E(M_*² S) using orthogonal increments. Doob's L4 inequality gives ||M_*||_4<=4L/3. Thus

    ||S||_2 <= 2L² +(8/3)L sqrt(||S||_2),
    ||S||_2 <=16 L².

For L=0 the claim is immediate; otherwise the scalar quadratic inequality gives the displayed conservative constant. Also ||S-A||_2²<=sum_j E|d_j F|^4<=||S||_2², hence ||A||_2<=2||S||_2. For S'=sum_j |d'_j F|² use the filtration revealing both copies in order, sharing Q. The same predictable second moments A occur because Y_j given Q and both earlier prefixes has the original block law. Conditional fourth moments agree with the corresponding first-copy increments after integration. Hence ||S'-A||_2<=||S||_2 and ||S'||_2<=3||S||_2. Pointwise

    S_Delta=sum_j |Delta_j F|² <=2(S+S'),
    ||S_Delta||_2 <=128 ||F||_4².                         (CW3)

Use Cauchy–Schwarz first in the block sum and then on Bad, with CW3 for both marks. This proves the collective original-law estimate

    E |Cov(F,G|Q)|
       <= alpha ||F-P_Q F||_2 ||G-P_Q G||_2
          +64 sqrt(p) ||F||_4 ||G||_4.                   (CW4)

It is an annealed estimate for actual collective marks, not a worst-frozen-exterior operator norm. It removes the old TG112 small beta/log(1/a) slope requirement from this particular private term, conditional on the stronger inherited original all-set moment and switch geometry. The block count occurs only inside the rare probability; neither m independent phase estimates nor an independent product exterior has been assumed. On a mesh-first physical separation with polynomially many blocks and polynomially capped complete mark norms, R<=q log(1/a)+O(1) for some q<1 suffices when K>=c/a. Uniformly fixed W,b is a particular case. No claim for arbitrary growing blocks with unbounded congestion.

## CW3. Collective generated marks with a local exterior window

Let H denote the actual sub-sigma-field of Q on a temporal window containing F's entire support and padding r on both sides. Retain all exterior arguments of the switches in that window, including the requisite paths and boundary rows of transverse.3. Sample two complete original histories independently conditional on H. Their Q exteriors may differ outside H but agree within the window. Let Z be the sign, or unit complex phase, of P_Q F-P_H F (zero at zero). The tower and conditional pair identity give

    E|P_Q F-P_H F| = E Cov(F,Z|H)
       = (1/2) E_pair[(F(X)-F(Y)) conjugate(Z(X)-Z(Y))].

At the common local exterior replace the selected blocks of Y by those of X in order, telescoping F(X)-F(Y) exactly. A single hybrid difference uses first-copy earlier blocks, second-copy later blocks and the two current-block values. The common-local-exterior switch of transverse.3 can act on this current block: all affected spatial and temporal rows lie in the admitted common exterior window, other selected blocks are nonincident and unchanged, and the mark difference reverses sign with invariant magnitude. The test Z depends only on the exterior and is unchanged. No hybrid action is used for a moment estimate. For bounded F, use the genuine bound B_F=||F||_infinity on its entire original raw configuration domain. The term's two differences have absolute product at most 4 B_F. The original pair orbit inequality with K_loc nested admissible switches in the window therefore gives

    ||P_Q F-P_H F||_1 <=2 m B_F Psi(K_loc),
    Psi(k)=exp(-k exp(-R))+exp(-k).                       (CW5)

Here a factor m is harmless on polynomial spatial volume. This extends the common-local-exterior estimate to arbitrary collective bounded marks across the family; it does not identify conditional laws with different exteriors. Conditional means remain actual generated functions with all partition weights. Choose r=ceil(a^(-gamma)) with q<gamma<1 on the preceding calendar and K_loc>=r-O(1) for the admitted forest switch. The error is superpolynomially small at fixed physical scale; ar->0. In particular no physical-width deletion is asserted. If the window crosses a reflection seam, this localization does not automatically give a positive-half representative; choose strictly interior padded placements instead.

## CW4. The actual signed midpoint and BC5 Gram, on the same normalization

On the TG145 original calendar l,r>=1, L=l+r+2 and Z=Tr K^(2L), retain the actual local two-step marks for the velocity V, acceleration A and complete mixed virial row M of TG154. In this paragraph r is the original right pad, not the CW5 window radius. For a two-step mark f let B_f denote its signed original two-step integral kernel including all temporal gauge frames and magnetic half-weights, and X_f=K^l B_f K^r/sqrt(Z). Then

    <X_f,X_g>_HS = Tr(B_f* K^(2l) B_g K^(2r))/Z.          (CW6)

It is the reflected expectation of the original two insertions, separated by both blank arcs. TG145's velocity mark is (h(x)-h(y))/2, acceleration h(x)+h(y)-2h(z), and TG154's entire mixed row G_h can be placed on the second of the two original rows, giving B_M=K K_(G_h). Use the complete signed remainder mark A-M for B_F=B_A-B_M. No division by an independently normalized row measure, no separate absolute value of constituent Perron terms. The reflected adjoint orientation is mandatory for complex marks. Consequently the original signed Gram satisfies, among other identities,

    ||A||²=||M||²+||F||²+2 Re <M,F>,
    <V,A>=<V,M>+<V,F>.

For F_1,G_1 any such two separated actual raw marks (or a signed linear combination of the complete local inventory), choose local exterior windows H_1,H_2 on the original two respective halves. From the exact total covariance, CW4 and CW5,

    |E[conjugate(F_1) G_1] - E[conjugate(P_H1 F_1) P_H2 G_1]|
       <= alpha ||F_1-P_Q F_1||_2 ||G_1-P_Q G_1||_2
          +64 sqrt(p) ||F_1||_4 ||G_1||_4
          +4 m B_F1 B_G1 Psi(K_loc).                    (CW7)

Use the same symmetric all-time family and reflected windows for the two reflected marks, strictly inside the original reflection planes and with all complete stencils admitted. The localized exterior functions are gauge invariant for invariant marks since conditioning fields are gauge-stable. Original reflection positivity then applies to this localized reflected Gram. Neither the entire all-time conditional means nor a separately normalized generated action have been asserted reflection positive. The localized Gram uses the original measure; its mark support has expanded by the admitted window, not a claim of the same two-step width. For fixed positive physical outer blanks and polynomial caps on complete calibrated mark norms, every CW7 error is superpolynomially small mesh-first. In particular the original RO4 fixed-loop row bound and any polynomially capped admitted signed synthesis can be used for the whole mixed row and the remainder. All polynomial physical stencil rescalings, including b² and b^4, are permitted. This is a forward computation of the surviving exterior Gram of the full signed midpoint, not just of individual local responses. It does not give a sign for <M,F> or a uniform lower bound on the retained Gram.

For the original BC5 slice mark H, use N=2(u+v+2b), t=2v+2b and C(s)=Tr(K^(N-s) H K^s H*)/Z. Direct spectral expansion gives

    D=C(t-b)-2 C(t)+C(t+b),
    E=C(t-2b)-4 C(t-b)+6 C(t)-4 C(t+b)+C(t+2b).           (CW8)

All placements must have positive separated blanks on both arcs to use CW7. For a wider path insertion, use its own actual blank calendar and width, not a slice identity. If e bounds the individual CW7 pairing errors, the corresponding original D and E differ from the localized retained signed combinations by at most 4e and 16e respectively. Do not assert positivity of arbitrary retained signed differences without the relevant spectral/physical representation. For the matched reflected midpoint Gram use CW6 and the admitted reflection-positive placements instead. On a TG143 mesh-first backward witness with its admitted nonzero fixed compact mass, the errors vanish before the late limit. A moving D tending to zero faster than the error is not controlled by an absolute bound alone. All clocks, common normalization, relative-energy tilt, low absolute and mixed bands remain those of the original source.

## CW5. Soft form without the worst-exterior slope; exact remaining obstacle

Repeat the selected column geometry through time so the exterior projection commutes with the actual history shift U. For a complete slice mark f, put r_f=(I-P_Q)f on the original periodic history. CW4 at the two placements and contraction of the projection imply

    (1-alpha)||r_f||²
       <= (1/2)||f-U^d f||² +64 sqrt(p) ||f||_4².          (CW9)

This is a periodic history form, without a substitute stationary trace. On the separately admitted original stationary history with the same conditional product and uniform switch moment estimates, the identical calculation gives the right-hand first term <f,(I-T^d)f> with the actual stationary transfer T. For a low-energy vector in [0,E_0] with polynomially bounded relative L4 norm and d of order a^(-gamma), q<gamma<1, this makes its relative private variance tend to zero. It is NOT a uniform L2 operator estimate on arbitrary spectral subspaces lacking that moment bound. No stationary admission is inferred from a periodic limit. This extends the type of TG112 form control to the actual annealed mark class on the stated stronger switch calendar.

The complete private conditional part and remote temporal dependence of a nonincident selected family have now been paid at this scope; the same-original-measure signed midpoint Gram has a localized exterior representative up to the stated mesh-first error. The generated exterior law itself retains the actual interacting partitions. A second elimination cannot apply the same original Wilson forest theorem to that generated law merely by naming another color. Existing TG113 GH5–6 controls its direct long-temporal Hessian response, but not the propagation through chains of near-temporal and spatial interactions. In particular an arbitrarily slow retained common mode can have exactly zero private innovation; TG112/TG159 countercontrols still apply. There is no physical gap lower bound from this calculation. The P0 remains the coherent signed retained response at the calibrated physical clock (TG143 TB3), or the original direct P.408 producer. A common strict relative margin on the actual signed Gram, not more phase, conditional norm, or raw variance refinement, is the next physical payment.

## Verification and provenance

[Python/SymPy checker](../../scripts/check_ym_collective_column_weld.py): local OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 timeout 90s run, 7,502 exact rational assertions PASS. Executed Git blob 01fa242da496bc4ff80e3b9356d65111b1d9881d. Includes 26 positive endpoint-pair product fixtures with arbitrary interacting marks (one to three blocks); all hybrid cross terms, square-function budgets, signed orbit identities, rare-event inequalities; 600 explicit hybrid paths and each swapped coordinate; 18 two-exterior conditional screening fixtures; 800 original scalar clocks including unequal pads; 24 finite symmetric positive transfer matrices with complete signed row and remainder Gram. These are finite algebraic controls, not continuous Wilson ensembles or verification of inherited moment admission. Rendered and visually inspected the [SVG](figures/YMCollectiveColumnWeld.svg), matching Git blob 1c0238ce3cd641402c43a7c8f8cea2d151852c06. [Lean](../../Artifacts/ym-terminal-frontier/YMCollectiveColumnWeld.lean) and [Agda](../../DASHI/Physics/YMCollectiveColumnWeld.agda) source-write finite telescoping, cross-term cancellation, square-budget algebra and signed reassembly; the conditional martingale/continuous Haar theorem is the analytical proof above, not represented as a kernel-verified result. No kernel run, continuous Wilson integration, independent review, CI invocation or master mutation by this pass. No subagents available. Maintain the [whole-proof roadmap](../roadmaps/YMClayTerminalWholeSystemReverseSolve20261208.md#tg160--collective-column-elimination-and-the-signed-midpoint) and [Paper 3](../papers/live/Paper3YangMillsClayDraft.md). Both Clay flags remain false.
