# Relative observation, reconstruction and same-operator spectral exclusion

7 December 2026 — Johl Brown / DASHI, agent-assisted derivation. Classical fusion-frame analysis/synthesis: Peter G. Casazza and Gitta Kutyniok, [Frames of subspaces](https://arxiv.org/abs/math/0311384); classical Schur/Feshbach elimination: [Dusson, Sigal and Stamm](https://arxiv.org/abs/2105.02058), and existing Bałaban/P33 attribution. No novelty claim for frames, orthogonal projections or spectral calculus. The specific weld is the low-band reconstruction criterion attached to the existing P.21 window and the common portfolio residual semantics.

## 1. Recover owners before extending

The canonical state-level receiver is [CoarseFineRelativeFibreExact](https://github.com/chboishabba/dashi_agda/blob/93c2af06b69397a9791666b99d539d7b6485a124/DASHI/Core/CoarseFineRelativeFibreExact.agda), whose coarseFineObserverSeparating and reopenExact already give exact state separation. Do not create a second coarse/fine ontology. That set-level injectivity does NOT imply stable linear recovery from separate conditional expectations. The existing [thin-path actual conditional Haar obstruction](https://github.com/chboishabba/dashi_agda/blob/1b7d95d255bd0cbd09fc61818d03425080404372/Docs/physics/YMClayThinPathActualConditionalHaarObstruction20261204.md) and [P.21](https://github.com/chboishabba/dashi_agda/blob/1b7d95d255bd0cbd09fc61818d03425080404372/Docs/physics/YMClayTerminalSurfaceRelativeLowBand20261207.md) supply the actual probability law, two-ended localization and one-retained-view window inequality. The following is an ordinary proof on the SAME Hilbert space and transfer, not a substitute for those physical producers.

## 2. Relative observation frame theorem (forward and reverse)

Let H be a real or complex Hilbert space, L a closed subspace with orthogonal projection Pi, E_i orthogonal projections on H, i=1,...,r, and positive weights a_i. Set Y=direct sum ran(E_i), define the bounded analysis A:H→Y and use its restriction A|L, Af=(sqrt(a_i) E_i f)_i. Suppose a bounded linear R:Y→L has ||R||<=K and ||I_L-RA||<=epsilon<1. Then

    sum_i a_i ||E_i f||² >= ((1-epsilon)/K)² ||f||², f in L.      (1)

For nonzero L, K>0. Proof: (1-epsilon)||f||<=||RAf||<=K||Af||. Conversely if the left side is >=alpha||f||² with alpha>0, A|L is injective and has closed range (a Cauchy sequence of Af forces f Cauchy). Its restricted inverse on ran(A|L) has norm <=1/sqrt(alpha); compose that inverse with orthogonal projection from Y onto ran(A|L) to give an exact R. Equivalently Pi(sum a_i E_i)Pi>=alpha Pi as quadratic forms. No assumption that the E_i commute, or that they preserve L. An exact nonlinear state reopening is not this bounded linear operator; the latter must be derived on the admitted source band.

An optional constructor: for a finite family and known alpha, S=(A|L)* (A|L) on L is bounded, positive and >=alpha I. It is onto (closed range, selfadjoint, kernel zero), so R=S^{-1} (A|L)* is the same canonical least-squares decoder. If a known selfadjoint positive approximate inverse B obeys ||I-BS||<=epsilon, use R=B (A|L)*. The defect is on the entire subspace, not just selected vectors. The norm bound may be improved by proving the direct row estimate ||R|| instead of summing individual norms.

## 3. Same-transfer spectral window exclusion

Let T be the actual positive selfadjoint contraction on the centered physical H (no vacuum); L=ran Pi for the spectral interval [t,1], 0<=t<=1. For N>=2 define W_N(T)=I+2 sum_{j=1}^{N-1}(1-j/N)T^j, w=W_N(t)>0. Then W_N(T)>=w Pi by scalar spectral calculus. If each actual retained window obeys E_i W_N(T) E_i<=M_i E_i with finite M_i, then ||Pi E_i||²<=M_i/w, using the quadratic form on ran E_i. Taking adjoints gives ||E_i Pi||²<=M_i/w. For f in L,

    w sum_i a_i ||E_i f||² <= (sum_i a_i M_i)||f||².           (2)

Combining (1),(2) excludes L != {0} if

    w (1-epsilon)² > K² sum_i a_i M_i.                          (3)

More generally distinct N_i,t_i with common spectral band lower threshold may be used: replace sum a_i M_i/w by sum a_i M_i/W_{N_i}(t_i). No independence, exact coarse Markov law or all-state residual forgetting. For P.21, T=P^{b_a} on the same centered stationary boundary H and t=exp(-m b_a a); choose the same physical slab and actual conditional mark projections. For a collapsing band, w→N. A uniform decoder bound K and error epsilon plus a strict retained-window budget prove exclusion. Alternatively P.21's single-view alpha is recovered directly by taking r=1. This proves a conditional exclusion, not the actual decoder/window bounds or the correspondence from stationary source to the reviewed selected Wightman actor.

If a frame is obtained on a larger clean subspace L0, to transport it to L require actual distance ||(I-Pi0)Pi||<=delta. For f in L, ||A f||>=sqrt(alpha0)||Pi0 f||-||A|| ||(I-Pi0)f|| >= (sqrt(alpha0)*sqrt(1-delta²)-sqrt(sum a_i)*delta)||f||. Square the positive part only. Thus one may derive the frame from a geometric clean model and transfer it by one relative angle estimate; this does not charge a vacuum-rare bad event as a uniform band estimate. P.21 bounds actual compressed event mass, not automatically the angle to an entire clean model. Prove the missing identification explicitly.

## 4. Joint versus separate observations: necessary negative control

On uniform {−1,1}², f(x,y)=xy has norm one and zero conditional mean given either coordinate. Both coordinates together separate states, but the sum of the separate conditional-expectation projectors kills f. The joint sigma-algebra projector is identity. Thus exact state reopening, joint factorization, and additive Hilbert-frame visibility are different requirements. Add mixed marks or actual joint observation to remedy this; do not infer visibility by counting coarse labels. This is the same relational obstruction as Paper 8's proper-shadow example and Paper 11's affine/ternary easy-completion control, not a complexity lower bound.

## 5. Exact remaining consumers

Paper 4: derive the relative observation operators on the actual local-state quotient and attach the true OS/Stone source; no replacement H. Paper 3: either prove the same-actor dense decrement directly or derive K, epsilon and window budgets on the actual low band; P.21's sparse localization is an input, not the frame. Paper 7/8: use joint residuals where additive marks fail; preserve actual domain, norm and action under gluing. Paper 9: exact spectral coefficient reopening is an algebraic instance; numerical operator norm and device acceptance separate. Paper 11: use constructive source readback and account for the actual encoded acquisition cost; a bounded Hilbert decoder does not imply polynomial time. Paper 2: use actual joint forced image/metric-material graph; a reduced component inverse does not prove a joint inverse. Paper 5/6: transport actual intertwiner/kinetic metric, not merely labels.

Exact finite reference: ../../scripts/check_portfolio_relative_observation_window.js. Source mathematics and finite diagnostics only; no kernel, continuum, native physical, or Clay acceptance.

## 6. Finite retained convergence and exact critical-tail weld

For a Hilbert space X and nested orthogonal projections P_R→I strongly, suppose f_n,f belong to L²(0,T;X) and P_R f_n→P_R f strongly for each fixed R. Then f_n→f strongly iff lim_{R→∞} limsup_n ||(I-P_R)f_n||_{L²}=0. Necessity is triangle and strong convergence of P_R on the fixed f (dominated convergence). Sufficiency follows from the orthogonal decomposition of f_n−f into P_R and I−P_R, and ||(I-P_R)(f_n−f)||≤||(I-P_R)f_n||+||(I-P_R)f||. This is also equivalent, if f_n converges weakly to f, to convergence of the squared total norms; that equivalence follows by expanding the squared difference. None of these conclusions follows from convergence on each finite projection alone.

Apply to the literal NS signed output in [the original heat-Gram owner](https://github.com/chboishabba/dashi_agda/blob/be5c26ddc4dbe7e9aed85bf08f339141d4dc66cc/Docs/roadmaps/NSOriginalMixedHelicityJointOutputHeatGram20261203.md), with f_n=|grad|^{-1/2} S_n, f=|grad|^{-1/2}S, P_R the actual nonzero Fourier cube. Fixed-mode convergence is already paid. On any subsequence with squared-norm measures converging on [0,T], the nonnegative critical defect vanishes iff total norm mass agrees (including endpoints), equivalently iff the original critical tails vanish on that subsequence. A sufficient independent route is uniform integrability in time of the squared norms plus strong L^p for p<2 (Vitali). Do not infer the critical result from the already available subcritical bound.

A rate is available in the subcritical case without introducing a new flow. For delta_n=integral ||u_n-u||² and any epsilon>0, the original bound is 416 E0 R(R+1) delta_n + (4K E0²/nu)R^{-2epsilon}. Set R=floor(delta_n^{-1/(2+2epsilon)}) for 0<delta_n<=1, clipped to the retained cutoff radius. When the unclipped choice is admitted, R>=delta_n^{-1/(2+2epsilon)}/2 and R(R+1)<=2delta_n^{-1/(1+epsilon)}, hence the squared error is at most (832 E0 + 2^{2epsilon}4K E0²/nu) delta_n^{epsilon/(1+epsilon)}. When clipped retain the original two-term estimate with the actual R. This gives a quantitative coarse/fine transport rate, not a new critical or unweighted XD estimate. For epsilon=0 the tail bound does not tend to zero; the counterexample f_n(t)=e_n in an orthonormal basis of X has each fixed projection eventually zero and norm one. The missing payment is precisely a critical tail/defect estimate or an independent continuation theorem.

The finite weighted window sum and strict exclusion scalar proof bodies are now in the existing [Paper0 Lean owner](../../proofs/paper0/StrictMarginExact.lean) (portfolio branch; not on inspected master). Kernel and axiom-output acceptance remain unexecuted. The proof uses no new axioms or placeholders. The Hilbert/physical source proofs above are ordinary mathematics, not inferred from the scalar kernel.

### Executable same-transfer controls

The exact finite checker also tests a diagonal rational T with E1 onto (1,0) and E2 onto (3,4)/5, which generally do not commute with T or each other. Their frame operator has eigenvalues 2/5 and 8/5. For each actual selected spectral axis subset, the row window inequalities are checked by exact symmetric PSD principal minors. Strict margin excludes only an empty band. The approximate decoder R=A* has ||I-A*A||=3/5 and ||R||²=8/5, giving the weaker certified floor 1/10; exact squared matrix identities check the defect. No physical interpretation of this finite control is asserted.
