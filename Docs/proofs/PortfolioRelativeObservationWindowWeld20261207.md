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


## 7. Reverse the low-band reconstruction through the original signed Schur row (7 December, second pass)

Reuse the [existing NS/YM Schur join](https://github.com/chboishabba/dashi_agda/blob/master/docs/schur_ns_ym_productive_join.md) and [BlockSchurCoercivity](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Analysis/BlockSchurCoercivity.agda) (inspected blobs b21de78426538527571d1a5bae3176209773751e and 6289e212852d11fddbfe2b6142e6aa47f7470f80). These owners already supply the signed Schur scalar implication; do not duplicate it. The extension below is a band-relative visibility proof, not another physical gap receiver. Classical orthogonal block elimination and Cauchy--Schwarz; attribution as above.

Let D=I-T on the original physical Hilbert space, with T the actual positive self-adjoint transfer contraction. Let E be the actual retained projection, Q=I-E, L the spectral subspace 0<=D<=d. Write p=Ef, q=Qf. It suffices to estimate the actual row on the projected low-band vectors, not on all residual states. Assume
  <q,Dq> >= g ||q||², |<q,Dp>| <= b ||q|| ||p||    (f in L),
with g>0, b>=0 and 0<=d<g. By the signed block identity and ||Df||<=d||f||,
  g ||q|| <= b ||p|| + d ||f||.
The zero q case is immediate. The norm on H=EH direct-sum QH satisfies
  g||f|| = ||(g p,g q)|| <= sqrt(g²+b²)||p|| + d||f||,
where the last inequality is the two-dimensional Euclidean triangle inequality applied to the nonnegative coordinate norms. Hence
  ||Ef||² >= (g-d)²/(g²+b²) ||f||².                         (4)

No inverse on all of QH, no autonomous Markov law, and no assumption that E commutes with D. If the retained window bound E W_N(T) E <= M E is known, the actual band is empty whenever
  W_N(1-d) (g-d)² > M (g²+b²).                           (5)
For rational proof budgets one can replace sqrt(g²+b²) by any h>=b with h²>=g²+b². The existing Paper0 scalar file carries the denominator-cleared norm and window argument. The proof is one-way from actual row inequalities to the exclusion; it does not assert their converses.

For the latest [YM selected-actor plan B1/B2](https://github.com/chboishabba/dashi_agda/blob/b6dae67279bbe5567cfa7d65d0b48fcfdfab6c86/Docs/roadmaps/YMClaySelectedActorCompletionPlan20261207.md), use the same E and same stationary physical slab T=P_a^{b_a}. If a collapsing band d_a→0 has g_a bounded below and b_a/g_a bounded, (4) supplies a uniform alpha and (5) reduces to one strict retained window M<alpha N. On microscopic D_a=I-P_a, it instead suffices that d_a/g_a→0 and b_a/g_a bounded, e.g. g_a>=c a and d_a<=a m_a with m_a→0. The window must then be evaluated on the physical slab using the SAME spectral band and same E: w=W_N((1-d_a)^{b_a}). This is an exact additional sufficient B1 route, not a proof of either B1 or B2. Prove the actual relative q-row from six-colour refresh and thin/mixed capacity; positivity on finite vacuum fluctuations, P21 rare-event compression or the F19 coordinate bijection alone do not give g. A hidden q vector with Dq=0 violates g; if d>=g a residual eigenvector is admitted. Massless retained modes can violate (5) even with g>0. The stationary-to-selected actor correspondence remains independent, and direct selected periodic P45 remains an alternative.

For a positive selfadjoint metric form on an actual GR or matter carrier use the same argument after the physical kinetic normalization; do not apply it directly to the nonselfadjoint F8 resolvent or infer scalar/vector energy from its tensor sector. For a general joint forced operator J (possibly rectangular), if a normed decomposition on its actual constraint-compatible domain yields g||q||<=||Q'J f||+b||p|| with ||Q'||<=1, then the same Euclidean norm step gives g||f||<=sqrt(g²+b²)||p||+||Jf||. If another actual row gives c||p||<=||Jf||, c>0, then ||f|| <= (sqrt(g²+b²)/c+1)||Jf||/g. This is an a priori bound only; surjectivity requires actual compatible range, e.g. a closed-range/adjoint argument on the real receiver. This distinguishes a reduced trace inverse from an inverse on the original forced harmonic/Gauss/Israel image.

## 8. Same-flow Navier--Stokes critical defect is dominated by the dissipation defect

Use the actual original mixed-helicity heat-Gram owner in §6, not the older vorticity directional-defect measure (which measures different fields). Let u_n→u strongly in L²_t L²_x along its Leray subsequence, ∇u_n⇀∇u in L², E_n(t),E(t)<=E0, and e_n=u_n-u. Write K=C3² C6² with the original homogeneous torus Sobolev constants. Along a further common subsequence on [0,T], let
  ||∇u_n||² dt ⇀* ||∇u||² dt + ξ,
  ||f_n||² dt ⇀* ||f||² dt + μ,
where f_n=|∇|^{-1/2} S_n, f=|∇|^{-1/2} S are the same original signed output and μ,ξ nonnegative. Testing the weak convergences against continuous time weights times the fixed limit fields proves
  ||∇e_n||² dt ⇀* ξ,  ||f_n-f||² dt ⇀* μ.
The product difference before the output truncation is
  4(e_n+ × u_n- + u+ × e_n-).
Dual H^{1/2}→L³ and Hölder, placing the gradient on the error rather than on the other factor, give
  || |∇|^{-1/2} P_C(n) 4(e_n+ × u_n- + u+ × e_n-) ||₂
  <= 4 sqrt(K) [||∇e_n+||₂ ||u_n-||₂ + ||u+||₂ ||∇e_n-||₂]
  <= sqrt(32 K E0) ||∇e_n||₂.
The remaining truncation (P_C(n)-P_nonzero)f tends strongly to zero in L²_t L²_x by dominated convergence for the fixed f. Thus for every nonnegative continuous χ on [0,T], the weighted triangle inequality, followed by the measure limits, gives
  ∫χ dμ <= 32 K E0 ∫χ dξ, i.e. μ <= 32 K E0 ξ.         (6)

In particular critical signed-output defect vanishes on every open time set on which the actual dissipation measure has no defect, and is absolutely continuous with respect to ξ. Strong dissipation convergence on the full interval suffices for critical output convergence, but the converse is not asserted; single-helicity outputs may vanish regardless of loss in other quantities. This is an actual source estimate under the existing subsequence assumptions, not an additional continuation theorem or a proof that ξ=0. No support or atomicity claim about ξ. The arbitrary-data unweighted XD bound remains distinct. The next NS producer may now be a same-flow dissipation-defect estimate or a direct critical signed-output tail estimate; neither follows from the existing subcritical rate.

## 9. Preservation of the actual metric under rechart

If U is an invertible coordinate map from a new chart to the original, and G>0 is the actual kinetic inner product matrix, use G'=U*GU and M'=U*MU. Then M'v=λG'v iff M(Uv)=λG(Uv); for the corresponding normalized eigenvectors v,w, v*G'w=(Uv)*G(Uw). This is elementary congruence, not an assumption that U is Euclidean unitary. It preserves the actual metric frame/Schur and relative observation bounds under isometric identification (replace E by U^{-1}EU, adjoints in G'). For Paper6 two weak/mass sectors the same weak carrier and metric must be used, or an actual isometric bridge supplied, before constructing mixing overlaps. For Paper5 use actual intertwiners of the product/metric and functor, not merely chart dimensions. Paper10 retains the original alternating form and multiplier under congruence, while Paper9 retains the inverse/normalization weights. No physical source, DHR or Monster instance follows from these identities.


## 10. Actual P23 conditional pair: normalized gradient-action budget and spectral visibility (7 December, third pass)

Recover [P23](https://github.com/chboishabba/dashi_agda/blob/513dec774c79e915e8f83e1ef5a94161a8d83617/Docs/physics/YMClayTerminalConditionalPairOverlap20261207.md), equations P67–76, not a new source law. Retain its Wilson/Lüscher/Bałaban, Liu–Wong–Kong, Hellinger/Bhattacharyya and JMD/DASHI attribution. Jensen's inequality and conditional variance are classical. This extension uses the exact P23 normalized pair distribution (c,x,y, gamma,gamma') with actual original pair involution S and density log ratio Delta. No new time dynamics.

For f in the centered physical band with norm one write r=||(I-E_c)f||² and W=|f(x)-f(y)|²/2. Then E W=r. Set B(f)=E[W Delta_+], the actual gradient-weighted positive action cost. From P67 and P69,
  V(f) >= E[W exp(-Delta/2)] >= E[W exp(-Delta_+/2)].
If r>0, W/r defines a probability density on the full pair experiment. Jensen for the convex exponential gives
  V(f) >= r exp(-B(f)/(2r)).                            (7)
For r=0 the conclusion is trivial. One can instead use the signed cost E[W Delta] whenever the finite integrals exist; nonnegativity follows by conditioning on x,y and the relative-entropy identity, not by discarding negative rows. The positive-cost version requires only B<infinity and avoids that extra interchange. The inequality uses the full pair law including the middle-dependent weight, not a vacuum mean.

In particular if B(f)<=B_* uniformly on normalized collapsing low-band states and ab<=tau, P68 gives V(f)<=tanh(ab m). For every fixed delta in (0,1], r>=delta would imply V>=delta exp(-B_*/(2delta)), since r exp(-B_*/(2r)) is increasing in r>0. Hence r→0 on those bands. With the same retained E and physical T=P^Btime, a uniform M<N in P21 is now sufficient for exclusion: fix 0<delta<1-M/N, choose sufficiently small m so that both tanh(tau m)<delta exp(-B_*/(2delta)) and M/W_N(exp(-a Btime m))<1-delta. The first forces r<delta, the second forces r>delta. This is a stronger conclusion from a stronger premise than P74's fixed weighted-tail route; neither premise is currently paid. No pointwise overlap or unweighted rare event substituted.

A useful alternative with no exponential Jensen step: for L>0 define b_L=E[W 1_(Delta_+>L)]. Then V>=exp(-L/2)(r-b_L) and b_L<=B(f)/L. Therefore r<=exp(L/2)V+B(f)/L. This gives a direct denominator-free scalar budget to the existing Paper0 ordered-real owner. For a fixed target residual delta, L=2B_*/delta (or any L>0 when B_*=0) gives a sufficient V<delta exp(-L/2)/2. The exact Jensen floor above is stronger. Because W<=|f(x)|²+|f(y)|², replica exchange gives B(f)<=2 E[|f(x)|² Delta_+]. Conversely that sufficient positive action moment is not necessary, and may charge more than the true gradient support. Work on the original signed difference and cancellation in P71 before taking positive part. P72 bounds a local witness, not this total weighted moment; extensive crossing and second-copy conditional cost remain genuine. Conditional component replacement needs actual tensorization or comparison and a proved source-compatible Z exchange. P23 P75's exterior-measurability condition is not optional. This supplies an exact B1 target on the same C as B2, not a proof of gapped YM or of the selected stationary/periodic correspondence.

## 11. Contextual typed cubes: endpoint, cost and proof-path coherence are distinct

Recover the independently typed eight vertices and six faces of [GovernedIndexedResidualCubeExact](https://github.com/chboishabba/dashi_agda/blob/9eaf332b025ecf77402a2779bc7443e2b2c29bfc/DASHI/Core/GovernedIndexedResidualCubeExact.agda) (blob 5c811d66), its common-carrier permutationEndpoint, and [IndexedCubeGeometryChartExact](https://github.com/chboishabba/dashi_agda/blob/9eaf332b025ecf77402a2779bc7443e2b2c29bfc/DASHI/Codec/IndexedCubeGeometryChartExact.agda) (de4c70b4), which already transports all six faces through vertex-specific reversible charts. Classical poset linear extensions, adjacent transpositions and path diagrams retain prior-art attribution. The following ordinary proof extends the contextual vertex indexing and explicit cost condition; do not introduce a duplicate cube carrier.

Let P be a finite partially ordered set of actions, ideals I⊆P, and a separate state set X_I at each ideal. An enabled edge e_(I,i):X_I→X_(I∪{i}) exists for each minimal i of P\I. Suppose each simultaneously enabled distinct i,j has exact commuting face on admitted source states, and both orders are admitted with identical resulting state. For any target ideal J⊇I, any linear extension of J\I gives a valid monotone path. All such paths have identical endpoint maps on admitted inputs. Proof: pick the first action i of one target order. In the other order, every action preceding i must be incomparable with i: none can be a predecessor (i is minimal in the target remaining set), none can be a successor (the other order is a linear extension). Move i left by adjacent swaps. Each swap is an enabled diamond at the actual preceding ideal/state; its two endpoints coincide and therefore admit the same suffix. Remove i and repeat on the smaller remaining poset. This gives an explicit finite normalization, not equality of histories or equality of identity proofs. At most n(n-1)/2 swaps are needed for n=|J\I|. For partial source maps, the stated two-order domain equality is essential; an equality only when both happen to terminate is insufficient to normalize an arbitrary admitted path.

Attach a nonnegative additive cost c_(I,i)(x) to the actual edge on source state x. Replace each X_I by X_I×R_nonnegative with edge (x,k)↦(e_(I,i)x,k+c_(I,i)(x)). The lifted diamond commutes iff the original endpoints agree and the actual two-edge costs agree:
 c_(I,i)(x)+c_(I+i,j)(e_(I,i)x) =
 c_(I,j)(x)+c_(I+j,i)(e_(I,j)x).
Apply the normalization proof to the lifted carrier. Thus endpoint coherence and cost coherence on all subpaths are equivalent to their actual reachable diamond tests (necessity by the two-edge paths themselves). Equality only at the final target can conceal different intermediate cost; no such converse asserted. If endpoint faces are exact but two-edge costs differ by at most eta for each reachable swap, the total path costs differ by at most n(n-1) eta/2 by the triangle inequality (same prefix and suffix state ensure only the two local costs differ). This does not bound the physical cost of discovering or executing the normalization. Rechart using the existing vertex-specific encode/decode and pull the edge cost back along decode; algebraic endpoint and source logical cost preserved, new implementation costs charged separately. For noninvertible coarse observations this assertion does not hold without actual FactorsThrough and residual reconstruction. No claim of proof-path/higher-cell identity, arbitrary cycles, or continuous holonomy triviality.

Paper7/8 and TOE consume the typed endpoint theorem in the existing indexed pants/hyperfabric owner. Paper9/10/prime histogram retain exact fibre counts, phase, normalizations and original pairing through the chart; endpoint commutation alone does not identify intermediate histories or multiplicities. Paper11 consumes the augmented cost theorem only on actual enabled finite actions, not on arbitrary Turing transitions; the original archive recurrence, uniform cost and acquisition remain independent. For Paper4/5/6 actual Hilbert metric, sector intertwiners and common weak basis must be part of the admitted states/edges; commuting labels do not establish that. For Paper2/3 physical dynamics and conditional source changes must be proven to satisfy the actual local squares, not assumed from this discrete argument.


## 12. The actual high/high localization sharpens the dissipation defect comparison

Recover the [six-lane source §4](https://github.com/chboishabba/dashi_agda/blob/28c7c91dfd9db4f9060bdc8b69f35af0539041ed/Docs/roadmaps/Clay369PleccativeFourierCriticalResidual20261207.md) and the original #1543 heat-Gram owner used in §§6,8. No new flow, normalization, or defect measure. Classical Fourier compactness, Sobolev and weak convergence retain attribution.

Let xi be the excess measure of total viscous-gradient squared norm D_N on the same Leray subsequence (no factor nu included), and mu the excess of the original signed weighted output norm. For fixed R let L_R be the original low Fourier cube, H_R=I-L_R, and T_NR=4P_N(H_R u_N+ × H_R u_N-). The recovered proof identifies the SAME mu with the squared-norm defect of |grad|^-1/2 T_NR for every R because the complementary low-involved output converges strongly. Put E_NR=||H_R u_N||² and D_NR=||grad H_R u_N||². Its original dual Sobolev estimate gives
  || |grad|^-1/2 T_NR||² <=16K min(E_N+,R D_N-,R, E_N-,R D_N+,R) <=4K E_NR D_NR.
For every nonnegative continuous time weight phi on [0,T], E_NR<=E0 and the nonnegative limiting high/high norm can be dropped:
  integral phi dmu <=4K E0 lim_N integral phi D_NR.
The equality D_NR = D_N - ||grad L_R u_N||² is exact by orthogonality. Each fixed finite low gradient converges strongly in L² time by actual mode convergence, so the limit on the right exists on the same measure subsequence and equals integral phi dxi + integral phi ||grad H_R u||² dt. As R→∞ the last term tends to zero by dominated convergence using the finite dissipation of the limit. Hence
  mu <= 4K E0 xi                                               (8)
as measures, including endpoints when the original measures are taken on the closed time interval. This improves the constant 32 in §8 by eightfold, without another compactness hypothesis. It does not assert that xi vanishes or that 4 is sharp. The more selective high/high min bound remains available independently: it can vanish even when total dissipation has an excess. Do not infer unweighted XD, smooth continuation, or any Clay alternative from this inequality.

## 13. Reverse P23: the action cost required to maintain a collapsing band

Use the actual same-readout P23 overlap and retained-window estimates in §10. On a normalized band state with m>0, let v=tanh(ab m), w=W_N(exp(-a Btime m)), A=1-M/w. Assume A>v>0 and B(f)<infinity. The spectral upper bound on retained mass forces r>=A. Jensen gives v>=V>=r exp(-B/(2r)). Rearranging and using monotonicity of x log(x/v) for x>=A>v,
  B(f) >= 2r log(r/v) >= 2A log(A/v).                           (9)
If v=0 and A>0, no such finite-cost state exists. In a putative collapsing sequence m→0 with ab<=tau_0 for a positive fixed tau_0, a Btime bounded, N fixed, M<N fixed, write A0=1-M/N>0. Then w→N, A→A0, v<=tau_0 m, and (9) implies
  liminf B(f)/log(1/(tau_0 m)) >= 2 A0.                         (10)
Indeed eventually A>tau_0 m; divide the bound with v replaced by tau_0 m by the positive diverging log, and use A log A bounded near A0. Thus a source-proved uniform limsup strictly below 2A0 excludes collapse, even if B grows logarithmically; sublogarithmic growth suffices. This is weaker than requiring a uniformly bounded B and does not require r→0. The coefficient is for the stated Jensen receiver, not a sharp physical threshold. Keep the actual normalized gradient-weighted cost, actual C and selected actor correspondence; P72 local witness action bounds do not yet establish this growth estimate, and M<N is still an independent physical margin. The fixed weighted-tail or direct periodic P45 route may win instead. Classical Jensen/log monotonicity and original P23 provenance retained.

The two estimates (8),(10) are reverse-source reductions of actual existing bounds. They do not claim that dissipation excess or infrared action debt is controlled by finite geometric tests.


## 14. The actual P25 midpoint budget: conditional factorization and joint clock obstruction

Recover [P25 original conditional history and separator proof](https://github.com/chboishabba/dashi_agda/blob/f73b8d4d437d53c8265e75b09f4168c94bb3348b/Docs/physics/YMClayTerminalGradientMidpointNestedSeparator20261207.md). Classical Hellinger affinity, conditional Cauchy--Schwarz, Jensen, likelihood chain rules and Chernoff exponential-family identities retain their original attribution, including Nielsen (2022) and Cover--Thomas §2.5 as in P25. This extension concerns the actual P25 two-history score, not an added physical actor or a second mandatory proof route.

For the original fixed pair (x,y) in the same C fibre, let p,q denote the two normalized positive first-step history densities after the literal P23 alignment. Disintegrate them over an actual common retained coordinate U with marginal p_U,q_U and conditional densities p(.|u),q(.|u) on the admitted fibre. In the positive finite-source setting of P25 the common disintegration and absolute continuity are available for coordinate projections; for other observations they must be established. Write H(p,q)=integral sqrt(p q), J=-2 log H and H_u=H(p(.|u),q(.|u)), J_u=-2 log H_u. Define the actual midpoint marginal probability
  nu(du)=sqrt(p_U q_U) du/H(p_U,q_U).
By Fubini on the original joint density,
  H(p,q)=H(p_U,q_U) E_nu H_u,
  J(p,q)=J(p_U,q_U)-2 log E_nu exp(-J_u/2).              (11)
Thus
  0<=J(p,q)-J(p_U,q_U)<=E_nu J_u                         (12)
by conditional Cauchy--Schwarz and Jensen (infinite upper bound permitted). The expectation is under the MIDPOINT MARGINAL, not p_U, q_U, a vacuum law or a uniform block measure. Ordinary KL conditional expectations are different. Equality of the joint likelihood endpoint does not establish equality of these upper bounds for different elimination orders.

For a sequence of nested actual coordinate readouts U_0=empty, U_1,...,U_k=full first step, apply (11) to the actual marginal pair at each step. This telescopes exactly into a sum of nonnegative log-affinity increments; each increment is bounded by its own prefix-specific midpoint average of the conditional cost for the newly read coordinates. Multiplying by the ORIGINAL W=|f(x)-f(y)|²/2 (fixed given x,y), integrating the original normalized pair, yields
  mathcal J <= sum_i E_pair[W E_nu_(i-1) J_(i|prefix)].   (13)
This is a genuine sufficient local-to-collective budget for P25, with no replacement of induced conditional factors by original bare rows. For product conditional blocks the affinity factors and J adds exactly, so no artificial cross-block entropy. With an actual conditional log-ratio oscillation <=L_i on each fibre, the P25 scalar chord argument gives J_i<=2 log cosh(L_i/4)<=min(L_i/2,L_i²/16); hence the right side of (13) can be paid by actual gradient-weighted conditional oscillations or the signed interpolated variances of P87. Exact normalization and midpoint prefix laws matter: induced factors may have extensive range, and the explicit P25 nested separator geometry does not itself bound their score. No all-volume moment, BP, strict retained margin or selected actor is inferred.

P25 supplies V>=r exp(-mathcal J/r), r=E W, with mathcal J<=B_+/2, and actual one-ended microscopic observation V<=1-exp(-2am)<=2am. Keep the retained-window clock physical, separate from this observation. If A_a=1-M/W_N(exp(-a Btime m))>2am>0, the same monotone log argument in §13 gives
  mathcal J >= A_a log(A_a/(2am)).                        (14)
For normalized collapsing m_a→0, a→0 with bounded a Btime, fixed N,M<N, A_a→A0=1-M/N. Therefore
  liminf mathcal J/log(1/(a m_a)) >= A0.                 (15)
This is the exact two-scale necessary slope, weaker to contradict than requiring uniform bounded cost and sensitive to how quickly m_a collapses. For a priori uniform bounds in a only, P25's sufficient chi+M/N<1 with limsup mathcal J/log(1/a)<=chi follows. If a quantitative bound mathcal J<=chi log(1/a)+C is available with chi>A0, (14) still implies on such a sequence limsup log(1/m_a)/log(1/a)<=chi/A0-1; it does not exclude arbitrarily slowly collapsing mass. These estimates use the original source and no auxiliary evolution. The same retained strict M and selected correspondence remain; P24/P25 direct periodic separator ascent/P45 is independent.

P25 also pays the actual nested periodic plane separator geometry: gap splitting with total erosion h_j<=3d gives n_J>=n_0-6d>=n_0/2 and auxiliary BP ascent at least min(1,w_*)/16 for the actual retained law. The missing w_* and normalized direct periodic marks are not supplied by (11)--(15), nor by an auxiliary conditional refresh. Choose one actual sufficient route.

## 15. The original NS shell estimate and PNP productive branch payment

The [six-lane physical shell proof](https://github.com/chboishabba/dashi_agda/blob/7425cce95f69fc94b5589e10085cf5f76d7cbde1/Docs/roadmaps/Clay369ResidualCubePhysicalShellMaxCut20261207.md) already supplies the actual signed three-operator residual telescoping, separated-input and far-low-output gains and comparable-shell mixed-min occupancy estimate. Reuse rather than reprove. Its actual Waleffe coefficient bound C L H and shell aggregation give on the SAME original smooth Galerkin solution
  X'+2 nu Y<= C min(z_+,z_-)Y+C_R sqrt(E0) X,
with X=|| |grad|^1/2 u||², Y=|| |grad|^3/2 u||² and z_s=sup_(j>R) 2^(j/2)||u_j^s||. The two bounds concern the same total X, so switching sign requires no derivative of a selector. Uniform min<=nu/C gives Serrin L4_t L6_x via interpolation and the existing original continuation. The native all-incidence geometry, actual uniform one-sign-at-a-time tail or alternate continuation, and whole-space/forced alternatives remain. Comparable-shell weighted-defect elimination alone does not prove this stronger result.

The [original PNP support-demand proof](https://github.com/chboishabba/dashi_agda/blob/015a5ce80a1d37b06b24671577c12a3d6ca8f629/Docs/proofs/PNPActualSupportBranchProduct20261207.md) is the computational counterpart at the actual clause source, not a norm transfer. A broken retained clause at flip support S forces at least one of its original false alternatives; every search edge adds a variable. For r attempted seeds and maximal path product P of genuine branching arities, the actual calls (including cached and refused leaves) are <= r n P by prefix-tree mass. Forced paths contribute factor one; the bound depends on branching geometry, not entire incidence width. The original supportDemand source now measures exact max product and depth, calls and charged bookkeeping. Uniform polynomial P on all needed uncapped queries and paid ordinary-machine lowering would give conditional C1 on that class, not arbitrary SAT. The original one-defect lift and C/H/S quantifiers remain. This is a real source-specific conditional producer, not equality of computational and physical information metrics.
