# DSpine source specification and Paper 9 consumer weld — 2026-12-02

Original: Haohui Zhang, Keyu Chen, Haocheng Sun, Weibo Gu, Ruizhi Qiao,
Xing Sun, Bo Jiang, Draft in Parallel, Condition Through Depth: Adjacent
Causal Injection for Speculative Decoding, arXiv:2609.36173v2, 10 Oct
2026. https://arxiv.org/abs/2609.36173v2 ; project
https://dspine-project.github.io/ ; released code https://github.com/Tencent/DSpine.
Original Leech-LILA Anatolii Kornienko DOI 10.5281/zenodo.18784424.
Keep JMD/meta-introspector independent contributions and DASHI adaptations
distinct; no upstream code copied. Prior art DFlash, DSpark, scheduled
sampling (Bengio et al.), speculative verification (Leviathan et al.,
Chen et al.), parallel prefix scan (Blelloch), function composition.

Source recovery: indexed manuscript pages 6,7,8,15 and authors' project,
not complete PDF. arXiv HTML/PDF and mirror open failed. Do not claim
full paper reproduction. Exact verified equations below precede any
DASHI extension; missing source details remain explicit.

## Original object (sections 4.1–4.5 and Appendix A)
Column-vector convention. Target LM head rows E_v. Normalize each row,
subtract vocabulary mean mu. Let P_r, Lambda_r be leading eigenvectors
and positive eigenvalues of centered scatter sum (not covariance).
C_v=normalize(Lambda_r^(-1/2) P_r^T (Ebar_v-mu)).
Fixed table; guard nonzero norms and positive retained spectrum.
Predicted z_l,t=sqrt(r)*normalize(R_l u_l,t); known token sqrt(r)*C_v.
Shared A,Gq,Gp,b; layer-specific R_l,W_l. Equation 4:
g=sigmoid(Gq z_l,t+Gp z_l,t-1+b), m=A z_l,t-1.
Equation 5: h=u+RMS(u)*W_l(g elementwise m).
All sites use pre-write features; anchor untouched, known anchor
embedding provides predecessor. Block-causal attention includes target
context and positions <=t only. R_l initialized P_r^T, W_l and Gp
zero, b zero. Source five-layer DFlash-based drafter and frozen target
embedding/head. Not the existing LILA bidirectional mask refinement.
RMS convention/epsilon and remaining hyperparameters require source
implementation cross-check, not invented as paper constants.

Section 4.3: initial top-K from final normalized h and target head.
For each predecessor token s, substitute sqrt(r)*C_s for its predicted
feature in BOTH gate and message, replay last write from original
pre-write u (not h), keep receiver feature from original u, final RMSNorm
and target head score only initial candidates v. Adjacent K-by-K cache,
left-to-right selection from anchor. No Viterbi/global maximum.
Exact sampling and cache tie/temperature policy need source cross-check.
Eq6: read f_l(h_l,i) AFTER write, directional cosine against C_yi,
sum over depth/positions with w_i=exp(-(t_i-1)/gamma).
Eq7: sum w_i[-alpha log q_i(y_i)+(1-alpha)||q_i-p_i||_1],
full vocabulary and last-write restricted candidates with target
renormalized. Handling absent ground-truth candidate requires source
implementation check; fail closed in reference. Eq8 total dist+lambda emb.
Scheduled substitution of correct predecessor (receiver model-derived);
last-write training uses correct predecessors. Actual draft training,
source target feature fusion, CUDA kernels, exact schedules and
source experimental reproduction outstanding.

## Separate DASHI extension: Paper 9 reverse from selected token
Reopened Paper 9 PR1546 e589b468: scripts/pi_p0_valuation_trace_dag.hpp
canonical interval cache, independent ordered subtrees, budgeted retained
payload, retry frontier and fused admission/trace. Receipt
Docs/support/reference/Paper9FusedTrace20261201.json: 100k digits median
155.394 -> 134.869 ms, one vs two source traversals, same digit/trace
hash; 1k fused slower. Stress retry discards provisional trace.
Transfer execution algebra, NOT prime valuation arithmetic into neural
weights. Fixed candidate domains I_t, greedy cache row defines finite
map F_t:I_(t-1)->I_t. Compose in source order, associative, not
commutative. Balanced scan can emit all prefixes in logarithmic
dependency depth with O(BK) map operations work-efficient scan;
simple doubling O(BK log B), or endpoint-only balanced tree O(BK).
Requires scores/tie rules frozen; stochastic path needs independent
per-position randomness fixed before composition and correct proposal
distribution. Do not apply map composition to arbitrary target AR
history or nonlinear changing receiver state. Cache identities include
checkpoint, prefix, candidate sets, source position and revision.

Reverse endpoint: longest verified target prefix and correction.
Only reached row required for serial lookup; full K² bank is parallel
baseline. Consumer-specific alternatives: lazy rows, tile/fused
score-to-argmax, compact successor map (BK integers not BK² scores),
reuse Gq z+ b across candidates, A C and Gp C across occurrences.
Final RMSNorm for each predecessor remains necessary; cannot commute
normalization with head or gate. No global rank/argmax proof from
nearby geometry. Signed residual or strict margin permits certified
approximate scores only when bound covers each logit; otherwise reopen.
Rejected draft branches do not mutate committed state. Native GPU
parity and measured end-to-end timing (including map construction)
are required; no speed claim from scan span. Ordinary benchmark quality
unchanged as acceptance criterion. No separate required learner.


## 4 Dec — live stream, not frozen-map speedup

Upstream rechecked at Tencent/DSpine 75cade7ab0307fc2daac8eda95337705226b217e.
sglang_dspine/kernels/dspine.py _serial_chain is an actual Triton
device-side serial chain over frozen candidate tables; the README
registers CUDA graph decode. Released training source SpecForge PR1038
830545f68cbf808b1c68df30080e21f59df4c8f6, training/backend.py,
training/controller.py: actual loss.backward and optimizer.step.
Do not call the original DSpine training forward-only. Distinguish
the DASHI frozen-map parallel scan from upstream device-side serial
execution and from live full-state recurrent streaming.

7c6b3104 extends existing X369DSpineTransitionCompositionExact owner:
LiveStream.advanceAppend / traceAppend / chunkEndpoint / chunkReadouts
for arbitrary input-indexed transitions and full state. Inputs may
carry weight revision; history is not frozen. GuardedRoute.stepSame,
guardedEndpoint, guardedTrace: unchanged ordered route choices on the
original retained histories imply identical history evolution when the
actual transport is independent of mixture weight. This is not an
arbitrary compression or a parallel-depth claim; retain full state or
satisfy the existing input-indexed future consumer squares.
Agda kernel not run. Native floating operation shape and graph
execution parity remain distinct acceptance obligations.

DASHICORE master ef186990e61d8c60cf85017467fcf7a3027bc2be
gpu_vulkan_dispatcher.py dispatch_batched, device-local buffers,
barriers and submit/fence; spv/comp/gemv_or_rollout.comp one affine
transition shader. Reuse execution contract, not a false claim that
this shader already implements LILA nonlinear recurrence.
LeechTransformer PR5 native HIP graph extension reuses actual fixed
signed recurrence and full live history tiles. No separate Vulkan
weight transfer or CPU model fallback; no claim of fused kernel or
native acceptance before operator runs.

## 4 Dec — 900 target tokens/s whole-update cut
RevisionCut.reopen/reopenChanged/commonBoundary in 5a2840c8 reuse
splitRun directly. Actual full state equality at unchanged prefix
licenses suffix-only evaluation under a changed parameter revision.
Native producers must preserve all complete boundaries, input bytes,
parameter aliases and arithmetic order. LILA PR5 076f6620 implements
this for native and registered source guard. Do not infer universal
floating equality, physical throughput or nonlinear time parallelism.
Agda kernel unrun; independent FP64 equation fixture 1024/1024.
