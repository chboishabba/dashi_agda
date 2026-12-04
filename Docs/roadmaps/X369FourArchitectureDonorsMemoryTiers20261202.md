# X369 four architecture donors and hardware-sized model frontier
2026-12-02. Companion to X369PlatonicJEPAExternalTeacherTOEWeld20261201,
LeechTransformer #5; this is a source-formula and formal-weld cut, not
an assertion that any source empirical result has been reproduced.

## Original sources and attribution
Kaden Zheng, Pratyusha Sharma, Model Carving: Training Transformers That
Optimize Their Own Topology, arXiv:2611.27962, November 2026.
https://arxiv.org/abs/2611.27962
Kaustubh Ponkshe, Gyung Hyun Je, Stefan Taga, Colin Raffel, Martin Jaggi,
Search From the Start: Search-Native Pretraining for Language Models,
arXiv:2611.26809, 19 Nov 2026. https://arxiv.org/abs/2611.26809
Project https://kaustubhp11.github.io/querylm/ and authors' dataset card
https://huggingface.co/datasets/Kausp11/querylm-wiki-pretraining-data .
Full paper body/PDF fetch unavailable in this cut; abstract and indexed
author project/dataset snippets support the target mask contract, not
full annotation/retrieval/scoring reproduction.
Chang Nie, Chaoyou Fu, Songlin Liu, Yiqing Hu, Caifeng Shan, MemOnce:
A Scalable Memory Architecture for Large Language Models, arXiv:2611.27973.
https://arxiv.org/abs/2611.27973 (submitted 20 Nov 2026).
Mike Heddes, Adel Javanmard, Kyriakos Axiotis, Gang Fu,
Mohammadhossein Bateni, Vahab Mirrokni, DeepCrossAttention:
Supercharging Transformer Residual Connections, ICML 2025,
PMLR 267:22881–22903, https://proceedings.mlr.press/v267/heddes25a.html ;
https://arxiv.org/html/2502.06785v2 .
DCA published 2025, not a new November 2026 paper. November Google blog
is retrospective. Original Leech-LILA Anatolii Kornienko DOI
10.5281/zenodo.18784424. Keep JMD/meta-introspector original architecture,
DASHI reconstruction and ESD owners separate. Credit DenseFormer/Highway/
ReZero, prior structured pruning, Candès et al. reweighted L1, YOCO,
MLA, GDN, Eckart–Young–Mirsky, Jacot bottleneck rank where used.
No upstream code copied; source formulas independently implemented.

## 1. Model Carving — original source contract and our stronger gate
Sec 2.1 eq 1: z' = z + g RMS(z)/RMS(y) y, g>=0, nonzero RMS(y)
or explicitly admitted zero-write convention. Eq 2 normalized learned
cross-depth connections, L1 <=1 and signed sum <=.95 in actual optimizer.
Sec 2.2–4: fixed remaining FLOP budget; D_t spent tokens; T projected
terminal tokens; rho=(T-D_t)/T; phi_u current FLOP fraction in [0,1).
Removing a sublayer changes projected terminal tokens to
T'=T[1+rho phi/(1-phi)].
Pressure pi_u=v(T) log(T'/T) where v(D)=-dL/dlog D; forecast from
same-batch snapshot comparisons and fitted power law, not constant
loss gradient. Penalty pi_u log(g)/log(20) for g>0; gate update uses
bias-corrected Adam moments and separately subtracts penalty gradient,
clips zero; zero gate absorbed after physical removal. Source initializes
g=.1, pressure starts update 340, cooldown final 20%; actual graph
recompilation every 300 updates, switch 400 later. Loop-specific gates:
tied weights remain resident if used in any loop. Reported maximum 34%
fewer inference FLOPs and 1.61x decoding on evaluated configurations;
not a claim 95% of arbitrary neurons removable.

Exact duplicate MLP units: identical incoming affine response and same
elementwise activation imply same h; a*h+b*h=(a+b)*h. Collapse duplicate
columns, charge actual resident bytes, preserve distinct bias/nonlinearity.
SwiGLU requires equality of both gate/up functions (or another proved
relation), not merely one vector. C3/E8 orbit ties may give further
compression if learned operators and consumers equivariant. Near-parallel
vectors do not alone prove duplicate functional response.
Zero residual write is NOT removable if it changes cache/history or later
depth reads. Use all-word future consumer closure; no silent deletion
of residuals. Different activation reductions need numeric margin.
Compare static carved topology vs original dynamic MoE; parameter
savings and FLOP savings separate.

## 2. QueryLM — native search/PNF rather than memorizing everything
Insert query + retrieved response inside original document. Causal
context includes both; target mask supervises document and query including
query markers, not response nor its markers. Shift mask with targets.
L=-sum_t m_t log p(x_t|x_<t)/sum_t m_t, m in {0,1}; require positive
denominator. Masking target is not masking context or preventing gradient
through response representations. QueryLM paper reports 1.4B matching or
beating FLOP-matched 3.3B on evaluated knowledge tasks (360M–3.3B scale).
Not equivalent across all reasoning/generation. Native SLR/PNF emits
revision-bound evidence, explicit contradiction/missing/unknown, not
Python semantics. Need original annotation/split/retrieval baselines,
no fake positives or leakage. Distinguish standalone neural factual
ability from local-retrieval-assisted system capability; charge search
latency/index bytes and allow unavailable evidence. Keep optional for
plain language P0, train query generation and evidence consumption.
Existing X369ResearchCorpusConsumerWeldExact, Leech multi-corpus,
x369_slr_signed_support_stage and native independent appraisal owners.

## 3. MemOnce — store once, select once, layer-specific consumer
Sec 3 eqs 5–10: G=g(history), M=i(query,G), C=u(M). Cache trailing n_i/r
final-layer vectors per historical segment; use explicitly divisible
segment lengths or original rounding rule. Persistent count sum n_i/r,
not constant. Long pool on host/SSD, short window on GPU, top-K chunks
via normalized learned terminal index descriptors once per continual
input, same indices across layers and decode. Layer-specific MLP decoders
K_l=Kproj_l(M), V_l=Vproj_l(M); prepend to local KV, causal masking and
positions preserved. Paper reports 1313x active cache reduction at 1M,
not total storage, and 6.9x prefill, 3.5x throughput for adapted 4B.
Appendix G: I(H;Y|Q)-I(M;Y|Q) decomposes into write gap and routing gap
when G=f(H) and M=i(Q,G). Conditional independence of Y given Q,M
from omitted G is the exact sufficiency condition for routing;
near-zero loss empirical/conditional, not guaranteed by sparsity.
Fixed-rank association may be lossless on compatible histories; no
unconditional monotonic information-loss theorem follows from N>d.

Existing Leech models/x369_rank_fibre.py uses original joint K/V row space,
fit_basis, signed residual norm and absorbed query/value operators.
models/x369_fibre_attention.py has direct fibre and moment state;
x369_kv_fit and x369_kv_segment_codec give exact predictive archive.
New bounded linear decoder identity: score=(Q W_K) M^T /sqrt(d_h);
output=(softmax(score) M) W_V^T. Does not materialize full K/V. Nonlinear
MemOnce MLP requires actual separate decoder/consumer factorization,
not commuting nonlinear activation with softmax. Keep causal segment
write/read and independent signed residual bounds. No claim all-layer
future state descends merely because final state is predictive.
Cold history may grow; memory budget includes index and SSD/host traffic.

## 4. DeepCrossAttention — rank and depth redundancy
Sec 3: stack G_t columns are residual function outputs INCLUDING input,
not the cumulative streams. GRN-v1 G_t b; v2 (G_t elementwise b)1;
v3 (G_t elementwise [b+1 ReLU(w^T G_t)])1. Static weights are per
feature/depth, dynamic score shared across features; no softmax here.
Independent v3 instances compose Q,K,V input streams; ordinary
attention follows. First/latest k plus summed middle is an approximate
restriction unless corresponding readouts descend. Need model source
hook before Q/K/V projections, not swapping final logits.
Thm4.1 linear rank r*=sum ranks<d: baseline rank<=min rank; ResNet
I+M, GRN1 alpha I+M, GRN2 diagonal+M, rank(M)<=r*. GRN3 contains
those plus input-dependent nonlinear term. Thm4.2 with isotropic x:
Delta=A-I-bestRank_r(A-I). ResNet optimal excess risk ||Delta||_F^2.
Let P left singular projector for retained rank r. Construct scalar
candidate I+low+alpha(I-P), alpha=tr(Delta)/(d-r). Because P Delta=0,
||I-P||_F^2=d-r, its error equals ||Delta||^2-tr(Delta)^2/(d-r).
Construct diagonal candidate I+low+diag(Delta), error equals
||Delta||^2-sum Delta_ii^2. GRN2 can take better witness. This is
constructive v1/v2 upper bound, not solution of all nonlinear DCA.
Thm4.3/Prop4.4 use positive definite A-I and kappa=lambda_min/lambda_max.
Sufficient rank saving at same risk: r'=(r-d*kappa^2)/(1-kappa^2);
handle integer ceilings, negative numerator by zero candidate only
if actual inequality passes, kappa=1 separately. Not universal LLM rank
bound. GRN3 eta^2=((kappa(1+xi)-xi)^2+xi)/(1+xi),
xi=1/[pi(d^2-1)], d>1. Actual configured Bishop Machin pi is available
from Paper9 #1546, but need actual analytic geometric-pi equality for
Gaussian integration constants; do not conflate source pi identities.
Source full nonlinear proposition and appendix proof remain to be
kernel formalised. Original R4 Gram rank and minimal observer joins
already distinguish readout rank from future sufficiency.

## 5. Budget families, not arbitrarily sized networks
Deploy 4/8/12/16/24/32/48/64 GiB tiers, separate RAM and VRAM. First
8 GiB gfx803, then 16 GiB; same geometry and tokenizer, distinct actual
carved/factorized checkpoints when justified. B=weights+buffers+active
history+workspace+runtime+residual+headroom. All experts resident count,
tied storage once, quantization metadata and unpack workspace charged.
Training separate, optimizer/gradients/activation checkpoint bytes.
Ideal packed weights with 25% reserve only: 8 GiB -> 3.22B FP16 or
12.88B 4-bit parameters; 16 GiB -> 6.44B FP16 or 25.77B 4-bit.
These are arithmetic ceilings, not product sizes; 4-bit kernels not
yet accepted on gfx803. Measure peak allocation/reservation plus other
VRAM consumers; do not add overlapping allocator quantities twice.
Pareto across actual comparable quality, measured throughput, total
storage, latency, context. 90–95% pretraining and capacity retention
remain user targets, not assumed. Training compute and decode speed
are independent objectives.

Fareed Khan's kimi-k3-in-c https://github.com/FareedKhan-dev/kimi-k3-in-c
is an independent Apache-2.0 C99 streaming inference donor, not a
compressed Kimi. README reports 1.56 TB checkpoint +109 GB packed trunk,
8.24 GB peak example and 26.5 s/token on constrained high-core host.
Routed experts read from disk, no blanket whole-model residency.
Useful as source-topology and offline extraction reference; do not
use CPU streaming as normal LILA deployment. Need exact teacher
checkpoint/licence, source tensor contract, capture and matched outputs;
no external weights retrieved in this cut.

## 6. Source implementation and acceptance
New Agda X369ArchitectureDonorBoundsExact: zero-write, duplicate-unit,
remaining-compute, masked-target, route-decode, value contraction,
byte monotonicity and original future-descent welds. Source-written,
kernel not run. It is not a full proof of four papers.
Leech #5 x369_architecture_donors implements source carving pressure/gate
step, v3 mix, constructive v1/v2 rank witnesses, masked causal loss,
tail memory, direct linear decoder and duplicate unit collapse;
x369_deployment_tiers counts actual unique tensor storage and selects
measured standalone candidates across separate host/GPU budgets.
Regression sources committed. No actual integration of learned topology,
full MemOnce nonlinear cache, search native dataset into P0, or DCA
actual Q/K/V path yet. No smaller pretrained checkpoint constructed.
Next P0 weld: real source teacher -> joined rank -> budget-specific
checkpoint -> teacher-free zero-step test -> residual training;
then add these architecture donors on matched controls, reuse existing
native GPU owner. Full original theorem proof obligations and source
reproduction remain distinct. No CI, native runtime/kernel unrun.
