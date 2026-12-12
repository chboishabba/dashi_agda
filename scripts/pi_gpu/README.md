# Paper 9 integer Vulkan fibres (source-written GPU path)

The existing dashiCORE Vulkan/SPIR-V execution work is the donor,
not a new replacement framework. Original repository pinned at
[chboishabba/dashiCORE@ef186990e61d8c60cf85017467fcf7a3027bc2be](https://github.com/chboishabba/dashiCORE/tree/ef186990e61d8c60cf85017467fcf7a3027bc2be):
`spv/comp/gather_u32.comp`, `prefix_scan_blocks.comp`,
`gpu_vulkan_dispatcher.py`, `vkfft_vulkan_py.cpp`.
Its `Base369.agda`, `LogicTlurey.agda`, `Overflow.agda` own
triadic rotations, traces and proof-bearing threshold guards; they do
not establish arbitrary-precision integer GPU multiplication.
Its floating GEMV and FFT paths are not exact integer P/Q/T owners.
Classical integer convolution and radix carry, Vulkan/SPIR-V Khronos
semantics, dashiCORE original authors/maintainers, DASHI application
under Johl Brown's direction and agent-assisted implementation remain
separately attributed. Existing JMD/SFM source attribution preserved.

Two peer backend kernels:
- valuation_join_u32: each aligned prime fibre reads four nonnegative
  exponents, returns min(left.P,right.Q), both new residual exponents,
  and explicit overflow status. Host must align union support (zero for
  missing), preserve prime keys, reject any status before consuming.
- limb_partial_u32: each (coefficient, tile) has one exclusive writer.
  Each product uses umulExtended; at most 256 products per tile, so
  exact sum < 2^72 and three 32-bit limbs suffice. The fourth word is
  reserved zero. No shaderInt64 or float FFT required. Host validates
  lengths, tile count, descriptor size and dispatch limits. Signed
  magnitude orientation, recombination and carry across coefficient
  positions remain outside this shader. This schoolbook baseline is
  not an asymptotic improvement; NTT/CRT or a bounded FFT with exact
  reconstruction would be a subsequent comparison, not assumed exact.

The CPU semantic referee has executed 100,000 valuation checks
(33,446 overflow statuses), 56,190 exact partial checks and 105
complete GMP product reconstructions. This tests arithmetic, NOT
actual SPIR-V compiler or device semantics. The Vulkan runner is
source-written and uncompiled here. It explicitly refuses software CPU
devices, uses coherent mapped buffers, actual queue submission and
fence completion, and independently compares readback. No torch, no
silent fallback, no new Python computation. The runner does not yet
offload production midpoint joins; it is an acceptance adapter.
Its host-visible memory and per-job pipeline setup are deliberately
correctness-first, not performance mode.

Local acceptance command after installing Vulkan headers/loader,
glslangValidator, spirv-val, C++17 compiler and GMP:

    bash scripts/pi_gpu/run_integer_fibre_referee.sh 0

Select the actual hardware device index; the receipt prints device
name/vendor/device/driver. On gfx803 use the user's existing RADV
device configuration; no device feature or driver support inferred
from the source. No CI. The 90-second timeout per invocation and
30-second fence bound fail closed. Do not promote this source to
an accepted GPU backend before actual hardware readback passes.
Keep native GMP as comparator, measure upload/alignment, kernel,
download, carry/reassembly, exact division, trace and floor costs.


## Complete coefficient-to-word acceptance chain (source written)

The original 96-bit partials now have an exact integer-only consumer:
limb_reduce_u32 sums partials per coefficient with overflow/status
checks; limb_carry_init_u32 aligns the three shifted word streams
and builds the three-state carry transition; limb_carry_scan_u32
composes the ordered transitions at doubling strides; limb_carry_emit_u32
emits words and final carry. At each column, three words plus incoming
carry 0..2 sum to at most 3*(2^32-1)+2 < 3*2^32, so the outgoing
carry stays in 0..2. Original signs stay at the signed GMP boundary.
DASHI.Foundations.Paper9SPVCarryPrefixExact proves bounded quotient,
ordered carry composition and weighted radix normalization using the
existing decimal-source carry and partial-word arithmetic. Source only,
kernel pending. Classical carry-lookahead/prefix prior art and dashiCORE
original integer dispatch/prefix-scan architecture retain attribution.

The exact CPU semantic referee check_pi_gpu_carry_prefix.cpp has run:
105 complete products, 56,190 partials, 31,779 coefficient reductions,
192 arbitrary 96-bit coefficient streams, 67,125 columns, two refusal
controls. Independent GMP equality; exact source blobs verified. Existing
unused renamed original main warning only. The hardware-only script
now compiles and validates six shader modules, and the existing Vulkan
runner checks every reduction, init, scan round and final word readback
against the CPU model and independent GMP. It currently makes a new
buffer/pipeline submission and host readback per stage; this is a device
correctness referee, not device-resident production or a performance
claim. No shader compiler, Vulkan headers or GPU in the current runtime,
so real GPU acceptance is still unpaid. No fallback, no CI.

After hardware acceptance, weld the same shaders into reusable resident
buffers, pipeline objects, command-buffer batching and explicit
compute-to-compute barriers, then test exact signed midpoint joins
with common-factor reconstruction and exact division. Schoolbook
partials remain a correctness baseline; compare NTT/CRT or bounded FFT
with full coefficient bounds, exact signed reconstruction and measured
cost before promoting a production multiplication algorithm.


### Literal signed GPU source joins (source only)

Recovered concurrent carry-prefix shader chain and Paper9SPVCarryPrefixExact;
reuse existing six shader stages and per-stage independent readback.
Extract deviceProductWords from Vulkan referee, same checks, bounded 4096
limbs per input. New check_pi_gpu_literal_joins.cpp aligns actual source
prime support, invokes hardware valuation join, rejects overflow, checks
against existing ledgerJoin. Actual signed P/Q/T join consumes four device
products, host exact division and signed addition. Four literal original
intervals (0:2,0:17,3:19,0:65) compare all three coordinates with original
GMP split, and residual ledgers with decoded magnitudes. No software
fallback. Run appended to hardware referee with separate 90s limit.
Correctness-first per-stage submission/readback; not resident execution,
not full prefix/floor/certificate or performance acceptance. No GPU or
compiler executed in this cut. Next device seam: reusable resident pipeline
and buffer pool, ordered layer batches, full original receipt replay.

### P0 — dashiCORE resident ordered source execution (2 December)

Pinned donor dashiCORE ef186990e61d8c60cf85017467fcf7a3027bc2be:
gpu_vulkan_dispatcher.py device-local staging/batched dispatch,
vkfft_vulkan_py.cpp persistent plan lifetime and timing,
spv/comp/prefix_scan_blocks.comp shared memory geometry, and PR #3
b638829d3b4fe688b3cb9787b3f2ebee288d8644 BIDI parity/non-promotion.
Classical carry-prefix arithmetic and Vulkan/SPIR-V semantics separately
attributed; do not claim dashiCORE float FFT is exact integer arithmetic.
40339bd5bfa2 adds ordered block/offset shaders and refusal accumulation;
5ba4c7b0412c adds persistent native buffers, pipeline/descriptors,
reusable command/fence and bounded product batches; 46fa6020e751
connects original ordered midpoint tree and strict one-floor consumer.
Paper9SPVBlockCarryExact reuses runAppend for arbitrary block summary
and offset proof, source written, kernel pending.

Bound: <=4096 32-bit words per operand; <=8193 columns, <=33 summaries,
one summary workgroup. Eight dispatches per product (three prefix
dispatches replacing up to 14 global doubling dispatches).
Up to 16 products (four original midpoint joins) recorded serially in
one resident command buffer. Scratch reused; device local intermediate
buffers; host staging only inputs/output/status. All dependencies use
explicit conservative barriers. Coefficient status is reduced separately
and all outputs refused on any nonzero flag; injected bad final member
and recovery controls are source-written. Fence failure terminates,
no software fallback. The original stage-by-stage referee is retained.
Valuation deviceCut still uses separate submissions; exact division,
sign, sum and endpoint arithmetic remain host. This is bounded
acceptance, not a production speed claim or fully GPU-resident tree.
Full tree uses actual source leaf, height schedule, canonical postorder
factor sequence checked against independent walk, gcd check at every
join and original GMP root. Strict one-floor candidate at 32/128/512
digits compared with original certify digest; not production immutable
receipt sealing. Trace text here is an exact diagnostic, not the canonical
binary publication receipt.

Executed exact-source CPU test: BLOCK_SCAN_CPU_PASS cases=110
columns=163612. Source blob check_pi_gpu_block_scan.cpp
919b542cd244f5cb311243151740cfd45376ce63; original CPU fibre
fb800197225cc06059649c4f2a4be8288939b842; carry model
85f568fd63e0cef6e2f3a680a2ca767eb9cc96b0. Local g++ C++17/GMP,
only unused original helper and renamed main warnings. Independent JS
model 104 cases / 150544 ordered-map columns. No shader compilation,
hardware execution or Agda kernel check available in this runtime.
Run script scripts/pi_gpu/run_resident_referee.sh (90s bounds) after
original hardware referee; no CI.

Remaining P0: actual shader compilation and real device stage/readback
acceptance; fix any typing/compiler defects; batch valuation and
amortize transfers across dependent layers, retain native immutable
receipt consumer; build scalable exact NTT/CRT or rigorously bounded
VkFFT coefficient reconstruction (schoolbook remains quadratic).
Measure original GMP vs resident and scalable candidate with identical
certification scope, matched wall/submit/fence/RSS/VRAM, then choose
consumer-specific frontier. No dependence on P1/P2 totality/normality.

### P0 scalable exact multiplication — NTT/CRT (2 December)

39b54e91906b adds pi_gpu_ntt_exact.hpp, check_pi_gpu_ntt_exact.cpp and
limb_ntt_butterfly_u32.comp. Classical NTT, CRT and Montgomery arithmetic
retain prior-art attribution; dashiCORE supplies persistent transform
execution geometry, not an exactness claim for floating VkFFT.
Split u32 into radix-65536 digits, power-of-two transform length >=
2*(na+nb)-1 and <=2^21. Primes 998244353 and 1004535809, root 3;
primality and exact 2^21 order checked. Coefficients bounded by
2*min(na,nb)*65535^2 < p0*p1; reconstruct c=x+p0*((y-x)*p0^-1 mod p1),
check bound and final zero carry. Montgomery R=2^32, q=lo*(-p^-1)
mod R; upper<2*p<2^31, so device umulExtended/uaddCarry suffice.
Native exact-source C++17/GMP execution:
NTT_CPU_PASS montgomery=200000 products=27 words=181377 refusal=1.
Includes 32768 x 16385 u32 words (zero/all-max/random). Header blob
9c046e2de9cd383d1ef3bef5e26d30d001d8b90a, test blob
1a49c05bb9befb462bab65fabafab3cde170818f and original integer-fibre
fb800197225cc06059649c4f2a4be8288939b842 verified. Only renamed-main
warning. No GPU compilation, kernel acceptance or performance claim.
Remaining: resident bit reversal/encoding, twiddle upload, forward and
inverse stages, pointwise multiply, CRT/carry and full native source
consumer; benchmark against GMP and resident schoolbook under equal
certification scope. No CI.

### P0 — bounded dual-prime staging chunks

The existing resident twiddle atlas is reused. Pack ordered product shapes into chunks of total transform length at most the existing capacity. Each slot of length n at offset o owns upload [4o,4o+4n) and download [2o,2o+2n). Its two prime lanes own disjoint halves. Scratch A/B is reused only after conservative transfer/compute barriers; one fence/readback per chunk, no intermediate host observation. All shapes are validated before the first submission. Independent CPU residues and GMP equality remain mandatory; no fallback. One full-capacity product now needs one submission rather than two; small products can share a submission. Upload capacity unchanged; download increases by one capacity of u32 words. No measured speed claim. Mixed-shape chart regression, hardware submission-count assertion and invalid late-member refusal/recovery added. Hardware, shader and proof-kernel execution remain pending. Canonical production receipt integration and equal-scope speed selection remain P0.

### P0 — canonical GPU candidate publication and dual-prime geometry

The original receipt and factor writer is now a shared C++ header, extracted without changing its literal encoding. The GPU tree emits its own checked canonical postorder factor bytes; the same original window and receipt writer consume the actual device-derived root and adjacent literal leaf. Both bounded GPU modes are explicit candidates in the existing bundle authority (no alternate publication path); the local referee compares the three literal member hashes with GMP at 32, 128, 512 digits. Hardware mode is explicit, no software fallback. Source cutoff is still bounded at 256, candidate digits at 3000; this is not a scalable production tree yet. Device/shader/full translation-unit execution is pending. CPU exact scheduler header blob 97df18d3916cd8aa2f303adc4262f2e4be112c25 locally compiled: 5120 requests, 43520 slots, 15811 chunks vs 87040 serial prime submissions, invalid late shape refused. This is scheduling evidence only. See [address geometry](../../Docs/proofs/Paper9NTTBatchGeometry20261202.svg) and [Agda weld](../../DASHI/Foundations/Paper9SPVNTTBatchExact.agda). The algebraic address/order proof is source-written, kernel pending. Remaining: remove repeated CPU comparator cost only under an explicit independently replayed production admission policy, batch valuation submissions, scale the tree beyond 256, benchmark matched scope on RX 580. No CI.

### P0 — batched valuation and live tree frontier

The original per-join valuation referee is retained. The whole source tree now concatenates separate ordered prime-key charts for up to four independent joins into one valuation dispatch; empty charts consume no rows, and each result is independently checked against its original CPU ledger. Child arithmetic and ledgers are released immediately after their unique parent consumes them; addresses and canonical factors stay available for postorder publication. Default cutoff cap 256 remains; explicit PAPER9_GPU_MAX_CUTOFF allows a bounded larger pilot up to 2^20, with arithmetic capacity checks and no fallback. This is a configured source bound, not measured large-scale device acceptance. The campaign checkpoints bind the compiled binaries, shader bytes, replay owners, selected device/configuration and boot identity; checkpoint resume replays immutable bundles and reports progress/rate/ETA. Shared receipt format fixture runner added. Local exact-header C++/GMP harness: 7 depths (0..3000), 342 factors independently replayed, retained 16-digit fixture blob 6a34d216c058dc39a4ffa7fd9ab898c3642fcc74 matched; SymPy address identities 4/4. Full translation-unit and physical device tests remain pending. No CI or kernel claim. Continue P0: persistent valuation owner, nonduplicative final-replay production admission, scalable CRT/carry device placement and matched measured frontier; retain all exact comparators.

### P0 — explicit replay-only candidate and persistent valuation

Recovered concurrent retained GPU forest/session; it keeps its exhaustive join checks. The literal whole-tree GPU modes gpu_ntt_replay and gpu_schoolbook_replay emit private unadmitted coordinates, require receipt+trace paths, retain shape/range/status, exact divisions, canonical GCD, cheap valuation parity, positive denominators and strict floor checks, and omit per-product CPU NTT/GMP, duplicate materialized residual ledgers, duplicate complete root walks and final CPU digit producer. The existing independent original-source replay is mandatory before immutable publication; no kernel claim and no software fallback. Exhaustive modes remain separate. Persistent valuation uses the existing resident Vulkan owner and grows geometrically within device limits; both full tree and retained forest reuse the pool across batches. Original per-join and per-batch Job paths remain diagnostic comparators. No physical device acceptance claimed.

### P0 — device CRT and carry candidate

New limb_ntt_crt_group_u32 shader reconstructs both exact prime residues with 32-bit Montgomery products and two-word coefficients. Pair adjacent radix-65536 coefficients as c[2i]+65536*c[2i+1], then reuse the original three-word radix-2^32 carry init, ordered doubling scan and emit kernels. All padded residues checked; coefficient bound and refusal status retained; extra output words and final carry must be zero. The two residues remain device local; only normalized product words and status reach the host. New explicit gpu_ntt_device exhaustive and gpu_ntt_device_replay modes retain original host-CRT referee. Same immutable publication authority; no fallback. Existing global doubling scan is a correctness-first device CRT lane, not yet hierarchical for large N. Matched campaign extended to 21 jobs (7 modes × 3 depths); preserves existing CPU-only modes and forest session. Device shaders and full Vulkan translation unit not executed here. No speed or kernel claim.

### P0 — CRT grouping proof and hardware refusal controls

Existing Paper9SPVNTTCRTExact already owns bounded coefficient uniqueness via coprime product divisibility; no duplicate CRT theorem. Paper9SPVNTTGroupedCarryExact proves exact adjacent coefficient radix conversion and connects to Paper9SPVCarryPrefixExact. Independent Python arbitrary-precision word model ran 100000 CRT pairs, 40 full products including all-max/zero, five range/padding/bound refusal controls. Added to local NTT referee. Actual device test runs both host-residue and device-CRT modes over zero/max/random products, injects refusal into the final member and checks recovery, and compares persistent valuation against the original per-job device referee across growth and reuse. Hardware execution and Agda kernel remain pending. No CI or performance promotion.

### P0 — scalable hierarchical CRT carry

Use the original block/offset SPIR-V kernels recursively. Each 256-column block emits its ordered prefix and summary; a second level scans summaries, and a third single workgroup scans at most 17 super-summaries at maxN. Then compose offsets in the original order. Prefix dispatch count is 1 for <=256 columns, 3 for <=65536, and 5 above that through maxN/2+2 columns. Prior global-doubling CRT remains an explicit hardware comparator; the device bundle candidate uses hierarchy. Reuse dead residue scratch Spare/Boperand and consumed Coeff after refusal and carry-init; no new coefficient representation. Added hardware referee modes for global and hierarchical scans, independent refusal recovery. Physical execution pending; dispatch count is not speed. No CI.

### P0 — executed finite CRT and full-capacity scan audit; matched campaign

Exact committed CRT model blob d3953556d1f469dd4b58fd4cbbb716f759b69920 reexecuted locally: 100000 pairs, 40 integer products, 5 refusal controls. Independent recursive scan model: 1255689 columns including 1048578, arbitrary three-state maps and noncommuting order, all match sequential composition. The local hardware runner includes both global and hierarchical device CRT. Configurable matched bundle campaign: PAPER9_GPU_BUNDLE_DEPTHS, PAPER9_GPU_BUNDLE_MODES, PAPER9_GPU_BUNDLE_REPS (1,3,5). Defaults preserve 21 jobs. Every arm has identical literal proof scope, rotates order, reports median producer/replay/publication/total/RSS, and checkpoints per occurrence against compiled source and verifier identity. Each candidate+replay job bounded to <=90 seconds, including outer process group; no new timing claimed. Repeated bundle publications may exercise idempotent existing-bundle path. Default NTT transform cap and cutoff are configurable; unsupported sizes refuse, no fallback. Remaining P0: physical device/shader and full translation unit acceptance, genuine matched large-scale performance frontier, scalable independent replay cost and retained forest replay-only mode. No CI or proof-kernel claim.

### P0 — retained forest replay-only integration

Reused the actual stable forest and canonical trace cache, not a second association implementation. Explicit gpu_ntt_forest_replay, gpu_schoolbook_forest_replay and gpu_ntt_device_forest_replay modes use the same immutable session publisher; all occurrences must replay before any publication. Candidate-only policy skips repeated per-product GMP and materialized ledger checks but keeps GCD, exact division, positive denominator, shape/status guards and canonical ledger agreement. Retention is private untrusted arithmetic, not proof authority; CPU tiles remain explicit. The existing exhaustive forest modes remain unchanged by default. Device-native CRT and recursive carry are available on the retained replay path. Physical hardware and complete session acceptance pending.

### P0 — independent native compact-trace replay

Native verifier is a standalone C++17/GMP integer consumer: no producer, valuation atlas, GPU, original split or receipt-writer includes. Reconstruct original indexed midpoint leaves and factor witnesses; exact divisions, actual signed root and adjacent triple, strict square-root and raw corners, decimal floor, digest and all shallower quotient/cross checks. Explicit bounds digits<=100000000, cutoff<=10000000, bits<=400000000; compact P9GCD1 only (legacy textual traces stay on the Python reference). CLI --native-replay selects an independently built local verifier, never the candidate executable; failure/timeout has no fallback. Both native and Python engines publish identical manifests; engine is recorded outside content address. Original Python remains default. Tested local exact source compiled -O3 -std=c++17 -Wall -Wextra -Werror, Git blob 47029f4d979b278b6ce3dc3579101ecb829fc68d; 11 independently generated fixtures from 0 to 100000 digits, 27 malformed-input controls, all passed. At 100000 digits one observed native process replay 0.116 s (not a matched benchmark). Integration and differential original-owner campaign remain to be run. No physical GPU or kernel acceptance claim.

### P0 — native replay differential and equal-verifier GPU comparison

Committed standalone regression check_paper9_native_replay.py exact local blob 4f8439fe7a90ea22c40ecbbc8af109546f4e125f: 11 independent generated fixtures plus seven existing original-writer fixture pairs (54 successful replay invocations over three repetitions), 27 refusal controls. Local median native process replay 0.1023 s at 100000 digits; no measured comparison against the original Python owner yet. --reference runs the actual Python owner with alternating order and identical bytes and prefixes. The receipt runner builds the native verifier and executes both reference comparison and publication attacks for both engines. GPU matched campaign explicitly selects PAPER9_GPU_REPLAY_ENGINE=python|native, uses same engine for every arm, fingerprints binary/source, and rejects stale checkpoint engine. The native CLI is compact-only and intentionally has no fallback. Hardware and full cross-engine publication runner pending. No CI.

### Optional scalable NTT and durable GPU sessions

* `PAPER9_GPU_BLOCKED_NTT=1`: exact limb-block overlap-add above a single transform capacity.
* `PAPER9_GPU_NTT_GROUPS=2` (up to 4): separate compute queues and pools, fails if unavailable. Use only NTT modes. Extra device memory and atlas setup are charged; no physical overlap claim.
* GPU forest publisher accepts `--checkpoint-out` and `--resume-checkpoint` with `--session-budget`. Restores use independent CPU source verification; snapshots are untrusted, not proof-bundle members.
* `PAPER9_GPU_CHECKPOINT_REFEREE=1` on `run_gpu_forest_referee.sh` adds cross-process checkpoint tests. Default remains the existing campaign. Multi-queue tests can be requested via the NTT hardware referee.

### P0 — measured native replay crossover and matched session campaign

Local three-repetition differential on the exact committed C++ verifier and extracted original Python compact replay/receipt/prefix functions (not full checkout): 18 fixture occurrences, 54 successful native/Python parity comparisons. Native process startup included, Python in-process. At 10000 digits native 0.00958 s / Python 0.03361 s (3.51x); 50000: 0.04231 / 0.34027 (8.04x); 100000: 0.10008 / 0.99823 (9.97x). Small depths Python wins due to process startup; no universal promotion. Local extracted single-candidate publication functions also exercised both engines using authentic 16-digit fixture and five controls each: both accept same bundle ed7be19c20f9a1510960f0b6ca7536807a4f550e871a6906ec3ece8af37fd247 and refuse missing marker, truncated/trailing trace, altered root without publishing. This is extracted-function acceptance, full repository runner remains pending. Native engine now selectable in retained GPU forest and both existing CPU throughput campaigns, identical scope and engine-bound checkpoint identity. Fixed actual CPU throughput scripts accidentally invoking the new receipt header by dependency index rather than the proof-bundle Python entrypoint. GPU forest campaign runs bounded producer+replay worker groups (85s), no path-dependent binary fingerprint, and verifies every resumed bundle with selected engine. Remaining: full host GPU compile/shader/device acceptance; large matched frontier, independent verifier retained-subtree caching as further optimization; external benchmark. No CI or proof kernel execution.

### P0 — retained verifier acceptance and proof cut

Exact timed native verifier blob 23eafbbe84bdbcdbaa53522348e52ec6f4ff6b8b locally compiled with -Werror and reran eight cold/warm requests plus eight 128-KiB constrained-cache requests; parity, accounting and all four corruption controls pass. Actual extracted publication functions (not the full repository/session wrapper) exercised Python, native-cold and native-warm over six occurrences at 10000 digits; identical immutable bundle 56021592d445b28b4e1b8f1acc41985ed59b49076c9682ad411aea0557c74688, four late-occurrence refusals plus post-prepare trace mutation refused without publication. Committed check_paper9_replay_session_publication.py regression; full checkout wrapper execution still pending. Paper9IndependentReplayReuseExact reuses L.Cut, L.reopen, L.scaleCancel and original signed source leaves to prove fixed-factor-plan uniqueness and key-equality substitution. Source-written only; concrete byte decoder refinement and kernel execution explicitly outstanding. Retained verifier caches are process-local, never restored from producer checkpoints. No CI. Next P0 performance work: remove duplicated endpoint products by the existing strict-cross/coarsening theorem only where independent proof acceptance is preserved; measure verifier phase costs and complete matched physical RX580 campaign.

### P0 — shared corner construction and full verifier acceptance

Corrected two instrumentation indentation warnings. Shared mode now computes the parent numerator once, transports it by the literal adjacent Q multiplier, uses the positive dyadic shift for both denominators, and consumes the already grammar-checked, exactly parsed floor decimal string rather than round-tripping via GMP. Audit mode compares literal corners, residuals, original floor string and all previous exhaustive checks. Default direct mode retained. Local full standalone verifier source matches Git blob 028480d2b7961de666abdd4c983f4215e65924e1; cache header and residual header match their committed blobs. Compiled -O3 -std=c++17 -Wall -Wextra -Werror. Endpoint regression blob 2f11fbca91399adcb0c8210614f790e86813c7ab executed against independently constructed Python fixture/control functions (equivalent local extraction, not full checkout). 99 successful single-replay invocations across 11 precisions through 100k digits, 81 malformed-input refusals, 18 successful warm-session occurrences at 10k/50k/100k. Direct/shared/shared-audit result JSON identical. Three alternating repetitions, includes native process startup; observed median complete verifier wall at 50k 0.0296981/0.0267594 s, 100k 0.0698899/0.0595176 s direct/shared (14.84% reduction at 100k). At 100k direct/shared median phase: coordinate 8.293/8.636 ms, corner 24.486/21.158 ms, residual 8.811/5.127 ms, prefix 4.120/1.179 ms, trace 12.737/13.321 ms; corner parsing/construction is now dominant. These are local verifier-only timings, not producer+publisher or GPU throughput. Both existing CPU and GPU campaign fingerprints bind endpoint mode, profile flag and new header; no mixed-mode checkpoint reuse. Remaining: full repository integration campaign, concrete decoder and signed dyadic cancellation proof kernel, physical GPU acceptance and matched external fastest-certified benchmark. No CI.

### P0 — explicit format comparison and representation identity

PAPER9_RECEIPT_FORMAT=expanded|factorized is part of both CPU throughput and GPU bundle/forest checkpoint fingerprints, with identical representation across arms. Native compact unsigned lexical fields reject negative spelling (including -0), matching the Python compact decoder. Added mixed expanded/factorized publication regression: same trace/prefixes, distinct content addresses, Python/native verification parity, representation-downgrade refusal and later malformed occurrence refusal before publication. The retained verifier uses exactly the same authenticated trace across schemas. Receipt-format referee now runs both actual shared-writer forms, exact Python expansion comparison and mixed publication test. These full integration tests are source-written; executed local native arithmetic/format metrics are recorded separately. No physical GPU or kernel acceptance.

### P0 — retry closure and endpoint campaign identity

Local exact schedule referee check_pi_p0_factorized_retry.cpp blob 7485b228dab632f2faf9784b5de16ea3ab083bc3 compiled -O3 -std=c++17 -Wall -Wextra -Werror with actual affine repair owner 2fff5404c755a4f8c464b93d53de4a09cdafb0a2 and exact factorized/peeled endpoint test. Initial test harness timed out due to unsigned test-guard underflow at d=0; corrected saturating subtraction and explicit cutoff cap. Final bounded campaign 48/48, 24 root-only repairs, 15 series extensions, 24 basis reuses, identical output/final n/bits/attempts and repair categories. Square-slack repair count zero, so that positive subtype is not covered. This is an isolated schedule referee, not the full production wrapper. Both CPU and GPU matched campaigns bind producer endpoint policy and header into checkpoint fingerprints. Added Paper9ProducerFactorizedEndpointExact source-written quotient-gap identity and adjacent transports, reusing existing SharedResidual. Concrete GMP/positive-scale refinement and proof kernel remain unexecuted. Original full-wrapper comparison and physical RX580 gates pending. No CI.

### P0 — original resident π producer fused NTT
Original ResidentNTT::recordLane is already called by the literal midpoint tree, checked batch joins and persistent ForestSession; do not create a Python bridge or replace the receipt authority. New opt-in PAPER9_GPU_FUSED_NTT=1 chooses adjacent two-stage exclusive four-slot codelets in the original butterfly shader (same 5-word ABI, high bit of halfStage). Atlas slices at base and base+h, both prime/direction lanes, original normalization and CRT/carry/refusal untouched. One invocation reads all four words before writing; no intra-dispatch cross-invocation dependency. Each transform uses ceil(log2(n)/2) stage dispatches instead of log2(n), leaving the odd final stage unchanged. Original radix2 default retained pending physical comparison; both bundle and forest campaign identities bind the flag. Grouped queues propagate it explicitly. Literal shader referee now compares fused dispatch to two original dispatches and independent strided DFT; actual hardware referee uses both paths and retains blocked, refusal, tree and receipt checks. No GPU or kernel acceptance claimed.

Concrete source transport: Paper9SPVNTTFusedWordExact defines inverse four-slot chart and exclusivity, literal add/sub range and residue, dependent Montgomery encoded operations using original concrete lanes, exact skip-one, and typed four-output two-stage composition. No new prime assumption. SPIR-V binary instruction semantics, actual Vulkan and Agda kernel remain separate. Standalone literal shader test (shader blob 4dcca48615e8f2148b4b99c56fe2479b4a3a5110) compiled locally -O2 -std=c++17 -Wall -Wextra -Werror (unused shader zero suppressed), PASS 1092 cases,4718640 output coordinates,1572880 exclusive addresses,150 scalar word checks, both primes and directions through n=16384; exact shader, restricted source translation, not Vulkan. Test source local Git blob b437e643f802c5482c08970d3b84a69d49c2e8c8. No CI.

### P0 — actual resident fused carry emission
Opt-in PAPER9_GPU_FUSED_CARRY=1 on the original device-CRT candidate uses the existing local block prefix and compact global block prefix directly in limb_carry_emit_blocks_u32. Both two-level and three-level summary paths skip one full-width offset materialization and its readback by the emitter; one-block path unchanged. Original separate all-NTT-slot refusal reduction and active product-width carry admission retained. No host normalization, no change to tree or receipt bytes, no new backend. Original grouped queues use the same pipeline. Both campaign fingerprints bind flag and actual shader bytes. Original literal hierarchy referee extended with exact fused vs offset+emit parity including arbitrary carry maps; hardware referee compares original and fused products, retains refusal and blocked/tree tests. Paper9SPVFusedCarryEmitExact reuses original ordered block-summary theorem for preceding local prefix, final carry, and modular digit. Kernel and Vulkan acceptance pending.

Executed original literal hierarchy referee: all 8 local Git blobs matched committed sources (fused emit 0024bf8117e5691e060cf3321969b936eabffbdb; C++ d8528bc5d8d3bdb963f4f1dbc4f3a943057c3afe; wrapper af0cfa18a2d6d771b4fdaca4be7710ab616e85b6; scalar translator 9a4a5da3e04a4e099f962183a88ce05b3f6d4557; original block 180087b78d01188ce6a6dcb19c901f9a3c74b278, offset c5aa3afa77923ad9686b749f2239d37ab94a482d, init b8edaa854c7d15a0a9535d9866ab3389b659a992, emit 541de75a0127c6a21cc09c9b588b4b583e5ad7e7). Local timeout90 compiled -O2 C++17 -Wall -Wextra -Werror; PASS 13 sizes through 1048578 source records,1255686 arbitrary-map prefixes,1255712 carry columns,2511424 fused word comparisons. Synchronous block barrier model only. New Paper9SPVNTTFusedStageExact constructs virtual first-stage buffer, proves actual four slots coincide with both original DIT stages, partitions second-stage frequency into low/high halves, and advances original Flat invariant twice from concrete four-store equations. The three new proof roots are in run_paper9_backend_kernel.sh. Actual field/word-to-physical-store binding, unsigned SPIR-V instruction correspondence, kernel execution and device acceptance remain separate. No CI.

### Matched original-producer fusion matrix
PAPER9_GPU_BUNDLE_FUSION_MATRIX=1 selects reduced GMP and all four original device-CRT independent-replay combinations (00,10,01,11), with same binary, shader bytes, proof format, replay engine, depth and rotated order. Variant labels are campaign keys only, original manifest mode remains unchanged. Each GPU row reports actual fused dispatch and carry product counts; disabled-path activity refuses. Zero activity on an enabled arm is reported rather than promoted to a speedup. All file hashes across all arms must match. Actual physical and external fastest-pi comparison pending. No CI.

### 2026-12-07 — P0.1 bounded durable CPU receipt acceptance

Reuse [dashiCORE #5 check_dashi_p0_host.py](https://github.com/chboishabba/dashiCORE/blob/cd10f1f9a70eeb850ea5f0235dc71b85f9500d8f/check_dashi_p0_host.py)'s bounded per-step evidence pattern (DASHI donor, not another numerical algorithm). Original receipt-format shell entry is now a thin wrapper over a single 31-step CPU plan. Retain all original fixture/trace/reference/native/cut/endpoint/repair tests. Add real B.produce and B.produce_session acceptance over expanded/factorized and Python/native engines (4 single calls, 4 sessions, 20 session occurrences, repeated 4096-digit root above independent cache threshold), and original publication-failure controls in each format.

Default output is retained temporary directory; explicit --output outside source tree and --resume for durable local runs. One lock, 90s maximum per subprocess group, inherited publisher group, fail-stop ordered steps, unique log per attempt, incremental atomic fsync receipt, digest of produced binaries/fixtures/logs, source/compiler/Python/plan identity at start and before final PASS. Resume only verified unchanged prefix; failed/changed artifacts reopen suffix, changed source identity requires new campaign; SOURCE_CHANGED invalidates all prior steps if original source later restored. Remove inherited PAPER9/PYTHON flags so tests own policies. Source scope includes scripts source files and pinned 16-digit reference; not a hermetic linked-toolchain attestation or protection from malicious local modification. No CI, Vulkan, reset, kernel, or physical admission.

Executed local exact supervisor source and control test (Git blobs e2463665425ab7dd2fbff4bb4407b3010c108cfe / 7c198c9370ab7ed8e3f6bd5763c0f10f9df3542c), with real subprocesses: failure/resume, artifact and log invalidation, identity refusal, terminal source mismatch and reopen, concurrent lock refusal, timeout kills descendant, unique 31-stage plan. Integration/fixture scripts syntax-checked locally, not full producer execution. Source transfer into current local container blocked (connector reads available, raw pinned file transfer unavailable, no checkout); retain P0.1 as open until actual complete CPU acceptance. No new arithmetic or hardware bypass. 

### P0.1 — actual selected CPU source-bound acceptance and lexical parity

Recovered exact original shared fixture writer, native independent verifier translation unit and all needed headers, original Python replay/trace/bridge modules and pinned 16-digit receipt by connector read and local verified blob copy (no checkout). Executed six actual plan steps through the new supervisor: build-fixture, expanded-writer, expanded-reference, build-replay, factorized-writer, factorized-expansion. First pass exposed a cross-engine lexical discrepancy: original Python expanded parse accepted digits -0 on actual zero-depth fixture while native refused. Reject -0 in all expanded integer fields; factorized grammar already strict. Extended real writer reference step to run both representations through native direct/shared/shared-audit including exact cut audit, against actual Python readout. Rebuilt/reran six selected steps, 7 fixture pairs through 3000 digits, 42 native/Python comparisons and 4 negative-zero refusals, exact expanded reconstruction and identical traces; pinned 16-digit receipt byte identical. Exact updated source blobs bridge 397c30f5051281ac6b74b4ac90f9c142547dff7c, fixture test 16cb2d66dd601d0df5e0aff53a2995afa8f4dbff, host 9893f82f2b0a050eaa756e9b89449987d0a9a343. Receipt: scripts/data/outputs/paper9_host_selected_cpu_20261207.json. Selected scope only; full 31-stage CLI campaign, actual full GMP producer build, publication, proof kernels and physical GPU remain open. No CI.
