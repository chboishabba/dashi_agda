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
