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
