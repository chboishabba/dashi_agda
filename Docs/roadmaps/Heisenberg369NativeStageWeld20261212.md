# Native Heisenberg 369 stage weld — 12 December 2026

Original receiver: Heisenberg369FullFourierWeld20261212.md. Native owner remains dashiCORE PR #5, not a second compiler. Native commits a4e67f5d (bounded Rust plan, compact resident shader, ABI/metadata/producer admission), d7d1f9c3 (host and build gates), 6ba4c30e (executed host receipt).

## Exact plan and resource geometry

Original input index 3*(a*d+b)+c, d=3^r, r=1..6. The positive-exponent forward stage order is centre, r b-trit axes (all central phases), r a-trit axes (only centre-zero, other phases copy), then sector-major reindex. The inverse exactly reverses these stages, uses negative exponent and divides each active radix-three butterfly by 3. Its pack/unpack is the original F3 digitwise map (y,x)<->(y-x,sx), not integer arithmetic mod d. For r=6, N=1594323, 14 resident stages, at most 24912 groups per dispatch. One immutable three-root table; no dense gather metadata. Keep the ordinary MAX_N gate unchanged. The shader has the original radix-three butterfly arithmetic and existing resident prefix/retirement protocol. Physical device limits still checked by existing owner; no GPU execution or timing claim.

## Fresh local acceptance

- Original Agda-side exact cyclotomic Python receiver blob f394b5c20ea1f6fc38ebde6230ff02c255f674d8 matched locally; ran with extracted original butterfly/root bodies, exact round trips 27,243,2187 PASS.
- Native JS exact F7 address reproduction: all ranks 1..6, 999 direct representation coefficient comparisons, all 44641044 forward/inverse output writes at rank 6 checked exactly once, bijective reindex. Not native shader execution.
- Matching native Python compiler blob 3ec3805f70eb946f5ac60e0df104ec9bc30b578a and test blob e00d4d84769fedca0b139d89a0355a645fd948ef, executed with explicitly mocked Rust schedule and locally extracted relevant original plan/descriptor/metadata/producer bodies: 24 plans, 216 stages, 12 precision/rank numerical cases and 36 expected refusals PASS. Worst relative L2 roundtrip FP32 2.52656803922946e-7, FP64 4.0677623038256304e-16. This is not a full repository checkout or compiled Rust/GLSL result.
- Native build and bounded host orchestration now register the new Rust binary and shader variants. No Rust/Cargo/glslc/spirv-val/Agda or device in local environment. No CI, physical execution, speedup, general error theorem, or kernel acceptance.

## Next controlling gates

1. Generic Agda factorization/inverse/ordered group-algebra multiplication on existing owners, then kernel gate. Do not make another Heisenberg carrier.
2. Native exact-head Rust and FP32/64 SPIR-V build; full checkout host acceptance, compiled instruction differential, then safe physical execution under existing GFX803 admission. The current native shader is forward/inverse transform, not native dense non-Abelian convolution; integrate selected monomial/structured consumers and block matrix products only as required by actual operators.
3. Reduce global passes by fusing independent ternary axes and retaining selected central sectors, preserving exact bypass and phase signs. Charge all resident traffic and matrix products, not merely FFT arithmetic.
4. Physical Yang–Mills neutral attenuation is a separate source-owned estimate; this finite group does not identify the physical neutral sector or prove a gap.
