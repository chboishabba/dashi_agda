#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
timeout 90s "$cxx" -O3 -std=c++17 -Wall -Wextra check_pi_gpu_ntt_exact.cpp -lgmpxx -lgmp -o "$work/cpu"
timeout 90s "$work/cpu"
timeout 90s "$cxx" -O3 -std=c++17 check_pi_gpu_ntt_blocked_reduced.cpp -lgmpxx -lgmp -o "$work/blocked"
timeout 90s "$work/blocked"
timeout 90s "$cxx" -O3 -std=c++17 -Wall -Wextra check_pi_gpu_ntt_atlas.cpp -lgmpxx -lgmp -o "$work/atlas"
timeout 90s "$work/atlas"
timeout 90s "$cxx" -O3 -std=c++17 -Wall -Wextra check_pi_gpu_ntt_batch.cpp -lgmpxx -lgmp -o "$work/batch"
timeout 90s "$work/batch"
timeout 90s python3 check_pi_gpu_ntt_spectral_model.py
timeout 90s python3 check_pi_gpu_ntt_stage_model.py
timeout 90s python3 check_pi_gpu_fused_literal.py
timeout 90s python3 check_pi_gpu_literal_shader.py --cxx "$cxx"
timeout 90s python3 check_pi_gpu_literal_hierarchy.py
timeout 90s python3 check_pi_gpu_ntt_crt_group.py
timeout 90s python3 check_pi_gpu_ntt_hierarchical_carry.py
shaders=(valuation_join_u32 limb_ntt_reverse_u32 limb_ntt_butterfly_u32 limb_ntt_product_u32 limb_ntt_crt_group_u32 limb_refusal_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32 limb_carry_block_u32 limb_carry_offset_u32 limb_carry_emit_blocks_u32)
args=()
for shader in "${shaders[@]}"; do
 timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
 timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
 sha256sum "$shader.comp" "$work/$shader.spv"
 args+=("$work/$shader.spv")
done
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra -Wno-missing-field-initializers -pthread check_pi_gpu_ntt_resident.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/ntt"
timeout 90s "$work/ntt" "${args[@]:0:4}" "${1:-0}" "${2:-4096}"
timeout 90s "$work/ntt" "${args[@]:0:4}" "${1:-0}" "${2:-4096}" "${args[@]:4:5}"
timeout 90s "$work/ntt" "${args[@]:0:4}" "${1:-0}" "${2:-4096}" "${args[@]:4:8}"
