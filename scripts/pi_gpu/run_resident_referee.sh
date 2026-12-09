#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra check_pi_gpu_block_scan.cpp -lgmpxx -lgmp -o "$work/block"
timeout 90s "$work/block"
shaders=(valuation_join_u32 limb_partial_u32 limb_reduce_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32 limb_carry_block_u32 limb_carry_offset_u32 limb_refusal_u32)
args=()
for shader in "${shaders[@]}"; do
 timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
 timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
 sha256sum "$shader.comp" "$work/$shader.spv"
 args+=("$work/$shader.spv")
done
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra -Wno-missing-field-initializers -pthread check_pi_gpu_resident.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/resident"
timeout 90s "$work/resident" "${args[@]}" "${1:-0}"
