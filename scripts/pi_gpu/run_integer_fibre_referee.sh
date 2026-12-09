#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
device=${1:-0}
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra -Werror check_pi_gpu_integer_fibres.cpp -lgmpxx -lgmp -o "$work/cpu"
timeout 90s "$work/cpu"
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra check_pi_gpu_carry_prefix.cpp -lgmpxx -lgmp -o "$work/carry"
timeout 90s "$work/carry"
for shader in valuation_join_u32 limb_partial_u32 limb_reduce_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32; do
    timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
    timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
    sha256sum "$shader.comp" "$work/$shader.spv"
done
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra -Wno-missing-field-initializers vulkan_integer_fibre_referee.cpp -lvulkan -lgmpxx -lgmp -o "$work/gpu"
timeout 90s "$work/gpu" "$work/valuation_join_u32.spv" "$work/limb_partial_u32.spv" "$work/limb_reduce_u32.spv" "$work/limb_carry_init_u32.spv" "$work/limb_carry_scan_u32.spv" "$work/limb_carry_emit_u32.spv" "$device"
timeout 90s "$cxx" -O2 -std=c++17 -Wall -Wextra -Wno-missing-field-initializers -pthread check_pi_gpu_literal_joins.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/literal"
timeout 90s "$work/literal" "$work/valuation_join_u32.spv" "$work/limb_partial_u32.spv" "$work/limb_reduce_u32.spv" "$work/limb_carry_init_u32.spv" "$work/limb_carry_scan_u32.spv" "$work/limb_carry_emit_u32.spv" "$device"
