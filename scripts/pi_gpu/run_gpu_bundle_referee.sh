#!/usr/bin/env bash
# Build native GPU candidates and original GMP comparator; authenticate all
# three using the same independent bundle authority. No CI/software fallback.
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$(realpath -m "${1:?usage: run_gpu_bundle_referee.sh OUTPUT_ROOT [DEVICE]}")
mkdir -p -- "$root"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
export PAPER9_GPU_SHADER_DIR="$work"
export PAPER9_GPU_DEVICE="${2:-0}"
shaders=(valuation_join_u32 limb_partial_u32 limb_reduce_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32 limb_carry_block_u32 limb_carry_offset_u32 limb_refusal_u32 limb_ntt_reverse_u32 limb_ntt_butterfly_u32 limb_ntt_product_u32)
for shader in "${shaders[@]}"; do
 timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
 timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
 sha256sum "$shader.comp" "$work/$shader.spv"
done
timeout 90s "$cxx" -O2 -std=c++17 -pthread pi_gpu_bundle_candidate.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/gpu"
timeout 90s "$cxx" -O2 -std=c++17 -pthread ../paper9_gmp_native_certificate.cpp -lgmpxx -lgmp -lcrypto -o "$work/gmp"
i=0
for d in 32 128 512; do
 for mode in fused_reduced gpu_schoolbook gpu_ntt; do
  binary="$work/gpu"; [[ "$mode" != fused_reduced ]] || binary="$work/gmp"
  # Existing authority uses a bounded process group and atomic publication.
  python3 ../paper9_gmp_proof_bundle.py --binary "$binary" --root "$root" --depths 0 16 "$d" --mode "$mode" --timeout 90 > "$work/$d-$mode.json"
  i=$((i+1)); printf 'GPU_BUNDLE_PROGRESS completed=%d total=9 mode=%s digits=%s\n' "$i" "$mode" "$d"
 done
 python3 - "$work" "$d" <<'PY'
import json, pathlib, sys
p=pathlib.Path(sys.argv[1]); d=sys.argv[2]
rows=[json.loads((p/f"{d}-{m}.json").read_text()) for m in ("fused_reduced","gpu_schoolbook","gpu_ntt")]
assert all(x["manifest"]["files"]==rows[0]["manifest"]["files"] for x in rows), "literal receipt/trace/prefix mismatch"
assert all(x["manifest"]["kernel_checked"] is False for x in rows)
print("GPU_BUNDLE_MATCH digits="+d+" bundles="+",".join(x["bundle"] for x in rows),flush=True)
PY
done
