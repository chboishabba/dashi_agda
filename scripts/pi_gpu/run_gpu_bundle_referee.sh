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
shaders=(valuation_join_u32 limb_partial_u32 limb_reduce_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32 limb_carry_block_u32 limb_carry_offset_u32 limb_refusal_u32 limb_ntt_reverse_u32 limb_ntt_butterfly_u32 limb_ntt_product_u32 limb_ntt_crt_group_u32)
for shader in "${shaders[@]}"; do
 timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
 timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
 sha256sum "$shader.comp" "$work/$shader.spv"
done
timeout 90s "$cxx" -O2 -std=c++17 -pthread pi_gpu_bundle_candidate.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/gpu"
timeout 90s "$cxx" -O2 -std=c++17 -pthread ../paper9_gmp_native_certificate.cpp -lgmpxx -lgmp -lcrypto -o "$work/gmp"
# The checkpoint is outside the immutable bundle directory. A changed
# compiled binary or shader set gets its own campaign, not stale reuse.
fingerprint=$( (printf '%s\n' "$PAPER9_GPU_DEVICE" "${PAPER9_GPU_MAX_WORDS:-4096}" "${PAPER9_GPU_MAX_CUTOFF:-256}" "${VK_ICD_FILENAMES:-}" "${VK_DRIVER_FILES:-}"; cat /proc/sys/kernel/random/boot_id; sha256sum "$work/gpu" "$work/gmp" "$work"/*.spv; sha256sum ../paper9_gmp_proof_bundle.py ../paper9_native_receipt_to_agda.py ../check_paper9_gmp_certificate_receipt.py) | awk '{print $1}' | sha256sum | cut -d' ' -f1)
checkpoint="${root}.campaign/$fingerprint"
mkdir -p -- "$checkpoint"
modes=(reduced gpu_schoolbook gpu_ntt gpu_ntt_device gpu_schoolbook_replay gpu_ntt_replay gpu_ntt_device_replay)
total=$((3*${#modes[@]})); i=0; started=$SECONDS
for d in 32 128 512; do
 for mode in "${modes[@]}"; do
  binary="$work/gpu"; [[ "$mode" != reduced ]] || binary="$work/gmp"
  # Existing authority uses a bounded process group and atomic publication.
  result="$checkpoint/$d-$mode.json"
  if [[ -f "$result" ]]; then
   # Never trust a checkpoint alone: re-open and replay the immutable bundle.
   python3 - "$result" "$root" "$mode" "$d" <<'PY'
import json,pathlib,sys
sys.path.insert(0,"..")
import paper9_gmp_proof_bundle as owner
f,root,mode,d=sys.argv[1:]
row=json.loads(pathlib.Path(f).read_text())
key=row["bundle"]
if not (len(key)==64 and all(c in "0123456789abcdef" for c in key)): raise ValueError("checkpoint bundle key")
manifest=owner.verify(pathlib.Path(root)/key)
if not (manifest==row["manifest"] and manifest["mode"]==mode and manifest["depths"]==[0,16,int(d)]): raise ValueError("checkpoint identity")
PY
  else
   python3 ../paper9_gmp_proof_bundle.py --binary "$binary" --root "$root" --depths 0 16 "$d" --mode "$mode" --timeout 90 > "$result.tmp"
   mv -- "$result.tmp" "$result"
  fi
  cp -- "$result" "$work/$d-$mode.json"
  i=$((i+1)); elapsed=$((SECONDS-started)); ((elapsed>0)) || elapsed=1
  printf 'GPU_BUNDLE_PROGRESS completed=%d total=%d mode=%s digits=%s elapsed_s=%d rate_per_min=%d eta_s=%d\n' "$i" "$total" "$mode" "$d" "$elapsed" "$((60*i/elapsed))" "$((elapsed*(total-i)/i))"
 done
 python3 - "$work" "$d" "${modes[@]}" <<'PY'
import json, pathlib, sys
p=pathlib.Path(sys.argv[1]); d=sys.argv[2]
rows=[json.loads((p/f"{d}-{m}.json").read_text()) for m in sys.argv[3:]]
if not all(x["manifest"]["files"]==rows[0]["manifest"]["files"] for x in rows): raise ValueError("literal receipt/trace/prefix mismatch")
if not all(x["manifest"]["kernel_checked"] is False for x in rows): raise ValueError("unexpected kernel status")
print("GPU_BUNDLE_MATCH digits="+d+" bundles="+",".join(x["bundle"] for x in rows),flush=True)
PY
done
