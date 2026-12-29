#!/usr/bin/env bash
# Local cold-process matched proof-throughput campaign, no CI/fallback.
# Every arm uses the same immutable receipt replay and publication authority.
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$(realpath -m "${1:?usage: run_gpu_bundle_referee.sh OUTPUT_ROOT [DEVICE]}")
mkdir -p -- "$root"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
export PAPER9_GPU_SHADER_DIR="$work"
export PAPER9_GPU_DEVICE="${2:-0}"
read -r -a depths <<< "${PAPER9_GPU_BUNDLE_DEPTHS:-32 128 512}"
read -r -a modes <<< "${PAPER9_GPU_BUNDLE_MODES:-reduced gpu_schoolbook gpu_ntt gpu_ntt_device gpu_schoolbook_replay gpu_ntt_replay gpu_ntt_device_replay}"
matrix=${PAPER9_GPU_BUNDLE_FUSION_MATRIX:-0}
[[ "$matrix" == 0 || "$matrix" == 1 ]] || exit 2
if [[ "$matrix" == 1 ]]; then
 [[ ! -v PAPER9_GPU_BUNDLE_MODES ]] || { echo 'matrix owns arm selection' >&2; exit 2; }
 modes=(reduced gpu_ntt_device_replay+f00 gpu_ntt_device_replay+f10 gpu_ntt_device_replay+f01 gpu_ntt_device_replay+f11)
fi
reps=${PAPER9_GPU_BUNDLE_REPS:-1}
engine=${PAPER9_GPU_REPLAY_ENGINE:-python}
[[ "$engine" == python || "$engine" == native ]] || exit 2
format=${PAPER9_RECEIPT_FORMAT:-expanded}
[[ "$format" == expanded || "$format" == factorized ]] || exit 2
export PAPER9_RECEIPT_FORMAT="$format"
replay_args=()
[[ "$reps" =~ ^(1|3|5)$ && ${#depths[@]} -gt 0 && ${#modes[@]} -ge 2 ]] || exit 2
declare -A seen_depths=() seen_modes=()
for d in "${depths[@]}"; do
 [[ "$d" =~ ^[1-9][0-9]{0,7}$ ]] && ((d>16)) && [[ ! -v 'seen_depths[$d]' ]] || exit 2
 seen_depths[$d]=1
done
for mode in "${modes[@]}"; do
 case "$mode" in reduced|gpu_schoolbook|gpu_ntt|gpu_ntt_device|gpu_schoolbook_replay|gpu_ntt_replay|gpu_ntt_device_replay) ;; gpu_ntt_device_replay+f[01][01]) [[ "$matrix" == 1 ]] || exit 2;; *) exit 2;; esac
 [[ ! -v 'seen_modes[$mode]' ]] || exit 2
 seen_modes[$mode]=1
done
[[ -v 'seen_modes[reduced]' ]] || exit 2
shaders=(valuation_join_u32 limb_partial_u32 limb_reduce_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32 limb_carry_block_u32 limb_carry_offset_u32 limb_refusal_u32 limb_ntt_reverse_u32 limb_ntt_butterfly_u32 limb_ntt_product_u32 limb_ntt_crt_group_u32 limb_carry_emit_blocks_u32)
for shader in "${shaders[@]}"; do
 timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
 timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
 sha256sum "$shader.comp" "$work/$shader.spv"
done
timeout 90s "$cxx" -O2 -std=c++17 -pthread pi_gpu_bundle_candidate.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/gpu"
timeout 90s "$cxx" -O2 -std=c++17 -pthread ../paper9_gmp_native_certificate.cpp -lgmpxx -lgmp -lcrypto -o "$work/gmp"
if [[ "$engine" == native ]]; then
 timeout 90s "$cxx" -O3 -std=c++17 -Wall -Wextra -Werror ../paper9_native_replay.cpp -lgmpxx -lgmp -lcrypto -o "$work/replay"
 replay_args=(--native-replay "$work/replay")
fi
# Bind the schedule, binary/shader bytes, verifier (including trace reader),
# selected device, driver configuration and boot. No stale timing reuse.
fingerprint=$( (
 printf '%s\n' "$PAPER9_GPU_DEVICE" "${PAPER9_GPU_MAX_WORDS:-4096}" "${PAPER9_GPU_MAX_CUTOFF:-256}" "${PAPER9_GPU_NTT_GROUPS:-1}" "${PAPER9_GPU_BLOCKED_NTT:-0}" "${PAPER9_GPU_FUSED_NTT:-0}" "${PAPER9_GPU_FUSED_CARRY:-0}" "${PAPER9_REPLAY_AUDIT_COARSENING:-0}" "${PAPER9_REPLAY_AUDIT_CUTS:-0}" "${PAPER9_REPLAY_ENDPOINT_MODE:-direct}" "$format" "${PAPER9_PRODUCER_ENDPOINT_MODE-auto}" "${PAPER9_REPLAY_PROFILE:-0}" "${VK_ICD_FILENAMES:-}" "${VK_DRIVER_FILES:-}" "$reps" "${depths[*]}" "${modes[*]}" "$engine"
 cat /proc/sys/kernel/random/boot_id
 sha256sum "$work/gpu" "$work/gmp" "$work"/*.spv ../paper9_gmp_proof_bundle.py ../paper9_native_receipt_to_agda.py ../check_paper9_gmp_certificate_receipt.py ../paper9_gmp_trace_to_lean.py ../paper9_native_replay.cpp ../pi_p0_factorized_endpoint.hpp ../paper9_native_receipt_format.hpp ../paper9_native_replay_residual.hpp ../paper9_native_replay_cut.hpp run_gpu_bundle_referee.sh | awk '{print $1}'
 if [[ "$engine" == native ]]; then sha256sum "$work/replay" | awk '{print $1}'; fi
 ) | sha256sum | cut -d' ' -f1)
checkpoint="${root}.campaign/$fingerprint"
mkdir -p -- "$checkpoint"
total=$((${#depths[@]}*${#modes[@]}*reps)); i=0; started=$SECONDS
for d in "${depths[@]}"; do
 for ((rep=0;rep<reps;rep++)); do
  # Rotate order to reduce systematic first-arm effects.
  for ((j=0;j<${#modes[@]};j++)); do
   arm=${modes[$(((j+rep)%${#modes[@]}))]}
   mode=${arm%%+*}
   fused_ntt=${PAPER9_GPU_FUSED_NTT:-0}; fused_carry=${PAPER9_GPU_FUSED_CARRY:-0}
   if [[ "$matrix" == 1 ]]; then
    fused_ntt=0; fused_carry=0
    if [[ "$arm" == *+f?? ]]; then
     suffix=${arm##*+f}; fused_ntt=${suffix:0:1}; fused_carry=${suffix:1:1}
    fi
   fi
   binary="$work/gpu"; [[ "$mode" != reduced ]] || binary="$work/gmp"
   result="$checkpoint/$d-$rep-$arm.json"
   if [[ -f "$result" ]]; then
    timeout -k 5s 85s python3 - "$result" "$root" "$mode" "$d" "$engine" "$work" <<'PY'
import json,pathlib,sys
sys.path.insert(0,"..")
import paper9_gmp_proof_bundle as owner
f,root,mode,d,engine,work=sys.argv[1:]
row=json.loads(pathlib.Path(f).read_text())
key=row["bundle"]
if not (len(key)==64 and all(c in "0123456789abcdef" for c in key)): raise ValueError("checkpoint bundle key")
manifest=owner.verify(pathlib.Path(root)/key,native_replay=pathlib.Path(work)/"replay" if engine=="native" else None)
if row.get("replay_engine","python")!=engine: raise ValueError("checkpoint verifier identity")
if not (manifest==row["manifest"] and manifest["mode"]==mode and manifest["depths"]==[0,16,int(d)]): raise ValueError("checkpoint identity")
PY
   else
    # Producer and verifier share this bounded process group.
    timeout -k 5s 85s env PAPER9_CAMPAIGN_GROUP=1 PAPER9_GPU_FUSED_NTT="$fused_ntt" PAPER9_GPU_FUSED_CARRY="$fused_carry" python3 ../paper9_gmp_proof_bundle.py --binary "$binary" --root "$root" --depths 0 16 "$d" --mode "$mode" --timeout 80 "${replay_args[@]}" > "$result.tmp"
    mv -- "$result.tmp" "$result"
   fi
   i=$((i+1)); elapsed=$((SECONDS-started)); ((elapsed>0)) || elapsed=1
   printf 'GPU_BUNDLE_PROGRESS completed=%d total=%d mode=%s digits=%s rep=%d elapsed_s=%d rate_per_min=%d eta_s=%d\n' "$i" "$total" "$arm" "$d" "$rep" "$elapsed" "$((60*i/elapsed))" "$((elapsed*(total-i)/i))"
  done
 done
 # Compare all literal member hashes, every occurrence. Report producer,
 # replay, publication and total independently; repeat publications may
 # exercise idempotent existing-bundle verification rather than new rename.
 python3 - "$checkpoint" "$d" "$reps" "${modes[@]}" <<'PY'
import json,pathlib,statistics,sys
p=pathlib.Path(sys.argv[1]); d=sys.argv[2]; reps=int(sys.argv[3]); modes=sys.argv[4:]
rows={m:[json.loads((p/f"{d}-{i}-{m}.json").read_text()) for i in range(reps)] for m in modes}
allrows=[x for group in rows.values() for x in group]
if not all(x["manifest"]["files"]==allrows[0]["manifest"]["files"] for x in allrows): raise ValueError("literal receipt/trace/prefix mismatch")
if not all(x["manifest"]["kernel_checked"] is False for x in allrows): raise ValueError("unexpected kernel status")
for m,group in rows.items():
    if "+f" in m:
        n,c=map(int,m.rsplit("+f",1)[1])
        for row in group:
            records=[line for line in row["stdout"].splitlines() if line.startswith("GPU_CANDIDATE ")]
            if len(records)!=1:raise ValueError("missing fusion producer receipt")
            fields=dict(word.split("=",1) for word in records[0].split()[1:])
            nd,cp=int(fields["fused_dispatches"]),int(fields["fused_carry_products"])
            if nd<0 or cp<0 or (not n and nd) or (not c and cp):
                raise ValueError("fusion control mismatch")
            print("GPU_FUSION_ACTIVITY",json.dumps(dict(arm=m,digits=int(d),ntt_dispatches=nd,carry_products=cp)),flush=True)
    keys=("produce_seconds","replay_seconds","publication_seconds","total_seconds","producer_peak_rss_kib")
    med={k:statistics.median(x[k] for x in group) for k in keys}
    print("GPU_BUNDLE_METRICS",json.dumps(dict(digits=int(d),mode=m,reps=reps,replay_engine=group[0]["replay_engine"],**med),sort_keys=True),flush=True)
print("GPU_BUNDLE_MATCH digits="+d+" occurrences="+str(len(allrows))+" sha="+allrows[0]["manifest"]["output_sha"],flush=True)
PY
done
