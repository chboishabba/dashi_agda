#!/usr/bin/env bash
# Same native GPU executable, source recurrence and independent publisher.
# No CPU fallback in upper joins. CPU tiles are an explicit shared owner.
set -euo pipefail
cd -- "$(dirname -- "$0")"
root=$(realpath -m "${1:?usage: run_gpu_forest_referee.sh OUTPUT_ROOT [DEVICE]}")
mkdir -p -- "$root"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cxx=${CXX:-g++}
timeout 90s "$cxx" -O3 -std=c++17 -Wall -Wextra -pthread ../check_pi_batched_prefix_forest.cpp -lgmpxx -lgmp -lcrypto -o "$work/native"
timeout 90s "$work/native"
export PAPER9_GPU_SHADER_DIR="$work"
export PAPER9_GPU_DEVICE="${2:-0}"
export PAPER9_GPU_MAX_CUTOFF=2048
export PAPER9_GPU_MAX_WORDS=4096
# Independent GPU checkpoint campaign is explicit; ordinary campaign remains unchanged.
shaders=(valuation_join_u32 limb_partial_u32 limb_reduce_u32 limb_carry_init_u32 limb_carry_scan_u32 limb_carry_emit_u32 limb_carry_block_u32 limb_carry_offset_u32 limb_refusal_u32 limb_ntt_reverse_u32 limb_ntt_butterfly_u32 limb_ntt_product_u32 limb_ntt_crt_group_u32)
for shader in "${shaders[@]}"; do
 timeout 90s glslangValidator -V --target-env vulkan1.1 "$shader.comp" -o "$work/$shader.spv"
 timeout 90s spirv-val --target-env vulkan1.1 "$work/$shader.spv"
 sha256sum "$shader.comp" "$work/$shader.spv"
done
timeout 90s "$cxx" -O2 -std=c++17 -pthread pi_gpu_bundle_candidate.cpp -lvulkan -lgmpxx -lgmp -lcrypto -o "$work/gpu"
timeout 90s "$cxx" -O2 -std=c++17 -pthread ../paper9_gmp_native_certificate.cpp -lgmpxx -lgmp -lcrypto -o "$work/gmp"
# Separate checkpointed jobs: saved summaries always reopen and replay
# the immutable proof members before skipping a job.
fingerprint=$( (sha256sum "$work/gpu" "$work/gmp" "$work"/*.spv; sha256sum ../paper9_gmp_proof_bundle.py ../paper9_native_receipt_to_agda.py ../check_paper9_gmp_certificate_receipt.py; printf '%s\n' "gpu-forest-v2 cutoff=2048 words=4096 device=$PAPER9_GPU_DEVICE") | sha256sum | cut -d' ' -f1)
checkpoint="${root}.forest-campaign/$fingerprint"
mkdir -p -- "$checkpoint"
python3 - "$root" "$checkpoint" "$work" <<'PY'
import json,pathlib,sys,time,os
sys.path.insert(0,"..")
import paper9_gmp_proof_bundle as B
root,checkpoint,work=map(pathlib.Path,sys.argv[1:])
depths=[7200,7500,7500,4000,14000]
budget=64*1024*1024
jobs=[("reduced",d,None) for d in sorted(set(depths))]+[(m,None,b) for m in ("gpu_ntt_forest","gpu_schoolbook_forest","gpu_ntt_forest_replay","gpu_schoolbook_forest_replay","gpu_ntt_device_forest_replay") for b in (0,budget)]
start=time.monotonic(); done=0; results={}
for mode,d,b in jobs:
    tag=f"{mode}-{d if d is not None else b}"; path=checkpoint/(tag+".json")
    if path.exists():
        row=json.loads(path.read_text())
        items=[row] if d is not None else row["occurrences"]
        want=[d] if d is not None else depths
        assert len(items)==len(want)
        if d is None: assert row["depths"]==depths and row["budget"]==b
        for item,x in zip(items,want):
            assert B.verify(root/item["bundle"])==item["manifest"]
            assert item["manifest"]["mode"]==mode and item["manifest"]["depths"]==[x]
    else:
        row=(B.produce(work/"gmp",root,[d],mode,90) if d is not None else
             B.produce_session(work/"gpu",root,depths,mode,b,90))
        temp=path.with_suffix(".tmp");temp.write_bytes(B.canonical(row));B.fsync_file(temp);os.replace(temp,path);B.sync_dir(checkpoint)
    results[tag]=row;done+=1
    elapsed=max(time.monotonic()-start,1e-9)
    print(f"GPU_FOREST_PROGRESS completed={done} total={len(jobs)} rate_per_min={60*done/elapsed:.2f} eta_s={elapsed*(len(jobs)-done)/done:.2f}",flush=True)
for mode in ("gpu_ntt_forest","gpu_schoolbook_forest","gpu_ntt_forest_replay","gpu_schoolbook_forest_replay","gpu_ntt_device_forest_replay"):
    cold=results[f"{mode}-0"];warm=results[f"{mode}-{budget}"]
    for d,x,y in zip(depths,cold["occurrences"],warm["occurrences"]):
        ref=results[f"reduced-{d}"]["manifest"]
        assert x["manifest"]["files"]==y["manifest"]["files"]==ref["files"]
        assert not any(z["kernel_checked"] for z in (x["manifest"],y["manifest"],ref))
        assert int(x["cache"]["reused_merges"])==0
    repeat=warm["occurrences"][2]["cache"]
    assert int(repeat["upper_joins"])==0 and int(repeat["valuation_submissions"])==0 and int(repeat["reused_merges"])>0
    assert sum(int(x["cache"]["upper_joins"]) for x in warm["occurrences"])>0
    print(f"GPU_FOREST_MATCH mode={mode} requests={len(depths)} cold_s={cold['produce_seconds']} warm_s={warm['produce_seconds']}",flush=True)
PY

if [[ ${PAPER9_GPU_CHECKPOINT_REFEREE:-0} == 1 ]]; then
  # Each producer invocation has its own 90s bound in the bundle adapter.
  python3 check_pi_gpu_forest_checkpoint.py "$work/gpu" "$work/gmp" "${root}.checkpoint-referee" --mode "${PAPER9_GPU_CHECKPOINT_MODE:-gpu_ntt_forest}"
fi
