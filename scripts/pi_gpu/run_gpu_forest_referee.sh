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
engine=${PAPER9_GPU_REPLAY_ENGINE:-python}
[[ "$engine" == python || "$engine" == native ]] || exit 2
format=${PAPER9_RECEIPT_FORMAT:-expanded}
[[ "$format" == expanded || "$format" == factorized ]] || exit 2
export PAPER9_RECEIPT_FORMAT="$format"
replay_cache=${PAPER9_GPU_REPLAY_CACHE_BYTES:-}
if [[ -n "$replay_cache" ]]; then [[ "$engine" == native && "$replay_cache" =~ ^(0|[1-9][0-9]{0,9})$ ]] && ((replay_cache<=1073741824)) || exit 2; fi
# Independent GPU checkpoint campaign is explicit; ordinary campaign remains unchanged.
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
fi
# Separate checkpointed jobs: saved summaries always reopen and replay
# the immutable proof members before skipping a job.
fingerprint=$( (
 printf '%s\n' "gpu-forest-v4 cutoff=2048 words=4096 device=$PAPER9_GPU_DEVICE engine=$engine replay_cache=$replay_cache" "${PAPER9_GPU_NTT_GROUPS:-1}" "${PAPER9_GPU_BLOCKED_NTT:-0}" "${PAPER9_GPU_FUSED_NTT:-0}" "${PAPER9_GPU_FUSED_CARRY:-0}" "${PAPER9_REPLAY_AUDIT_COARSENING:-0}" "${PAPER9_REPLAY_AUDIT_CUTS:-0}" "${PAPER9_REPLAY_ENDPOINT_MODE:-direct}" "$format" "${PAPER9_PRODUCER_ENDPOINT_MODE-auto}" "${PAPER9_REPLAY_PROFILE:-0}" "${VK_ICD_FILENAMES:-}" "${VK_DRIVER_FILES:-}"
 cat /proc/sys/kernel/random/boot_id
 sha256sum "$work/gpu" "$work/gmp" "$work"/*.spv ../paper9_gmp_proof_bundle.py ../paper9_native_receipt_to_agda.py ../check_paper9_gmp_certificate_receipt.py ../paper9_gmp_trace_to_lean.py ../paper9_native_replay.cpp ../pi_p0_factorized_endpoint.hpp ../paper9_native_receipt_format.hpp ../paper9_native_replay_residual.hpp ../paper9_native_replay_cut.hpp ../paper9_native_replay_cache.hpp run_gpu_forest_referee.sh | awk '{print $1}'
 if [[ "$engine" == native ]]; then sha256sum "$work/replay" | awk '{print $1}'; fi
 ) | sha256sum | cut -d' ' -f1)
checkpoint="${root}.forest-campaign/$fingerprint"
mkdir -p -- "$checkpoint"
python3 - "$root" "$checkpoint" "$work" "$engine" "$replay_cache" <<'PY'
import json,pathlib,sys,time,os,subprocess,signal
sys.path.insert(0,"..")
import paper9_gmp_proof_bundle as B
root,checkpoint,work=map(pathlib.Path,sys.argv[1:4]); engine=sys.argv[4]; replay_cache=int(sys.argv[5]) if sys.argv[5] else None
replay_args=["--native-replay",str(work/"replay")] if engine=="native" else []
def invoke(args):
    proc=subprocess.Popen([sys.executable,"../paper9_gmp_proof_bundle.py",*args,*replay_args],
        env=dict(os.environ,PAPER9_CAMPAIGN_GROUP="1"),start_new_session=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    try:
        out,err=proc.communicate(timeout=85)
        if proc.returncode: raise subprocess.CalledProcessError(proc.returncode,args,out,err)
        return json.loads(out)
    finally:
        try: os.killpg(proc.pid,signal.SIGKILL)
        except ProcessLookupError: pass
        proc.wait()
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
        if d is None:
            assert row["depths"]==depths and row["budget"]==b
            if replay_cache is not None: assert row["replay_session"]["cache_bytes"]==replay_cache
            else: assert row.get("replay_session") is None
        for item,x in zip(items,want):
            assert invoke(["--verify",str(root/item["bundle"])])==item["manifest"]
            assert item.get("replay_engine","python")==engine
            assert item["manifest"]["mode"]==mode and item["manifest"]["depths"]==[x]
    else:
        args=["--binary",str(work/("gmp" if d is not None else "gpu")),"--root",str(root),"--mode",mode,"--timeout","80","--depths",*map(str,[d] if d is not None else depths)]
        if d is None:
            args+=["--session-budget",str(b)]
            if replay_cache is not None: args+=["--native-replay-cache-bytes",str(replay_cache)]
        row=invoke(args)
        temp=path.with_suffix(".tmp");temp.write_bytes(B.canonical(row));B.fsync_file(temp);os.replace(temp,path);B.sync_dir(checkpoint)
    results[tag]=row;done+=1
    elapsed=max(time.monotonic()-start,1e-9)
    print(f"GPU_FOREST_PROGRESS completed={done} total={len(jobs)} rate_per_min={60*done/elapsed:.2f} eta_s={elapsed*(len(jobs)-done)/done:.2f}",flush=True)
for mode in ("gpu_ntt_forest","gpu_schoolbook_forest","gpu_ntt_forest_replay","gpu_schoolbook_forest_replay","gpu_ntt_device_forest_replay"):
    cold=results[f"{mode}-0"];warm=results[f"{mode}-{budget}"]
    for d,x,y in zip(depths,cold["occurrences"],warm["occurrences"]):
        ref=results[f"reduced-{d}"]["manifest"]
        assert x["manifest"]["files"]==y["manifest"]["files"]==ref["files"]
        assert x["replay_engine"]==y["replay_engine"]==engine
        assert not any(z["kernel_checked"] for z in (x["manifest"],y["manifest"],ref))
        assert int(x["cache"]["reused_merges"])==0
    repeat=warm["occurrences"][2]["cache"]
    assert int(repeat["upper_joins"])==0 and int(repeat["valuation_submissions"])==0 and int(repeat["reused_merges"])>0
    assert sum(int(x["cache"]["upper_joins"]) for x in warm["occurrences"])>0
    if replay_cache is not None:
        for label,run in (("cold_producer",cold),("warm_producer",warm)):
            print("GPU_FOREST_VERIFIER",json.dumps(dict(mode=mode,arm=label,**run["replay_session"],reused=sum(o["replay_cache"]["reused"] for o in run["occurrences"]))),flush=True)
    print(f"GPU_FOREST_MATCH engine={engine} mode={mode} requests={len(depths)} cold_s={cold['produce_seconds']} warm_s={warm['produce_seconds']}",flush=True)
PY

if [[ ${PAPER9_GPU_CHECKPOINT_REFEREE:-0} == 1 ]]; then
  # Each producer invocation has its own 90s bound in the bundle adapter.
  replay_args=()
  if [[ "$engine" == native ]]; then replay_args+=(--native-replay "$work/replay"); fi
  python3 check_pi_gpu_forest_checkpoint.py "$work/gpu" "$work/gmp" "${root}.checkpoint-referee" --mode "${PAPER9_GPU_CHECKPOINT_MODE:-gpu_ntt_forest}" "${replay_args[@]}"
fi
