#!/usr/bin/env bash
# Host preflight by default. Explicit GPU mode only after external device admission.
# No toolchain installation, reset, fallback, or changes to device state policy.
set -euo pipefail
[[ $# -ge 2 ]] || { echo "usage: bash $0 --host|--gpu NEW_RECEIPT_DIRECTORY [canonical CFG wires...]" >&2; exit 2; }
mode=$1; shift
[[ $mode == --host || $mode == --gpu ]] || exit 2
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
out=$(realpath -m -- "$1"); shift
wires=(); for f in "$@"; do wires+=("$(realpath -- "$f")"); done
mkdir -- "$out"
cd "$repo"
git rev-parse HEAD > "$out/head"
# Refuse a dirty native implementation rather than mislabel source evidence.
git diff --quiet HEAD -- fracdash-impl/native scripts/run_hyperfabric_gpu_acceptance.sh || { echo "dirty native source" >&2; exit 2; }
native=fracdash-impl/native
git ls-files "$native" | while IFS= read -r f; do printf '%s %s\n' "$(git hash-object "$f")" "$f"; done > "$out/source-blobs"
if (( ${#wires[@]} )); then sha256sum -- "${wires[@]}" > "$out/wire-sha256"; else : > "$out/wire-sha256"; fi
cxx=${CXX:-g++}
"$cxx" --version > "$out/host-compiler"
timeout --kill-after=5s 90s "$cxx" -std=c++20 -O2 -Wall -Wextra -Werror "$native/check_gpu_fractran.cpp" -o "$out/check_host" 2>&1 | tee "$out/host-build.log"
timeout --kill-after=5s 90s "$out/check_host" --host "${wires[@]}" | tee "$out/host.log"
if [[ $mode == --gpu ]]; then
    # This is not itself device admission. Require the operator to have
    # completed the applicable gfx803 admission/lease checks externally.
    [[ ${HF_GFX803_ADMITTED:-} == 1 ]] || { echo "GPU admission required; no device child launched" >&2; exit 2; }
    hipcc=${HIPCC:-hipcc}
    "$hipcc" --version > "$out/hip-compiler"
    timeout --kill-after=5s 90s "$hipcc" -std=c++20 -O2 --offload-arch=gfx803 "$native/check_gpu_fractran.cpp" -o "$out/check_gpu" 2>&1 | tee "$out/gpu-build.log"
    # A bounded GPU diagnostic. A timeout is a failure, never an automatic retry.
    timeout --kill-after=5s 90s "$out/check_gpu" --gpu "${wires[@]}" | tee "$out/gpu.log"
fi
(cd "$out"; find . -maxdepth 1 -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS; sha256sum --check --strict SHA256SUMS)
echo "FRACDASH $mode acceptance complete: $out"
