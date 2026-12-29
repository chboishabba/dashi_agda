#!/usr/bin/env bash
# One host-only campaign: native preflight, pinned keyed exporter, all
# actual linked and guarded fixture captures. No CI/GPU or toolchain install.
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: bash $0 BLAZE_CHECKOUT REUSABLE_BUILD_CAPTURE NEW_RECEIPT_DIRECTORY" >&2; exit 2; }
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
upstream=$(realpath -- "$1"); capture=$(realpath -m -- "$2"); out=$(realpath -m -- "$3")
here="$repo/scripts/compiler_frontend_graph_20261201"
case "$out/" in "$capture/"*) echo "receipt must be outside build capture" >&2; exit 2;; esac
case "$capture/" in "$out/"*) echo "build capture must be outside receipt directory" >&2; exit 2;; esac
[[ $(git hash-object "$repo/blaze-host-clean.patch") == 4985c2185d2f1b2ea3a7dd2fb8e2790a6cbe7574 ]] || { echo "master host patch changed" >&2; exit 2; }
mkdir -- "$out"
git -C "$repo" rev-parse HEAD > "$out/head"
bash "$repo/scripts/run_hyperfabric_wide_native_acceptance.sh" "$out/native"
export HF_BLAZE_CAPTURE_RUNNER=cargo-host HF_BLAZE_FIXTURE_PROFILE=runtime HF_BLAZE_BUILD_ONLY=1
export HF_BLAZE_HOST_PATCH="$repo/blaze-host-clean.patch"
# User may explicitly raise the existing bounded build deadline and reuse
# the target directory. No new source compatibility patch is invented.
bash "$here/capture_blaze_kept.sh" "$upstream" "$capture" | tee "$out/build.log"
mapfile -t attempts < <(sed -n 's/^Runtime exporter build receipt: //p' "$out/build.log")
[[ ${#attempts[@]} == 1 ]] || { echo "unique current build attempt required" >&2; exit 2; }
build=$(realpath -- "${attempts[0]}")
case "$build/" in "$capture/attempts/"*) ;; *) echo "build attempt outside capture" >&2; exit 2;; esac
(cd "$build"; sha256sum --check --strict BUILD_SHA256SUMS; sha256sum --check --strict host-test.sha256)
cp -- "$build/BUILD_SHA256SUMS" "$out/BUILD_SHA256SUMS"
printf '%s\n' "$build" > "$out/build-path"
bash "$here/run_blaze_linked_calls.sh" "$build" "$out/native/hf_run" "$out/linked"
bash "$here/run_blaze_guarded.sh" "$build" "$out/native/hf_run" "$out/guarded"
(cd "$out"; sha256sum head build.log build-path BUILD_SHA256SUMS native/SHA256SUMS linked/SHA256SUMS guarded/SHA256SUMS > SHA256SUMS)
echo "Actual Blaze P0 fixture campaign accepted: $out"
