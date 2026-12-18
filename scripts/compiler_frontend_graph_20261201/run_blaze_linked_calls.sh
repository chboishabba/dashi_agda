#!/usr/bin/env bash
# Blaze P0 actual keyed call acceptance, reusing existing reviewed host build.
# Do not launch Cargo, install a toolchain, or select a GPU.
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: bash $0 KEYED_BUILD_ATTEMPT HF_RUN NEW_OUTPUT_DIRECTORY" >&2; exit 2; }
here=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(realpath -- "$1"); native=$(realpath -- "$2"); out=$(realpath -m -- "$3")
[[ -x "$native" && -f "$build/export-hook-sha256" ]] || { echo "requires native widecfg CLI and keyed exporter build" >&2; exit 2; }
[[ $(cat "$build/export-hook-sha256") == "$(sha256sum "$here/blaze_kept_export_runtime.rs.inc" | cut -d ' ' -f 1)" ]] || { echo "exporter hook differs" >&2; exit 2; }
mkdir -- "$out"
sha256sum "$native" > "$out/native.sha256"
for profile in linked_calls linked_calls_branch linked_calls_pair linked_memory linked_memory_loan; do
    bash "$here/run_blaze_runtime_fixture.sh" "$build" "$here/fixtures/$profile.rs" "$out/$profile-capture"
    node "$here/check_blaze_linked_calls.js" "$native" "$out/$profile-capture" "$out/$profile-native"
done
sha256sum --check --strict "$out/native.sha256"
(cd "$out"; sha256sum native.sha256 linked_calls-capture/SHA256SUMS linked_calls-native/receipt.json linked_calls_branch-capture/SHA256SUMS linked_calls_branch-native/receipt.json linked_calls_pair-capture/SHA256SUMS linked_calls_pair-native/receipt.json linked_memory-capture/SHA256SUMS linked_memory-native/receipt.json linked_memory_loan-capture/SHA256SUMS linked_memory_loan-native/receipt.json > SHA256SUMS)
