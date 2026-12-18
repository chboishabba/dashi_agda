#!/usr/bin/env bash
# Same reviewed keyed exporter build as actual call campaign.
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: bash $0 KEYED_BUILD_ATTEMPT HF_RUN NEW_OUTPUT_DIRECTORY" >&2; exit 2; }
here=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(realpath -- "$1"); native=$(realpath -- "$2"); out=$(realpath -m -- "$3")
[[ -x "$native" && -f "$build/export-hook-sha256" ]] || exit 2
[[ $(cat "$build/export-hook-sha256") == "$(sha256sum "$here/blaze_kept_export_runtime.rs.inc" | cut -d ' ' -f 1)" ]] || exit 2
mkdir -- "$out"
sha256sum "$native" > "$out/native.sha256"
for profile in arithmetic wide_arithmetic memory_array dynamic_array memory_join local_loan; do
    bash "$here/run_blaze_runtime_fixture.sh" "$build" "$here/fixtures/$profile.rs" "$out/$profile-capture"
    node "$here/check_blaze_guarded_capture.js" "$native" "$out/$profile-capture" "$out/$profile-native"
done
sha256sum --check --strict "$out/native.sha256"
(cd "$out"; sha256sum native.sha256 */SHA256SUMS */receipt.json > SHA256SUMS)
