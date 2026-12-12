#!/usr/bin/env bash
# Reuse one explicitly selected, locally trusted runtime exporter binary.
# Build and subject runs are distinct; this command never invokes Cargo.
set -euo pipefail
[[ $# == 3 ]] || { echo "usage: bash $0 BUILD_ATTEMPT FIXTURE_RS NEW_OUTPUT_DIRECTORY" >&2; exit 2; }
here=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(realpath -- "$1"); fixture=$(realpath -- "$2"); out=$(realpath -m -- "$3")
[[ -f "$build/BUILD_SHA256SUMS" && $(cat "$build/fixture-profile") == runtime && $(cat "$build/runner") == cargo-host && $(cat "$build/build-exit-status") == 0 && $(cat "$build/exit-status") == 0 ]] || { echo "not an accepted runtime build-only receipt" >&2; exit 2; }
(cd "$build"; sha256sum --check --strict BUILD_SHA256SUMS; sha256sum --check --strict host-test.sha256)
test_bin=$(cat "$build/host-test-path")
node -e 'require(process.argv[1]).inspect(process.argv[2])' "$here/select_host_test.js" "$test_bin"
name=$(cat "$build/host-test-name")
[[ $name == *::hf_dashi_export_kept_v1 ]] || { echo "wrong test identity" >&2; exit 2; }
[[ -f "$fixture" && -s "$fixture" && $(wc -c < "$fixture") -le 1048576 ]] || { echo "invalid fixture" >&2; exit 2; }
mkdir -- "$out"
cp -- "$fixture" "$out/fixture.rs"
cp -- "$build/BUILD_SHA256SUMS" "$out/build-manifest"
cp -- "$build/host-test.sha256" "$out/host-test.sha256"
cp -- "$build/upstream-revision" "$out/upstream-revision"
cp -- "$build/host.patch" "$out/host.patch"
if [[ -f "$build/export-hook-sha256" && -f "$build/instrumented-oracle-blob" ]]; then
    cp -- "$build/export-hook-sha256" "$build/instrumented-oracle-blob" "$out/"
fi
printf '%s\n' "$name" > "$out/host-test-name"
rc=0
HF_BLAZE_FIXTURE_FILE="$out/fixture.rs" timeout --kill-after=5s 90s "$test_bin" "$name" --exact --nocapture --test-threads=1 2>&1 | tee "$out/test.log" || rc=$?
printf '%s\n' "$rc" > "$out/exit-status"
[[ $rc == 0 ]] || exit "$rc"
node "$here/extract_runtime_blaze.js" "$out/test.log" "$out/fixture.rs" "$out/records"
(cd "$out"; files=(fixture.rs build-manifest host-test.sha256 upstream-revision host.patch host-test-name test.log exit-status records/manifest.json records/runtime-receipt.json)
if [[ -f export-hook-sha256 ]]; then files+=(export-hook-sha256 instrumented-oracle-blob); fi
sha256sum "${files[@]}" > SHA256SUMS)
echo "Captured runtime source: $out/records/runtime-receipt.json (not a native execution receipt)"
