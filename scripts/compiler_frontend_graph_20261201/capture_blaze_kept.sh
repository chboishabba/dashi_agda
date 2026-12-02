#!/usr/bin/env bash
# Local explicit upstream-source capture. Never modifies the supplied checkout.
# Resume uses the same disposable worktree and records a new attempt.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo "usage: bash $0 BLAZE_SOURCE_CHECKOUT CAPTURE_DIRECTORY" >&2; exit 2
fi
# Host Rust builds the exporter test, not the subject program. The test
# calls Blaze's actual frontend, type checker and kept-record lowering.
# This avoids executing Blaze-generated AArch64 code on x86-64.
profile=${HF_BLAZE_FIXTURE_PROFILE:-baseline}
case "$profile" in baseline|control) ;; *) echo "invalid fixture profile" >&2; exit 2;; esac
runner=${HF_BLAZE_CAPTURE_RUNNER:-blaze}
case "$runner" in
    blaze) tools=(blaze) ;;
    cargo-host) tools=(rustup cargo uname) ;;
    *) echo "invalid HF_BLAZE_CAPTURE_RUNNER: $runner" >&2; exit 2 ;;
esac
for c in git node timeout realpath sha256sum tee sed mktemp "${tools[@]}"; do
    command -v "$c" >/dev/null || { echo "missing $c" >&2; exit 2; }
done
here=$(cd -- "$(dirname -- "$0")" && pwd)
upstream=$(realpath -- "$1")
out=$(realpath -m -- "$2")
rev=6ccd12aa99b0c70890c699aa4feb8dc712295ff3
git -C "$upstream" cat-file -e "$rev^{commit}" || {
    echo "Fetch the pinned upstream commit $rev into the supplied clone first." >&2; exit 2;
}
case "$out/" in "$upstream/"*) echo "Capture directory must be outside the upstream checkout" >&2; exit 2;; esac
rel=crates/blaze-ladder/src/front2/tables/task.rs
pin=a14f976814a6226ccea6475b91c1468d6374d732
actual=$(git -C "$upstream" rev-parse "$rev:$rel")
[[ $actual == "$pin" ]] || {
    echo "Unsupported Blaze source revision: $rev (body oracle blob $actual, expected $pin)" >&2
    exit 2
}
if [[ ! -e "$out" ]]; then
    mkdir -- "$out"
    git -C "$upstream" worktree add --detach "$out/upstream" "$rev"
    printf '%s\n' "$rev" > "$out/upstream-revision"
    printf '%s\n' "$profile" > "$out/fixture-profile"
else
    [[ -d "$out/upstream" && -f "$out/upstream-revision" && $(cat "$out/upstream-revision") == "$rev" ]] || {
        echo "Not a matching capture directory" >&2; exit 2;
    }
fi
previous=baseline
if [[ -f "$out/fixture-profile" ]]; then previous=$(cat "$out/fixture-profile"); fi
[[ $previous == "$profile" ]] || { echo "use a fresh capture directory for a different fixture profile" >&2; exit 2; }
scratch="$out/upstream"
[[ $(git -C "$scratch" rev-parse HEAD) == "$rev" ]] || { echo "scratch revision changed" >&2; exit 2; }
# Reject other tracked edits. The single known instrumentation file is the
# only source mutation, verified by the exact-source patcher.
while IFS= read -r changed; do
    [[ -z "$changed" || "$changed" == "$rel" ]] || { echo "unexpected scratch edit: $changed" >&2; exit 2; }
done < <(git -C "$scratch" diff --name-only HEAD)
node "$here/blaze_kept_capture.js" patch "$scratch/$rel" "$profile"
mkdir -p "$out/attempts"
attempt=$(mktemp -d "$out/attempts/run.XXXXXX")
printf '%s\n' "$rev" > "$attempt/upstream-revision"
printf '%s\n' "$pin" > "$attempt/oracle-blob"
printf 'Capture attempt: %s\n' "$attempt" >&2
printf '%s\n' "$runner" > "$attempt/runner"
printf '%s\n' "$profile" > "$attempt/fixture-profile"
if [[ $runner == cargo-host ]]; then
    [[ $(uname -s) == Linux && $(uname -m) == x86_64 ]] || { echo "cargo-host mode currently expects x86_64 Linux" >&2; exit 2; }
    nightly=$(cat "$scratch/pins/toolchain")
    [[ $nightly == nightly-2026-10-27 ]] || { echo "unexpected Rust pin" >&2; exit 2; }
    timeout --kill-after=5s 90s rustup run "$nightly" rustc -vV > "$attempt/blaze-version.txt" 2>&1 || {
        echo "Pinned Rust toolchain unavailable; inspect $attempt/blaze-version.txt" >&2; exit 2;
    }
    grep -qx 'host: x86_64-unknown-linux-gnu' "$attempt/blaze-version.txt" || { echo "unexpected Rust host" >&2; exit 2; }
    timeout --kill-after=5s 90s rustup run "$nightly" cargo -V > "$attempt/blaze-toolchain.txt" 2>&1
else
    timeout --kill-after=5s 90s blaze version > "$attempt/blaze-version.txt" 2>&1 || true
    timeout --kill-after=5s 90s blaze toolchain > "$attempt/blaze-toolchain.txt" 2>&1 || true
fi
rc=0
# Existing upstream CLI accepts a single test filter and --nocapture.
# First build may be larger than the bounded attempt. Preserve the cache
# and the worktree; rerun the same command for another bounded attempt.
(
    cd "$scratch"
    if [[ $runner == cargo-host ]]; then
        # Only library test harness; do not run upstream's AArch64 JIT tests.
        # Keep target cache per capture. Locked dependency resolution, no
        # automatic changes to source checkout or toolchain installation.
        export CARGO_TARGET_DIR="$out/cargo-target"
        mkdir -p "$CARGO_TARGET_DIR"
        echo "Host Cargo manifest preflight" >&2
        timeout --kill-after=5s 90s rustup run "$nightly" cargo metadata --locked --no-deps --format-version 1 > "$attempt/cargo-metadata.json" || exit $?
        echo "Building the exporter without running any tests" >&2
        # JSON compiler-artifact messages identify the actual built executable.
        # Keep stderr separate so warnings cannot corrupt the artifact stream.
        build_rc=0
        timeout --kill-after=5s 90s rustup run "$nightly" cargo test --locked --target x86_64-unknown-linux-gnu -p blaze-ladder --lib --no-run --message-format=json-render-diagnostics > "$attempt/cargo-build.jsonl" 2> >(tee "$attempt/cargo-build.stderr" >&2) || build_rc=$?
        printf '%s\n' "$build_rc" > "$attempt/build-exit-status"
        if [[ $build_rc != 0 ]]; then
            echo "Host build not accepted; Cargo JSON diagnostics: $attempt/cargo-build.jsonl" >&2
            exit "$build_rc"
        fi
        test_bin=$(node "$here/select_host_test.js" "$attempt/cargo-build.jsonl" "$scratch" "$CARGO_TARGET_DIR") || exit $?
        printf '%s\n' "$test_bin" > "$attempt/host-test-path"
        sha256sum "$test_bin" > "$attempt/host-test.sha256" || exit $?
        # Require the fully qualified test name; never accept a zero-test run.
        timeout --kill-after=5s 90s "$test_bin" hf_dashi_export_kept_v1 --list > "$attempt/host-test-list.txt" || exit $?
        mapfile -t names < <(sed -n 's/^\(.*::hf_dashi_export_kept_v1\): test$/\1/p' "$attempt/host-test-list.txt")
        [[ ${#names[@]} == 1 ]] || { echo "expected exactly one exporter test" >&2; exit 2; }
        printf '%s\n' "${names[0]}" > "$attempt/host-test-name"
        echo "Executing native x86-64 exporter test: ${names[0]}" >&2
        timeout --kill-after=5s 90s "$test_bin" "${names[0]}" --exact --nocapture --test-threads=1
    else
        timeout --kill-after=5s 90s blaze test -p blaze-ladder --status-every 5 -- hf_dashi_export_kept_v1 --nocapture
    fi
) 2>&1 | tee "$attempt/test.log" || rc=$?
printf '%s\n' "$rc" > "$attempt/exit-status"
if [[ $rc != 0 ]]; then
    echo "Blaze export not accepted (exit $rc); log: $attempt/test.log" >&2
    tail -n 20 "$attempt/test.log" >&2
    exit "$rc"
fi
# Extraction is admitted only when both the upstream test and the
# completion/count/shape checks succeed.
node "$here/blaze_kept_capture.js" extract "$attempt/test.log" "$attempt/records"
(
    cd "$attempt"
    files=(upstream-revision oracle-blob runner fixture-profile blaze-version.txt blaze-toolchain.txt exit-status test.log records/manifest.json)
    if [[ $runner == cargo-host ]]; then
        files+=(cargo-metadata.json cargo-build.jsonl cargo-build.stderr build-exit-status host-test-path host-test.sha256 host-test-list.txt host-test-name)
    fi
    sha256sum "${files[@]}" > SHA256SUMS
)
printf '%s\n' "$attempt" > "$attempt/success-path"
pointer=$(mktemp "$out/latest-success.tmp.XXXXXX")
cp -- "$attempt/success-path" "$pointer"
mv -- "$pointer" "$out/latest-success"
printf 'Verified capture: %s/records/manifest.json\n' "$attempt"
printf 'Only review/share attempt results; do not commit the upstream worktree or cache.\n'
