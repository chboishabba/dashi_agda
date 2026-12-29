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
case "$profile" in baseline|control|runtime) ;; *) echo "invalid fixture profile" >&2; exit 2;; esac
runner=${HF_BLAZE_CAPTURE_RUNNER:-blaze}
build_seconds=${HF_BLAZE_BUILD_SECONDS:-90}
[[ $build_seconds =~ ^[1-9][0-9]{0,3}$ ]] && (( build_seconds <= 7200 )) || { echo "invalid build seconds (1..7200)" >&2; exit 2; }
case "$runner" in
    blaze) tools=(blaze) ;;
    cargo-host) tools=(rustup cargo uname) ;;
    *) echo "invalid HF_BLAZE_CAPTURE_RUNNER: $runner" >&2; exit 2 ;;
esac
for c in git node timeout realpath sha256sum tee sed mktemp cmp "${tools[@]}"; do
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
fresh=0
if [[ ! -e "$out" ]]; then
    fresh=1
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
# Only reviewed tracked host patches are admitted, excluding the pinned oracle.
# Compare the entire remaining tracked diff, including on retry.
host_diff() {
    git -C "$scratch" diff --no-ext-diff --no-textconv --binary --full-index --no-color --no-renames --src-prefix=a/ --dst-prefix=b/ HEAD -- . ":(exclude)$rel"
}
if [[ $fresh == 1 && -n ${HF_BLAZE_HOST_PATCH:-} ]]; then
    [[ $runner == cargo-host ]] || { echo "host patch requires cargo-host" >&2; exit 2; }
    cp -- "$HF_BLAZE_HOST_PATCH" "$out/host.patch"
    if [[ -s "$out/host.patch" ]]; then
        git -C "$scratch" apply --check "$out/host.patch"
        git -C "$scratch" apply "$out/host.patch"
    fi
    [[ $(git hash-object "$scratch/$rel") == "$pin" ]] || { echo "host patch modified pinned oracle" >&2; exit 2; }
elif [[ $fresh == 1 ]]; then
    : > "$out/host.patch"
fi
if [[ -n ${HF_BLAZE_HOST_PATCH:-} ]]; then
    cmp -s "$HF_BLAZE_HOST_PATCH" "$out/host.patch" || { echo "host patch differs from capture owner" >&2; exit 2; }
fi
if [[ -f "$out/host.patch" ]]; then
    host_diff | cmp -s - "$out/host.patch" || { echo "unreviewed tracked host changes" >&2; exit 2; }
else
    [[ -z $(host_diff) ]] || { echo "unexpected scratch edit" >&2; exit 2; }
fi
node "$here/blaze_kept_capture.js" patch "$scratch/$rel" "$profile"
mkdir -p "$out/attempts"
attempt=$(mktemp -d "$out/attempts/run.XXXXXX")
printf '%s\n' "$rev" > "$attempt/upstream-revision"
printf '%s\n' "$pin" > "$attempt/oracle-blob"
printf 'Capture attempt: %s\n' "$attempt" >&2
printf '%s\n' "$runner" > "$attempt/runner"
printf '%s\n' "$profile" > "$attempt/fixture-profile"
if [[ $profile == runtime ]]; then
    sha256sum "$here/blaze_kept_export_runtime.rs.inc" | cut -d " " -f 1 > "$attempt/export-hook-sha256"
    git hash-object "$scratch/$rel" > "$attempt/instrumented-oracle-blob"
fi
printf '%s\n' "$build_seconds" > "$attempt/build-seconds"
if [[ -f "$out/host.patch" ]]; then cp -- "$out/host.patch" "$attempt/host.patch"; else : > "$attempt/host.patch"; fi
if [[ $profile == runtime ]]; then
    fixture=${HF_BLAZE_RUNTIME_FIXTURE:-"$here/fixtures/control.rs"}
    [[ -f "$fixture" && -s "$fixture" && $(wc -c < "$fixture") -le 1048576 ]] || { echo "invalid runtime fixture" >&2; exit 2; }
    cp -- "$fixture" "$attempt/fixture.rs"
    export HF_BLAZE_FIXTURE_FILE="$attempt/fixture.rs"
    [[ $runner == cargo-host ]] || { echo "runtime profile requires cargo-host" >&2; exit 2; }
fi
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
        # Allow an explicitly retained target directory to be reused across
        # fixture/profile attempts; the default remains capture-local.
        export CARGO_TARGET_DIR="${HF_BLAZE_CARGO_TARGET_DIR:-$out/cargo-target}"
        mkdir -p "$CARGO_TARGET_DIR"
        echo "Host Cargo manifest preflight" >&2
        timeout --kill-after=5s 90s rustup run "$nightly" cargo metadata --locked --no-deps --format-version 1 > "$attempt/cargo-metadata.json" || exit $?
        echo "Building the exporter without running any tests" >&2
        # JSON compiler-artifact messages identify the actual built executable.
        # Keep stderr separate so warnings cannot corrupt the artifact stream.
        build_rc=0
        timeout --kill-after=5s "${build_seconds}s" rustup run "$nightly" cargo test --locked --target x86_64-unknown-linux-gnu -p blaze-ladder --lib --no-run --message-format=json-render-diagnostics > "$attempt/cargo-build.jsonl" 2> >(tee "$attempt/cargo-build.stderr" >&2) || build_rc=$?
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
        if [[ ${HF_BLAZE_BUILD_ONLY:-0} == 1 ]]; then
            [[ $profile == runtime ]] || { echo "build-only requires runtime profile" >&2; exit 2; }
            echo "Host exporter built; no subject execution requested" >&2
            exit 0
        fi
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
if [[ ${HF_BLAZE_BUILD_ONLY:-0} == 1 ]]; then
    [[ $runner == cargo-host && $profile == runtime && -f "$attempt/host-test-name" ]] || exit 2
    (cd "$attempt"; sha256sum upstream-revision oracle-blob runner fixture-profile export-hook-sha256 instrumented-oracle-blob build-seconds host.patch blaze-version.txt blaze-toolchain.txt exit-status cargo-metadata.json cargo-build.jsonl cargo-build.stderr build-exit-status host-test-path host-test.sha256 host-test-list.txt host-test-name > BUILD_SHA256SUMS)
    printf 'Runtime exporter build receipt: %s\n' "$attempt"
    exit 0
fi
if [[ $profile == runtime ]]; then
    node "$here/extract_runtime_blaze.js" "$attempt/test.log" "$attempt/fixture.rs" "$attempt/records"
else
    node "$here/blaze_kept_capture.js" extract "$attempt/test.log" "$attempt/records"
fi
(
    cd "$attempt"
    files=(upstream-revision oracle-blob runner fixture-profile build-seconds host.patch blaze-version.txt blaze-toolchain.txt exit-status test.log records/manifest.json)
    if [[ $runner == cargo-host ]]; then
        files+=(cargo-metadata.json cargo-build.jsonl cargo-build.stderr build-exit-status host-test-path host-test.sha256 host-test-list.txt host-test-name)
    fi
    if [[ $profile == runtime ]]; then files+=(fixture.rs records/runtime-receipt.json export-hook-sha256 instrumented-oracle-blob); fi
    sha256sum "${files[@]}" > SHA256SUMS
)
printf '%s\n' "$attempt" > "$attempt/success-path"
pointer=$(mktemp "$out/latest-success.tmp.XXXXXX")
cp -- "$attempt/success-path" "$pointer"
mv -- "$pointer" "$out/latest-success"
printf 'Verified capture: %s/records/manifest.json\n' "$attempt"
printf 'Only review/share attempt results; do not commit the upstream worktree or cache.\n'
