#!/usr/bin/env bash
# Local common-control compiler acceptance entry point; no CI or uploads.
# Both typed and aggregate CFG execution must pass. Extended runtime captures
# use run_blaze_guarded.sh and run_blaze_linked_calls.sh; this is not that gate.
set -euo pipefail
if [[ $# != 2 ]]; then echo "usage: bash $0 BLAZE_SOURCE_CHECKOUT CAPTURE_DIRECTORY" >&2; exit 2; fi
here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$here/../.." && pwd)
out=$(realpath -m -- "$2")
mkdir -p -- "$out/acceptance"
attempt=$(mktemp -d "$out/acceptance/run.XXXXXX")
echo "Acceptance logs: $attempt"
case "${HF_BLAZE_CAPTURE_RUNNER:-blaze}" in
    blaze) runner_tools=(blaze) ;;
    cargo-host) runner_tools=(rustup cargo) ;;
    *) echo "invalid capture runner" >&2; exit 2 ;;
esac
for c in node g++ timeout git "${runner_tools[@]}"; do command -v "$c" >/dev/null || { echo "missing $c"; exit 2; }; done
# Keep logs, including failures. No assumption that upstream compilation can
# complete cold in one 90 second window.
node "$here/check_host_test_selection.js" | tee "$attempt/host-selection.log"
node "$here/check_blaze_kept_capture.js" | tee "$attempt/transport.log"
node "$here/check_kept_cfg.js" | tee "$attempt/lowering.log"
timeout --kill-after=5s 90s g++ -std=c++20 -O2 -Wall -Wextra -Werror "$root/fracdash-impl/native/hf_run.cpp" -o "$attempt/hf_run" 2>&1 | tee "$attempt/build.log"
timeout --kill-after=5s 90s g++ -std=c++20 -O2 -Wall -Wextra -Werror "$root/fracdash-impl/native/typed_cfg_run.cpp" -o "$attempt/typed_cfg_run" 2>&1 | tee "$attempt/typed-build.log"
node "$here/check_native_cfg_cli.js" "$attempt/hf_run" "$attempt/native" "$attempt/typed_cfg_run" | tee "$attempt/native.log"
HF_BLAZE_FIXTURE_PROFILE=control bash "$here/capture_blaze_kept.sh" "$1" "$out/capture-control" | tee "$attempt/capture.log"
capture=$(cat "$out/capture-control/latest-success")
case "$capture/" in "$out/capture-control/attempts/"*) ;; *) echo "unexpected capture path"; exit 2;; esac
(cd "$capture"; sha256sum --check --strict SHA256SUMS) | tee "$attempt/capture-hashes.log"
node "$here/check_blaze_integration.js" "$attempt/typed_cfg_run" "$attempt/hf_run" "$capture/records" "$attempt/integration" | tee "$attempt/integration.log"
(cd "$attempt"; sha256sum integration/receipt.json capture-hashes.log integration.log native.log > SHA256SUMS)
# The control fixture is not the entire linked/guarded P0 campaign.
# Preserve exact binary and receipt identities, and require the restored
# integration checker to exercise the common native commuting square.
node -e 'const r=require(process.argv[1]); if(r.accepted!==true||r.common_checks<=0||r.rows.some(x=>x.status!=="passed"||x.checks.some(c=>!c.prefix_checkpoint_verified||!c.historical_point_reopened||!c.terminal_replay_verified))) process.exit(1)' "$attempt/integration/receipt.json"
(cd "$attempt"; sha256sum hf_run typed_cfg_run integration/receipt.json > SHA256SUMS; sha256sum --check --strict SHA256SUMS)
printf 'PASS\n' > "$attempt/status"
printf 'Acceptance receipt: %s/integration/receipt.json\n' "$attempt"
