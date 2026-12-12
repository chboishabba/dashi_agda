#!/usr/bin/env bash
# Dedicated worker; existing Nix installation and separate clean Git checkout.
# Reuse the repository's guarded Agda checker. No notebook, CI, shared mutable
# shadow, flake-lock modification, or alternate Agda compiler fallback.
set -euo pipefail
[[ $# == 2 ]] || { echo "usage: bash $0 EXACT_HEAD NEW_WORKER_DIRECTORY" >&2; exit 2; }
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
expected=$1
[[ $expected =~ ^[0-9a-f]{40}$ ]] || { echo "full Git SHA required" >&2; exit 2; }
[[ $(git -C "$repo" rev-parse HEAD) == "$expected" ]] || { echo "wrong source head" >&2; exit 2; }
[[ -z $(git -C "$repo" status --porcelain --untracked-files=normal) ]] || { echo "use a separate clean checkout" >&2; exit 2; }
out=$(realpath -m -- "$2")
case "$out/" in "$repo/"*) echo "worker cache must be outside source checkout" >&2; exit 2;; esac
# A new directory is a worker lease. Never delete or reuse another worker's
# mutable cache; resume this worker by invoking the underlying checker with
# its recorded exact environment, not by sharing the shadow tree.
mkdir -- "$out"
export PATH="$HOME/.nix-profile/bin:$PATH"
for tool in nix git rsync timeout sha256sum tee flock; do
    command -v "$tool" >/dev/null || { echo "missing $tool" >&2; exit 2; }
done
cd "$repo"
printf '%s\n' "$expected" > "$out/source-head"
git hash-object flake.nix flake.lock scripts/run_agda29_parallel_check.sh > "$out/build-input-blobs"
nix --version > "$out/nix-version"
build_seconds=${HF_NIX_BUILD_SECONDS:-3600}
target_seconds=${HF_AGDA_TARGET_SECONDS:-1800}
for n in "$build_seconds" "$target_seconds"; do
    [[ $n =~ ^[1-9][0-9]{0,3}$ ]] && (( n <= 7200 )) || { echo "invalid bounded time" >&2; exit 2; }
done
# Exact pinned experimental stdlib source. A different stdlib is a different
# acceptance campaign, not a hidden fallback from a failed proof.
stdlib_rev=008f12c2908479567a3ae3c873f9cf0b8fe5987e
stdlib="$out/stdlib-source"
git init -q "$stdlib"
git -C "$stdlib" remote add origin https://github.com/agda/agda-stdlib.git
timeout --kill-after=10s 300s git -C "$stdlib" fetch --depth=1 origin "$stdlib_rev" 2>&1 | tee "$out/stdlib-fetch.log"
git -C "$stdlib" checkout -q --detach "$stdlib_rev"
[[ $(git -C "$stdlib" rev-parse HEAD) == "$stdlib_rev" && -d "$stdlib/src" ]] || exit 2
printf '%s\n' "$stdlib_rev" > "$out/stdlib-head"
# This is exactly the package exported by the pinned repo flake, not
# agda-with-dashi-deps. Existing Nix store objects are reused normally.
rc=0
timeout --kill-after=10s "${build_seconds}s" nix build --no-update-lock-file --no-write-lock-file --no-link --print-out-paths --max-jobs 2 --cores 2 .#agda29-parallel > "$out/agda-store-path" 2> "$out/nix-build.log" || rc=$?
printf '%s\n' "$rc" > "$out/nix-build.rc"
cat "$out/nix-build.log"
[[ $rc == 0 ]] || exit "$rc"
mapfile -t paths < "$out/agda-store-path"
[[ ${#paths[@]} == 1 && ${paths[0]} == /nix/store/* && -x "${paths[0]}/bin/agda" ]] || { echo "unexpected Agda store path" >&2; exit 2; }
export AGDA_BIN="${paths[0]}/bin/agda"
"$AGDA_BIN" --version | tee "$out/agda-version"
sha256sum "$AGDA_BIN" > "$out/agda-bin.sha256"
export AGDA_STDLIB_SRC_29="$stdlib/src"
export DASHI_REPO_ROOT="$repo" DASHI_AGDA29_CACHE_ROOT="$out/shadow-cache"
export DASHI_STATUS_DIR="$out/status" XDG_CACHE_HOME="$out/xdg"
export DASHI_NO_TMUX=1 DASHI_AGDA29_EPHEMERAL=0 DASHI_AGDA29_CLEAN=0
export DASHI_SKIP_RSYNC=0 DASHI_SYNC_ONLY=0 AGDA_STDLIB_UPDATE=0
export AGDA_JOBS=1 DASHI_AGDA_RSS_LIMIT_MB="${HF_AGDA_RSS_MB:-8192}"
export AGDA_RTS_HEAP="${HF_AGDA_HEAP:-6G}"
unset AGDA_TARGETS_FILE AGDA_PROFILE AGDA_PROFILE_VERBOSITY
printf '%s\n' "jobs=$AGDA_JOBS" "rss_mb=$DASHI_AGDA_RSS_LIMIT_MB" "heap=$AGDA_RTS_HEAP" "target_seconds=$target_seconds" > "$out/policy"
targets=(
 DASHI/ComputerScience/HyperfabricActivationAddressExact.agda
 DASHI/ComputerScience/HyperfabricFinitePrimeRuleExact.agda
 DASHI/ComputerScience/HyperfabricVariableClockSimulationExact.agda
 DASHI/ComputerScience/HyperfabricOwnedContinuationExact.agda
 DASHI/ComputerScience/HyperfabricMemoryLoanJoinExact.agda
 DASHI/ComputerScience/HyperfabricGuardedAddressExact.agda
 DASHI/ComputerScience/HyperfabricScalarCallABIExact.agda
 DASHI/ComputerScience/HyperfabricDenseContinuationRankExact.agda
 DASHI/ComputerScience/HyperfabricWideAffineRadixExact.agda
 DASHI/ComputerScience/HyperfabricIndexedPriorityExact.agda
 DASHI/ComputerScience/HyperfabricContinuationTapeCodecExact.agda
 DASHI/ComputerScience/HyperfabricBalancedTapeUniversalityExact.agda
 DASHI/ComputerScience/HyperfabricFractranCompilerExact.agda
 DASHI/ComputerScience/HyperfabricFractranTraceExact.agda
 DASHI/ComputerScience/HyperfabricFractranPrimeArithmeticExact.agda
 DASHI/ComputerScience/HyperfabricFractranIntegerRealizationExact.agda
 DASHI/ComputerScience/HyperfabricCFGNetworkWeldExact.agda
 DASHI/ComputerScience/HyperfabricTypedStateTransportExact.agda
)
printf '%s\n' "${targets[@]}" > "$out/targets"
for t in "${targets[@]}"; do
    git ls-files --error-unmatch -- "$t" >/dev/null
done
sha256sum "${targets[@]}" > "$out/target-source.sha256"
printf 'target\texit_status\n' > "$out/results.tsv"
failed=0
for t in "${targets[@]}"; do
    slug=$(basename "$t" .agda)
    export AGDA_LOG_PATH="$out/$slug.agda.log"
    rc=0
    timeout --kill-after=10s "${target_seconds}s" bash scripts/run_agda29_parallel_check.sh "$t" 2>&1 | tee "$out/$slug.worker.log" || rc=$?
    printf '%s\t%s\n' "$t" "$rc" >> "$out/results.tsv"
    [[ $rc == 0 ]] || failed=1
done
# Source and toolchain identities are checked again before publishing.
[[ $(git rev-parse HEAD) == "$expected" ]] || { echo "source head changed" >&2; exit 2; }
git diff --quiet HEAD -- || { echo "tracked source changed" >&2; exit 2; }
sha256sum --check "$out/target-source.sha256"
(
 cd "$out"
 sha256sum source-head build-input-blobs nix-version stdlib-head agda-store-path agda-version agda-bin.sha256 policy targets target-source.sha256 results.tsv *.worker.log > SHA256SUMS
)
cat "$out/results.tsv"
exit "$failed"
