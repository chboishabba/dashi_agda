#!/usr/bin/env bash
# Native exact recursive and durable gates, no CI and no GPU.
set -euo pipefail
[[ $# == 1 ]] || { echo "usage: bash $0 NEW_RECEIPT_DIRECTORY" >&2; exit 2; }
repo=$(cd -- "$(dirname -- "$0")/.." && pwd)
out=$(realpath -m -- "$1")
mkdir -- "$out"
cd "$repo"
git rev-parse HEAD > "$out/head"
cxx=${CXX:-g++}
"$cxx" --version > "$out/compiler"
native=fracdash-impl/native
files=(signed_fractran.hpp typed_state.hpp graph_fractran.hpp typed_cfg_fractran.hpp wide_affine_transfer.hpp literal_continuation_cfg.hpp graph_fractran_literal.hpp check_literal_continuation_cfg.cpp typed_cfg_wire.hpp signed_graph_wire_core.hpp tape_checkpoint.hpp wide_cfg_checkpoint.hpp wide_cfg_cli.hpp check_wide_cfg_checkpoint.cpp hf_run.cpp)
for f in "${files[@]}"; do printf '%s %s\n' "$(git hash-object "$native/$f")" "$native/$f"; done > "$out/source-blobs"
for n in check_literal_continuation_cfg check_wide_cfg_checkpoint hf_run; do
    timeout --kill-after=5s 90s "$cxx" -std=c++20 -O2 -Wall -Wextra -Werror "$native/$n.cpp" -o "$out/$n" 2>&1 | tee "$out/$n.build.log"
done
timeout --kill-after=5s 90s "$out/check_literal_continuation_cfg" | tee "$out/dense.log"
timeout --kill-after=5s 90s "$out/check_literal_continuation_cfg" padded | tee "$out/padded.log"
timeout --kill-after=5s 90s "$out/check_wide_cfg_checkpoint" | tee "$out/wire.log"
node scripts/check_wide_cfg_process.js "$out/check_wide_cfg_checkpoint" "$out/hf_run" "$out/process" | tee "$out/process.log"
(cd "$out"; sha256sum head compiler source-blobs *.log process/receipt.json > SHA256SUMS)
echo "Accepted native wide history campaign: $out"
