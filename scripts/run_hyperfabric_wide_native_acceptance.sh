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
files=(signed_fractran.hpp typed_state.hpp graph_fractran.hpp typed_cfg_fractran.hpp wide_affine_transfer.hpp literal_continuation_cfg.hpp graph_fractran_literal.hpp check_literal_continuation_cfg.cpp typed_cfg_wire.hpp signed_graph_wire_core.hpp tape_checkpoint.hpp wide_cfg_checkpoint.hpp wide_cfg_cli.hpp check_wide_cfg_checkpoint.cpp hf_run.cpp indexed_checkpoint.hpp compiler_graph_checkpoint.hpp typed_cfg_checkpoint.hpp cfg_network.hpp affine_history.hpp graph_fractran_affine.hpp check_typed_cfg_fractran.cpp check_guarded_cfg.cpp check_frame_memory.cpp check_literal_table.cpp)
for f in "${files[@]}"; do printf '%s %s\n' "$(git hash-object "$native/$f")" "$native/$f"; done > "$out/source-blobs"
printf '%s %s\n' "$(git hash-object scripts/check_literal_continuation_cfg.js)" scripts/check_literal_continuation_cfg.js >> "$out/source-blobs"
timeout --kill-after=5s 90s node scripts/check_literal_continuation_cfg.js | tee "$out/composed-model.log"
for n in check_literal_continuation_cfg check_wide_cfg_checkpoint check_typed_cfg_fractran check_guarded_cfg check_frame_memory check_literal_table hf_run; do
    timeout --kill-after=5s 90s "$cxx" -std=c++20 -O2 -Wall -Wextra -Werror "$native/$n.cpp" -o "$out/$n" 2>&1 | tee "$out/$n.build.log"
done
timeout --kill-after=5s 90s "$out/check_literal_continuation_cfg" | tee "$out/dense.log"
timeout --kill-after=5s 90s "$out/check_literal_continuation_cfg" padded | tee "$out/padded.log"
timeout --kill-after=5s 90s "$out/check_wide_cfg_checkpoint" | tee "$out/wire.log"
node scripts/check_wide_cfg_process.js "$out/check_wide_cfg_checkpoint" "$out/hf_run" "$out/process" | tee "$out/process.log"
timeout --kill-after=5s 90s "$out/check_typed_cfg_fractran" | tee "$out/bounded.log"
timeout --kill-after=5s 90s "$out/check_guarded_cfg" | tee "$out/guarded.log"
timeout --kill-after=5s 90s "$out/check_frame_memory" | tee "$out/frame.log"
timeout --kill-after=5s 90s "$out/check_literal_table" | tee "$out/literal-table.log"
frontend=scripts/compiler_frontend_graph_20261201
for n in check_blaze_kept_capture check_runtime_blaze check_keyed_capture check_bodyref_coordinates check_kept_cfg check_link_kept_calls check_linked_arity; do
    timeout --kill-after=5s 90s node "$frontend/$n.js" | tee "$out/$n.log"
done
node "$frontend/check_native_cfg_cli.js" "$out/hf_run" "$out/bounded-process" | tee "$out/bounded-process.log"
node "$frontend/check_link_kept_calls_native.js" "$out/hf_run" "$out/linked-process" | tee "$out/linked-process.log"
node "$frontend/check_guarded_blaze.js" "$out/hf_run" "$out/guarded-process" | tee "$out/guarded-process.log"
node "$frontend/check_guarded_array_cfg.js" "$out/hf_run" "$out/join-process" | tee "$out/join-process.log"
node "$frontend/check_guarded_loans.js" "$out/hf_run" "$out/loan-process" | tee "$out/loan-process.log"
node "$frontend/check_checked_loans.js" "$out/hf_run" "$out/checked-loan-process" | tee "$out/checked-loan-process.log"
node "$frontend/check_linked_memory.js" "$out/hf_run" "$out/frame-process" | tee "$out/frame-process.log"
node "$frontend/check_wide_product_chart.js" | tee "$out/wide-product-chart.log"
node "$frontend/check_wide_object_chart.js" "$out/hf_run" "$out/wide-object-process" | tee "$out/wide-object-chart.log"
node "$frontend/check_wide_quotient_residual.js" "$out/hf_run" "$out/wide-quotient-process" | tee "$out/wide-quotient-residual.log"
node "$frontend/check_wide_compound_abi.js" "$out/hf_run" "$out/wide-compound-process" | tee "$out/wide-compound-abi.log"
node "$frontend/check_sparse_comparison_copy.js" | tee "$out/sparse-comparison-copy.log"
node "$frontend/check_wide_scalar_chart.js" "$out/hf_run" "$out/word-process" | tee "$out/word-process.log"
(cd "$out"; sha256sum head compiler source-blobs *.log process/receipt.json bounded-process/receipt.json linked-process/receipt.json guarded-process/receipt.json join-process/receipt.json loan-process/receipt.json checked-loan-process/receipt.json frame-process/receipt.json wide-object-process/receipt.json wide-quotient-process/receipt.json wide-compound-process/receipt.json word-process/receipt.json > SHA256SUMS)
echo "Accepted native wide history campaign: $out"
