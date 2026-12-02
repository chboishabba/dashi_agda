#!/usr/bin/env bash
# Local-only, checkpointed 90-second per-fixture max-cut. No GitHub Actions.
set -euo pipefail
cd "$(dirname "$0")"
PYTHON="${PYTHON:-python3}"
TIMEOUT_SECONDS="${TIMEOUT_SECONDS:-90}"
RECEIPTS="${RECEIPTS:-./solar_maxcut_receipts}"
mkdir -p "$RECEIPTS"
# Invalidate cached checkpoints when sibling Python dependencies change.
# Conservative scope: all Python files in this script directory and this runner.
runtime_hash="$($PYTHON -c 'import sys,platform,numpy,scipy,sympy,mpmath; print(sys.version,platform.platform(),numpy.__version__,scipy.__version__,sympy.__version__,mpmath.__version__)' | sha256sum | cut -d ' ' -f1)"
source_hash="$(find . -maxdepth 1 -type f \( -name '*.py' -o -name 'run_solar_maxcut_local.sh' \) -print0 | sort -z | xargs -0 sha256sum | sha256sum | cut -d ' ' -f1)"
# Keep the prior 49-family campaign. P0_ONLY=1 selects the new
# passive-first observation/endpoint owners without rerunning it.
# No physical admission is implied by these conditional fixtures.
legacy_entries=(
check_solar_native_contract_sympy.py 
  check_solar_indexed_stage_tangent_sympy.py 
  check_passive_global_exact_sympy.py 
  check_two_load_bernstein_sympy.py 
  check_four_world_source_off_sympy.py 
  check_solar_four_world_interaction_sympy.py 
  check_solar_zero_population_stratified_sympy.py 
  check_solar_support_transition_sympy.py 
  check_solar_support_boundary_cayley_sympy.py 
  check_solar_common_atlas_sympy.py 
  check_solar_common_atlas_native.py 
  check_solar_support_transition_native.py 
  check_solar_amplitude_path_sympy.py 
  check_solar_amplitude_event.py 
  check_solar_quadratic_jet.py 
  check_solar_passive_restoration_box.py 
  check_solar_restoration_geometry.py 
  check_solar_asymptotic_return.py 
  check_solar_controlled_terminal_return.py 
  check_solar_nested_cochain_refinement.py 
  check_solar_evolution_tail.py 
  check_solar_sparse_cone.py 
  check_solar_jet_error.py 
  check_solar_event_rounding.py 
  check_solar_native_assembly.py 
  check_solar_native_nested_assembly.py 
  check_solar_native_forward.py 
  check_solar_native_nonfrozen_binary.py 
  check_solar_exact_affine_port.py 
  check_solar_native_jet_shadow.py 
  check_solar_native_tail_observability.py 
  check_solar_exact_material_interval.py 
  check_solar_exact_tail_endpoint.py 
  check_solar_distributed_tail.py 
  check_solar_native_matched_return.py 
  check_solar_direct_passive_binary.py 
  check_squared_restoration_sympy.py 
  check_frozen_population_identity.py 
  check_solar_material_cache_parity.py 
  check_solar_rational_reflection_box.py 
  check_solar_spherical_material_atlas.py 
  check_solar_spherical_reverse_integration.py 
  check_solar_spherical_reverse_atlas.py 
  check_solar_spherical_quadratic_path.py 
  check_solar_spherical_two_jet.py 
  check_solar_sparse_spherical_parity.py 
  check_solar_nested_campaign.py 
  check_solar_nested_campaign_jet.py 
  check_solar_matched_passive.py
)
p0_entries=(
  solar_earth_source_history_budget.py
  solar_earth_observation_certificate.py
  solar_earth_joint_receiver_fibre.py
  solar_earth_joint_feasibility_gate.py
  solar_earth_event_observation_join.py
  solar_earth_frozen_receiver_accuracy.py
  solar_earth_mhd_boundary_work.py
  solar_earth_planetary_history_bounds.py
)
case "${P0_ONLY:-0}" in
  0) entries=("${legacy_entries[@]}" "${p0_entries[@]}");;
  1) entries=("${p0_entries[@]}");;
  *) echo "P0_ONLY must be 0 or 1" >&2; exit 2;;
esac
total=${#entries[@]}
done_count=0
run_count=0
start_seconds=$SECONDS
progress() {
  "$PYTHON" -c 'import sys; n,total,ran,elapsed=map(int,sys.argv[1:]); rate=ran/max(1,elapsed); eta=(total-n)/rate if rate else None; print(f"fixtures {n}/{total}; executed {ran}; rate {rate:.3f}/s; ETA {eta:.1f}s" if eta is not None else f"fixtures {n}/{total}; cached only; ETA unknown",flush=True)' "$done_count" "$total" "$run_count" "$((SECONDS-start_seconds))"
}
for entry in "${entries[@]}"; do
  if [[ ! -f "$entry" ]]; then
    echo "MISSING_SOURCE: $entry" >&2
    exit 2
  fi
  args=()
  if [[ "$entry" == solar_earth_event_observation_join.py ]]; then args=(--fixture); fi
  hash="$(printf '%s\n' "$source_hash" "$runtime_hash" "$(sha256sum "$entry")" "${args[@]}" | sha256sum | cut -d ' ' -f1)"
  status="$RECEIPTS/$entry.$hash.status"
  log="$RECEIPTS/$entry.$hash.log"
  if [[ -f "$status" && -f "$log" ]] && [[ $(cat "$status") == "PASS $(sha256sum "$log" | cut -d ' ' -f1)" ]]; then
    echo "CACHED PASS $entry $hash"
    done_count=$((done_count+1)); progress
    continue
  fi
  # A failed or interrupted stage cannot retain a previous PASS receipt.
  rm -f "$status"
  echo "RUN $entry $hash"
  if timeout "${TIMEOUT_SECONDS}s" "$PYTHON" "$entry" "${args[@]}" >"$log.partial" 2>&1; then
    mv "$log.partial" "$log"
    printf 'PASS %s\n' "$(sha256sum "$log" | cut -d ' ' -f1)" >"$status.partial"
    mv "$status.partial" "$status"
    echo "PASS $entry"
    done_count=$((done_count+1)); run_count=$((run_count+1)); progress
  else
    code=$?
    mv "$log.partial" "$log"
    printf 'EXIT_%s\n' "$code" >"$status.partial"
    mv "$status.partial" "$status"
    echo "FAIL $entry exit=$code; see $log" >&2
    exit "$code"
  fi
done
echo "CONDITIONAL_FIXTURES_COMPLETE $done_count/$total; physical_admission=false; raw_archive_replay=separate; kernel_acceptance=separate"
