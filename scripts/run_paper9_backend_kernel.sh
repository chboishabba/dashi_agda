#!/usr/bin/env bash
# Local, ordered, fail-closed kernel acceptance. No CI.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
agda_bin=${AGDA:-agda}
limit=${PAPER9_KERNEL_TIMEOUT:-90}
[[ "$limit" =~ ^[1-9][0-9]*$ ]] || { echo 'invalid kernel timeout' >&2; exit 2; }
command -v "$agda_bin" >/dev/null || { echo 'BLOCKED: Agda executable unavailable' >&2; exit 2; }
root=${PAPER9_KERNEL_LOG_DIR:-$(mktemp -d)}
mkdir -p "$root"
roots=(
 Paper9SPVNTTSpectralExact
 Paper9SPVNTTPrimeFieldExact
 Paper9SPVNTTPrimeLanesExact
 Paper9SPVNTTBitAddressExact
 Paper9SPVNTTWordWeldExact
 Paper9SPVNTTLiteralMontgomeryExact
 Paper9SPVNTTFlatStageExact
 Paper9SPVNTTFusedWordExact
 Paper9SPVNTTFusedStageExact
 Paper9SPVFusedCarryEmitExact
 Paper9SPVNTTConvolutionCarryExact
 Paper9SPVNTTConcreteCRTExact
 Paper9SPVFixedWidthExact
 Paper9SPVHierarchicalReadoutExact
 Paper9SPVBackendReceiptExact
 Paper9CompactTraceDecoderExact
 Paper9CompactTraceSourceEndpointExact
 Paper9FactorizedReceiptExact
 Paper9FiniteEndpointAdmissionExact
)
echo "KERNEL_LOG $root"
"$agda_bin" --version | tee "$root/version.txt"
printf 'module\tstatus\telapsed_s\n' > "$root/status.tsv"
start=$SECONDS
done_count=0
for name in "${roots[@]}"; do
 echo "KERNEL_START $((done_count+1))/${#roots[@]} $name"
 before=$SECONDS
 set +e
 timeout "$limit" "$agda_bin" --safe -i . "$@" "DASHI/Foundations/$name.agda" > "$root/$name.log" 2>&1
 status=$?
 set -e
 elapsed=$((SECONDS-before))
 printf '%s\t%s\t%s\n' "$name" "$status" "$elapsed" >> "$root/status.tsv"
 if ((status!=0)); then
  tail -n 40 "$root/$name.log" >&2
  echo "KERNEL_HELD module=$name exit=$status log=$root/$name.log" >&2
  exit "$status"
 fi
 done_count=$((done_count+1))
 total=$((SECONDS-start))
 eta=$((total*(${#roots[@]}-done_count)/done_count))
 echo "KERNEL_PROGRESS $done_count/${#roots[@]} elapsed_s=$total rough_eta_s=$eta"
done
echo "KERNEL_PASS roots=$done_count logs=$root"
