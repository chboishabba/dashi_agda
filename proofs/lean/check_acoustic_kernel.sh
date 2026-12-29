#!/usr/bin/env bash
# Local-only kernel gate. No dependency installation, CI or GPU execution.
set -u
cd -- "$(dirname -- "$0")" || exit 1
pin="8f9d9cff6bd728b17a24e163c9402775d9e6a365"
if [[ ! -f lake-manifest.json || ! -d .lake/packages/mathlib ]]; then
  echo "BLOCKED: bootstrap pinned Mathlib in this acoustic project first" >&2
  exit 2
fi
if [[ "$(git -C .lake/packages/mathlib rev-parse HEAD)" != "$pin" ]]; then
  echo "BLOCKED: wrong Mathlib revision" >&2
  exit 2
fi
if [[ -n "$(git -C .lake/packages/mathlib status --porcelain --untracked-files=no)" ]]; then
  echo "BLOCKED: modified Mathlib sources" >&2
  exit 2
fi
if ! command -v timeout >/dev/null || ! command -v lake >/dev/null; then
  echo "BLOCKED: missing local timeout or Lake" >&2
  exit 2
fi
version="$(lake env lean --version)" || exit 2
printf '%s\n' "$version"
if [[ "$version" != *"version 4.28.0,"* ]]; then
  echo "BLOCKED: wrong Lean toolchain" >&2
  exit 2
fi
failed=0
passed=0
for module in AcousticSourceEnvelope Acoustic369NNLS AcousticSparse AcousticAdaptive AcousticDecision; do
  printf 'BEGIN %s\n' "$module"
  if timeout 90s lake env lean "$module.lean"; then
    printf 'PASS %s\n' "$module"
    passed=$((passed+1))
  else
    rc=$?
    printf 'FAIL %s exit=%s\n' "$module" "$rc" >&2
    failed=$((failed+1))
  fi
done
printf 'acoustic_kernel passed=%s failed=%s gpu=false\n' "$passed" "$failed"
[[ "$failed" -eq 0 ]]
