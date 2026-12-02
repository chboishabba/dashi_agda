#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
timeout 90s "${CXX:-g++}" -O2 -std=c++17 check_pi_gpu_receipt_format.cpp -lgmpxx -lgmp -lcrypto -o "$work/test"
timeout 90s "$work/test" "$work"
cmp "$work/16.receipt" ../../Docs/support/reference/Paper9NativeBatch16.receipt
timeout 90s python3 - "$work" <<'PY'
import pathlib,sys
sys.path.insert(0,"..")
import paper9_native_receipt_to_agda as owner
root=pathlib.Path(sys.argv[1])
for d in (0,16,32,128,512,1024,3000):
    doc=owner.parse_native((root/f"{d}.receipt").read_text(),root/f"{d}.trace")
    owner.prefixes(doc,sorted(set((0,min(16,d),d))))
    if doc["digits"]!=d: raise ValueError("fixture depth")
print("GPU_RECEIPT_FORMAT_PASS depths=7 fixture16=byte-identical",flush=True)
PY

timeout 90s python3 check_pi_gpu_replay_admission.py "$work"
timeout 90s "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror ../paper9_native_replay.cpp -lgmpxx -lgmp -lcrypto -o "$work/replay"
timeout 90s python3 ../check_paper9_native_replay.py "$work/replay" --reference --fixtures "$work" --reps 3
timeout 90s python3 check_pi_gpu_replay_admission.py "$work" "$work/replay"

timeout 90s python3 ../check_paper9_native_replay_session.py "$work/replay"

timeout 90s python3 ../check_paper9_replay_session_publication.py "$work/replay"

timeout 90s python3 ../check_paper9_shared_replay_publisher.py "$work/replay"

timeout 90s "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror ../check_paper9_native_replay_residual.cpp -lgmpxx -lgmp -o "$work/residual"
timeout 90s "$work/residual"

timeout 90s python3 ../check_paper9_replay_endpoint_modes.py "$work/replay"
