#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
timeout 90s "${CXX:-g++}" -O2 -std=c++17 check_pi_gpu_receipt_format.cpp -lgmpxx -lgmp -lcrypto -o "$work/test"
export PAPER9_RECEIPT_FORMAT=expanded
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

timeout 90s python3 ../check_paper9_factorized_receipt.py "$work/replay" --reference --fixtures "$work" --reps 3
mkdir "$work/factorized"
PAPER9_RECEIPT_FORMAT=factorized timeout 90s "$work/test" "$work/factorized"
timeout 90s python3 - "$work" <<'PY'
import pathlib,sys
sys.path.insert(0,"..")
import paper9_native_receipt_to_agda as A
import paper9_gmp_proof_bundle as B
root=pathlib.Path(sys.argv[1])
for d in (0,16,32,128,512,1024,3000):
    original=root/f"{d}.receipt"; trace=root/f"{d}.trace"
    compact=root/"factorized"/original.name; ct=compact.with_suffix(".trace")
    assert trace.read_bytes()==ct.read_bytes()
    assert A.expand_factorized(compact.read_text(),ct)==original.read_text()
    assert A.parse_native(compact.read_text(),ct)==A.parse_native(original.read_text(),trace)
print("P9_FACTORIZED_WRITER_PASS depths=7 literal_expansion=byte_identical",flush=True)
PY

timeout 90s python3 ../check_paper9_factorized_publication.py "$work/replay"

timeout 90s "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror ../check_paper9_native_replay_cut.cpp -lgmpxx -lgmp -o "$work/cut"
timeout 90s "$work/cut"
timeout 90s python3 ../check_paper9_native_replay_cut.py "$work/replay"

timeout 90s "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror ../check_pi_p0_factorized_endpoint.cpp -lgmpxx -lgmp -o "$work/endpoint"
timeout 90s "$work/endpoint"
timeout 90s "${CXX:-g++}" -O2 -std=c++17 -pthread ../paper9_gmp_native_certificate.cpp -lgmpxx -lgmp -lcrypto -o "$work/producer"
timeout 90s python3 ../check_paper9_factorized_producer.py "$work/producer" "$work/replay"
timeout 90s "${CXX:-g++}" -O2 -std=c++17 -pthread -DPAPER9_TEST_GUARD_BITS=-8 -DPAPER9_TEST_MAX_ATTEMPTS=32 ../paper9_gmp_native_certificate.cpp -lgmpxx -lgmp -lcrypto -o "$work/stress-producer"
timeout 90s python3 ../check_paper9_factorized_producer.py "$work/stress-producer" "$work/replay" --digits 16 128 1024 --require-repair

timeout 90s "${CXX:-g++}" -O3 -std=c++17 -Wall -Wextra -Werror ../check_pi_p0_factorized_retry.cpp -lgmpxx -lgmp -o "$work/endpoint-retry"
timeout 90s "$work/endpoint-retry"
