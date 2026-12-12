#!/usr/bin/env python3
"""Actual producer -> independent replay -> immutable publication, both schemas.
No mocks, no GPU. Reuse the production single and retained-session entrypoints.
"""
import argparse
import os
from pathlib import Path
import tempfile
import paper9_gmp_proof_bundle as B
import paper9_native_receipt_to_agda as A


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("producer", type=Path)
    p.add_argument("verifier", type=Path)
    a = p.parse_args()
    depths = [0, 16, 4096, 4096, 8192]
    budget = 16 * 1024 * 1024
    with tempfile.TemporaryDirectory(prefix="p9-cpu-bundles-") as td:
        root = Path(td)
        seen = {}
        for fmt in ("expanded", "factorized"):
            os.environ["PAPER9_RECEIPT_FORMAT"] = fmt
            os.environ["PAPER9_REPLAY_ENDPOINT_MODE"] = "shared"
            out = root / fmt
            out.mkdir()
            for native in (None, a.verifier):
                one = B.produce(a.producer, out, [0, 16, 4096], "stable_forest_peeled", native_replay=native)
                session = B.produce_session(a.producer, out, depths, "stable_forest_peeled", budget,
                    native_replay=native, replay_cache_bytes=budget if native else None)
                rows = session["occurrences"]
                assert [r["digits"] for r in rows] == depths
                assert rows[2]["bundle"] == rows[3]["bundle"] == one["bundle"]
                if native:
                    assert rows[3]["replay_cache"]["computed"] == 0
                    assert rows[3]["replay_cache"]["reused"] > 0
                ids = [r["bundle"] for r in rows]
                if fmt in seen:
                    assert ids == seen[fmt]
                seen[fmt] = ids
                assert {p.name for p in out.iterdir()} == set(ids)
                for row in rows:
                    folder = out / row["bundle"]
                    assert B.verify(folder) == B.verify(folder, native_replay=a.verifier) == row["manifest"]
            print(f"P9_CPU_BUNDLE_FORMAT_PASS format={fmt} occurrences={len(depths)}", flush=True)
        for ex, co in zip(seen["expanded"], seen["factorized"]):
            assert ex != co
            a0, b0 = root / "expanded" / ex, root / "factorized" / co
            assert (a0 / "trace").read_bytes() == (b0 / "trace").read_bytes()
            assert (a0 / "prefixes.json").read_bytes() == (b0 / "prefixes.json").read_bytes()
            assert A.expand_factorized((b0 / "receipt").read_text(), b0 / "trace") == (a0 / "receipt").read_text()
        print("P9_CPU_BUNDLE_INTEGRATION_PASS formats=2 engines=2 sessions=4 single=4 occurrences=20", flush=True)


if __name__ == "__main__":
    main()
