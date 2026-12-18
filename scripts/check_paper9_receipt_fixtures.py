#!/usr/bin/env python3
"""Original shared writer's byte identity and independent reference checks."""
import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path
import paper9_native_receipt_to_agda as A
from paper9_host_acceptance import ROOT, DEPTHS


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("format", choices=("expanded", "factorized"))
    p.add_argument("--native-replay", type=Path)
    a = p.parse_args()
    root = a.work
    expected = {f"{d}.{ext}" for d in DEPTHS for ext in ("receipt", "trace")}
    for folder in (root,) if a.format == "expanded" else (root, root / "factorized"):
        assert {p.name for p in folder.iterdir() if p.suffix in (".receipt", ".trace")} == expected
    assert (root / "16.receipt").read_bytes() == (ROOT / "Docs/support/reference/Paper9NativeBatch16.receipt").read_bytes()
    native_cases = refusals = 0
    for d in DEPTHS:
        original = root / f"{d}.receipt"
        trace = original.with_suffix(".trace")
        doc = A.parse_native(original.read_text(), trace)
        assert doc["digits"] == d
        depths = sorted({0, min(16, d), d})
        expected_rows = A.prefixes(doc, depths)
        bodies = [original]
        if a.format == "factorized":
            compact = root / "factorized" / original.name
            ct = compact.with_suffix(".trace")
            assert trace.read_bytes() == ct.read_bytes()
            assert A.expand_factorized(compact.read_text(), ct) == original.read_text()
            assert A.parse_native(compact.read_text(), ct) == doc
            bodies.append(compact)
        if a.native_replay:
            want = {k: doc[k] for k in ("digits", "n", "bits", "sha256")}
            want["prefixes"] = expected_rows
            for path in bodies:
                for mode, audit in (("direct", "0"), ("shared", "0"), ("shared", "1")):
                    env = dict(os.environ, PAPER9_REPLAY_ENDPOINT_MODE=mode,
                               PAPER9_REPLAY_AUDIT_COARSENING=audit, PAPER9_REPLAY_AUDIT_CUTS=audit,
                               PAPER9_REPLAY_PROFILE="0")
                    proc = subprocess.run([str(a.native_replay.resolve()), str(path), str(path.with_suffix(".trace")),
                                           *map(str, depths)], env=env, capture_output=True, text=True, timeout=80)
                    if proc.returncode:
                        raise ValueError(proc.stderr)
                    assert json.loads(proc.stdout) == want
                    native_cases += 1
    if a.native_replay:
        # The literal zero-depth producer exercises negative-zero grammar
        # in both schemas. Neither independent engine may accept it.
        with tempfile.TemporaryDirectory(prefix="p9-writer-refusal-") as td:
            bad = Path(td) / "receipt"
            for folder in (root,) if a.format == "expanded" else (root, root / "factorized"):
                text = (folder / "0.receipt").read_text().replace("digits 0\n", "digits -0\n")
                trace = folder / "0.trace"
                try:
                    A.parse_native(text, trace)
                except ValueError:
                    refusals += 1
                else:
                    raise ValueError("Python admitted negative zero")
                bad.write_text(text)
                proc = subprocess.run([str(a.native_replay.resolve()), str(bad), str(trace), "0"],
                                      capture_output=True, text=True, timeout=80)
                assert proc.returncode and not proc.stdout
                refusals += 1
    print(f"P9_WRITER_REFERENCE_PASS format={a.format} depths={len(DEPTHS)} native_cases={native_cases} refusals={refusals}", flush=True)


if __name__ == "__main__":
    main()
