#!/usr/bin/env python3
"""Original shared writer's byte identity and independent reference checks."""
import argparse
from pathlib import Path
import paper9_native_receipt_to_agda as A
from paper9_host_acceptance import ROOT, DEPTHS


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("work", type=Path)
    p.add_argument("format", choices=("expanded", "factorized"))
    a = p.parse_args()
    root = a.work
    expected = {f"{d}.{ext}" for d in DEPTHS for ext in ("receipt", "trace")}
    for folder in (root,) if a.format == "expanded" else (root, root / "factorized"):
        assert {p.name for p in folder.iterdir() if p.suffix in (".receipt", ".trace")} == expected
    assert (root / "16.receipt").read_bytes() == (ROOT / "Docs/support/reference/Paper9NativeBatch16.receipt").read_bytes()
    for d in DEPTHS:
        original = root / f"{d}.receipt"
        trace = original.with_suffix(".trace")
        doc = A.parse_native(original.read_text(), trace)
        assert doc["digits"] == d
        A.prefixes(doc, sorted({0, min(16, d), d}))
        if a.format == "factorized":
            compact = root / "factorized" / original.name
            ct = compact.with_suffix(".trace")
            assert trace.read_bytes() == ct.read_bytes()
            assert A.expand_factorized(compact.read_text(), ct) == original.read_text()
            assert A.parse_native(compact.read_text(), ct) == doc
    print(f"P9_WRITER_REFERENCE_PASS format={a.format} depths={len(DEPTHS)}", flush=True)


if __name__ == "__main__":
    main()
