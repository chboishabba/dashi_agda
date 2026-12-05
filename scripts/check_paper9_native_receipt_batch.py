#!/usr/bin/env python3
"""Exercise a locally compiled, source-pinned native certificate adapter.
The caller compiles the original adapter and supplies its executable.
This test checks the offline bridge, not the Agda kernel.
"""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

import paper9_native_receipt_to_agda as bridge


def run(binary, *args):
    return subprocess.check_output([str(binary), *map(str, args)], text=True, timeout=15)


def mutate(text, key, index=0, replacement=None):
    rows = []
    for line in text.splitlines():
        tag, *fields = line.split()
        if tag == key:
            fields[index] = str(int(fields[index])+1) if replacement is None else replacement
        rows.append(" ".join([tag, *fields]))
    return "\n".join(rows)+"\n"


def refused(f):
    try:
        f()
    except ValueError:
        return 1
    raise AssertionError("invalid input admitted")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("binary", type=Path)
    args = ap.parse_args()
    depths = [0, 1, 16, 100, 1024, 4096, 10000]
    replayed = prefix_checks = emitted = rejected = 0
    details = []
    with tempfile.TemporaryDirectory(prefix="paper9-native-batch-") as folder:
        for d in depths:
            file = Path(folder)/"deep.receipt"
            requested = [0, d//2, d, d, 0]
            stdout = run(args.binary.resolve(), "--batch", file, *requested)
            lines = [dict(x.split("=", 1) for x in l.split()[1:])
                     for l in stdout.splitlines() if l.startswith("BATCH ")]
            doc = bridge.parse_native(file.read_text())
            replayed += 1
            rows = bridge.prefixes(doc, requested)
            assert [(r["depth"], r["sha256"]) for r in rows] == [(int(l["digits"]), l["sha"]) for l in lines]
            for row in rows:
                direct = run(args.binary.resolve(), row["depth"])
                assert "sha="+row["sha256"] in direct
                prefix_checks += 1
            if d <= 100:
                source = bridge.agda_batch(doc, rows, "Paper9LocalBatch")
                literal = bridge.agda_literal_batch(doc, rows, "Paper9LocalLiteral")
                assert literal.count("deep : Literal.Cross") == 1
                assert "SourceCarryExact" not in literal and "NormalityGeometryExact" not in literal
                assert source.count("deep : Cylinder.DeepReceipt") == 1
                for j in set(requested):
                    assert source.count(f"floor{j} :") == 1
                    assert literal.count(f"floor{j} :") == 1
                    emitted += 1
            details.append(dict(depth=d, prefix_checks=len(rows)))
            if d == 100:
                text = file.read_text()
                for key in ("digits", "cutoff", "root_bits", "floor"):
                    rejected += refused(lambda: bridge.parse_native(mutate(text, key)))
                for key, width in (("prefix", 3), ("next_prefix", 3), ("sqrt", 2), ("low", 2), ("high", 2)):
                    for i in range(width):
                        rejected += refused(lambda: bridge.parse_native(mutate(text, key, i)))
                for bad in (text+"extra 1\n", text+"digits 100\n", text.replace("digits 100\n", ""),
                            mutate(text, "formal_status", replacement="accepted"),
                            mutate(text, "sha", replacement="0"*64),
                            mutate(text, "floor", replacement="1.0")):
                    rejected += refused(lambda: bridge.parse_native(bad))
                for j in (-1, d+1):
                    rejected += refused(lambda: bridge.prefixes(doc, [j]))
    print(json.dumps(dict(native_receipts=replayed, direct_prefix_checks=prefix_checks,
                          generated_floor_bodies=emitted, negative_controls=rejected,
                          depths=details, kernel_checked=False)))


if __name__ == "__main__":
    main()
