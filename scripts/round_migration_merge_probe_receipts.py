#!/usr/bin/env python3
"""Merge sanctioned external context-probe receipts into the local ledger.

This records evidence only.  It accepts receipts produced by the sanctioned
``round_context_probe.py`` wrapper, deduplicates by batch key, and never edits
Agda or applies a failed probe.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path


def receipts_from(document: dict) -> list[dict]:
    if isinstance(document.get("receipts"), list):
        return [item for item in document["receipts"] if isinstance(item, dict)]
    receipt = document.get("receipt")
    return [receipt] if isinstance(receipt, dict) else []


def merge(base: dict, documents: list[dict]) -> tuple[dict, list[dict]]:
    current = receipts_from(base)
    by_key = {
        item.get("batch_key") or (
            item.get("consumer"), item.get("source_sha256"),
            tuple(item.get("removed_historical_modules", [])),
        ): item
        for item in current
    }
    added = []
    for document in documents:
        for receipt in receipts_from(document):
            command = str(receipt.get("command", ""))
            if "scripts/run_agda29_parallel_check.sh" not in command:
                raise ValueError("receipt is not from the sanctioned Agda wrapper")
            if receipt.get("status") not in {"probe-pass", "probe-fail", "probe-timeout"}:
                raise ValueError(f"unsupported probe status: {receipt.get('status')}")
            key = receipt.get("batch_key") or (
                receipt.get("consumer"), receipt.get("source_sha256"),
                tuple(receipt.get("removed_historical_modules", [])),
            )
            if key not in by_key:
                by_key[key] = receipt
                added.append(receipt)
    merged = dict(base)
    merged["schema_version"] = max(int(base.get("schema_version", 1)), 2)
    merged["receipts"] = list(by_key.values())
    merged["receipt_count"] = len(merged["receipts"])
    merged["consumer_count"] = len({item.get("consumer") for item in merged["receipts"] if item.get("consumer")})
    merged["deletion_authorized"] = False
    return merged, added


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=Path(".dashi/round-stranded/ym-context-probe.json"))
    parser.add_argument("--receipt", type=Path, action="append", required=True)
    parser.add_argument("--output", type=Path, default=None)
    args = parser.parse_args()
    base = json.loads(args.base.read_text(encoding="utf-8"))
    documents = [json.loads(path.read_text(encoding="utf-8")) for path in args.receipt]
    merged, added = merge(base, documents)
    output = args.output or args.base
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(merged, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"added": len(added), "receipt_count": merged["receipt_count"],
                      "output": str(output), "deletion_authorized": False}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
