#!/usr/bin/env python3
"""Normalize a sanctioned Agda log into a migration receipt."""

from __future__ import annotations

import argparse
import hashlib
import json
from datetime import datetime, timezone
from pathlib import Path

try:
    from scripts.round_context_probe import classify_agda_failure
except ModuleNotFoundError:  # direct execution from the scripts directory
    from round_context_probe import classify_agda_failure


def build_receipt(log: Path, target: str, worker: str | None = None,
                  source: Path | None = None) -> dict:
    text = log.read_text(encoding="utf-8", errors="replace")
    failure_class, diagnostic = classify_agda_failure(text)
    if failure_class == "none":
        classification = "clean"
        migration_action = "verification-passed"
    elif failure_class == "unsafe-import-boundary":
        classification = "external-proof-cone"
        migration_action = "retain-repair-and-adjudicate-boundary"
    elif failure_class in {"parse-error", "termination"}:
        classification = "mechanical-or-structural-repair"
        migration_action = "queue-repair-and-rerun"
    else:
        classification = "proof-cone-review"
        migration_action = "queue-semantic-review"
    return {
        "schema_version": 1,
        "purpose": "normalized sanctioned Agda migration receipt",
        "target": target,
        "worker": worker,
        "log": str(log),
        "log_sha256": hashlib.sha256(log.read_bytes()).hexdigest(),
        "failure_class": failure_class,
        "classification": classification,
        "migration_action": migration_action,
        "first_diagnostic": diagnostic,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest() if source and source.is_file() else None,
        "checked_at": datetime.now(timezone.utc).isoformat(),
        "agda_invoked": True,
        "deletion_authorized": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", type=Path, required=True)
    parser.add_argument("--target", required=True)
    parser.add_argument("--worker")
    parser.add_argument("--source", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    receipt = build_receipt(args.log, args.target, args.worker, args.source)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "target": receipt["target"],
        "failure_class": receipt["failure_class"],
        "classification": receipt["classification"],
        "output": str(args.output),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
