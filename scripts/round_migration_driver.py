#!/usr/bin/env python3
"""Run the mechanical historical-R migration lifecycle.

This is the orchestration surface for discovery, classification, exact probe
receipt application, and report regeneration.  It never chooses theorem
recipients, invokes Agda, or deletes historical files.  Agda checks belong in
``round_context_probe.py`` (or the sanctioned external worker), whose exact
``probe-pass`` receipts are the only source edits this driver will apply.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from pathlib import Path


def _run(root: Path, args: list[str]) -> None:
    subprocess.run([sys.executable, *args], cwd=root, check=True)


def refresh(root: Path) -> None:
    base = root / ".dashi/round-stranded"
    _run(root, [
        "scripts/round_consolidation_ledger.py",
        "--repo-root", ".",
        "--json-output", str(base / "ym-consolidation-ledger.json"),
        "--markdown-output", str(base / "ym-consolidation-ledger.md"),
    ])
    _run(root, [
        "scripts/round_migration_plan.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--json-output", str(base / "ym-migration-plan.json"),
    ])
    _run(root, [
        "scripts/round_migration_reconcile.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--plan", str(base / "ym-migration-plan.json"),
        "--output", str(base / "ym-migration-reconciliation.json"),
    ])
    _run(root, [
        "scripts/round_migration_owner_rank.py",
        "--repo-root", ".",
    ])
    _run(root, ["scripts/round_migration_roadmap.py", "--repo-root", "."])


def apply_probe_receipts(root: Path, probe_path: Path, checkpoint: Path) -> list[dict]:
    """Apply only exact passing batches, using the existing hash guard."""
    from scripts.round_context_probe import apply_probed_batches

    probe = json.loads(probe_path.read_text(encoding="utf-8"))
    applied = apply_probed_batches(root, probe, checkpoint)
    probe["applied_batches"] = applied
    probe["deletion_authorized"] = False
    probe_path.write_text(json.dumps(probe, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return applied


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--apply-probe-receipts", type=Path, default=None,
                        help="apply exact probe-pass batches from this JSON before refreshing reports")
    parser.add_argument("--checkpoint-dir", type=Path,
                        default=Path(".dashi/round-stranded/probe-checkpoints"))
    parser.add_argument("--preflight", action="store_true",
                        help="run structural preflight over migration consumers after refresh")
    parser.add_argument("--preflight-max-targets", type=int, default=0)
    parser.add_argument("--apply-machine-safe", action="store_true",
                        help="apply only preflight fixes classified machine_safe")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    applied = []
    if args.apply_probe_receipts:
        probe = args.apply_probe_receipts
        if not probe.is_absolute():
            probe = root / probe
        if not probe.is_file():
            parser.error(f"probe receipt file does not exist: {probe}")
        checkpoint = args.checkpoint_dir
        if not checkpoint.is_absolute():
            checkpoint = root / checkpoint
        applied = apply_probe_receipts(root, probe, checkpoint)
    refresh(root)
    if args.preflight:
        command = [
            "scripts/round_migration_preflight.py",
            "--repo-root", ".",
            "--output", ".dashi/round-stranded/ym-preflight-repairs.json",
        ]
        if args.preflight_max_targets:
            command.extend(["--max-targets", str(args.preflight_max_targets)])
        if args.apply_machine_safe:
            command.append("--apply-machine-safe")
        _run(root, command)
        if args.apply_machine_safe:
            refresh(root)
    print(json.dumps({
        "applied_batch_results": applied,
        "applied_count": sum(item.get("status") == "applied" for item in applied),
        "refresh_complete": True,
        "agda_invoked": False,
        "deletion_authorized": False,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
