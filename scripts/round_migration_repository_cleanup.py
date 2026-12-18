#!/usr/bin/env python3
"""Run the repository-wide, mechanical historical-R cleanup stages.

This command is a control-plane cleanup, not a mathematical migration engine.
It inventories the complete Agda tree, writes evidence receipts, updates the
default search filter, and optionally quarantines only historical modules whose
entire reverse import cone is historical. Unique proof bodies are never moved,
rewritten, or inferred by this command.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path

try:
    from scripts.agda_import_cone import build_dependency_index
    from scripts.round_consolidation_ledger import is_historical_round_module
    from scripts.round_search_filter import build_report as build_filter_report, update_rgignore
except ModuleNotFoundError:
    from agda_import_cone import build_dependency_index
    from round_consolidation_ledger import is_historical_round_module
    from round_search_filter import build_report as build_filter_report, update_rgignore


def source_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_inventory(root: Path, index=None) -> dict:
    index = index or build_dependency_index(root)
    historical = {
        module for module, record in index.module_to_record.items()
        if is_historical_round_module(module, record.path)
    }
    # Propagate reachability from every nonhistorical module through its
    # imports once. Calling reverse_cone separately for every Round module is
    # quadratic on the full repository and adds no evidence beyond this set.
    live_historical: set[str] = set()
    live_consumers: dict[str, set[str]] = {}
    seen: set[str] = set()
    stack = [module for module in index.module_to_record if module not in historical]
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        seen.add(module)
        for dependency in index.direct_imports.get(module, ()):
            if dependency in historical:
                live_historical.add(dependency)
                live_consumers.setdefault(dependency, set()).add(module)
            if dependency in index.module_to_record and dependency not in seen:
                stack.append(dependency)
    seen: set[tuple[str, str]] = set()
    stack = [(module, module) for module in index.module_to_record if module not in historical]
    while stack:
        module, origin = stack.pop()
        visit = (module, origin)
        if visit in seen:
            continue
        seen.add(visit)
        for dependency in index.direct_imports.get(module, ()):
            if dependency in historical:
                live_historical.add(dependency)
                live_consumers.setdefault(dependency, set()).add(origin)
            if dependency in index.module_to_record:
                stack.append((dependency, origin))
    rows = []
    for module in sorted(historical):
        record = index.module_to_record[module]
        direct_importers = sorted(index.reverse_imports.get(module, ()))
        rows.append({
            "module": module,
            "path": str(record.path.relative_to(root)),
            "sha256": source_hash(record.path),
            "direct_importers": direct_importers,
            "reverse_cone_nonhistorical_consumers": sorted(live_consumers.get(module, set())),
            "closed_historical_island": module not in live_historical,
            "action": "quarantine-closed-historical-island" if module not in live_historical else "retain-live-cone",
        })
    return {
        "schema_version": 1,
        "purpose": "repository-wide historical Round cleanup inventory",
        "inventory": {
            "agda_files": len(index.files),
            "agda_modules": len(index.module_to_record),
            "historical_modules": len(historical),
            "live_historical_modules": len(live_historical),
            "closed_historical_modules": sum(row["closed_historical_island"] for row in rows),
        },
        "policy": {
            "scope": "all Agda modules in repository",
            "recipient_inference": False,
            "unique_proof_extraction": False,
            "quarantine_is_recoverable": True,
            "agda_invoked": False,
        },
        "modules": rows,
    }


def _fresh_closed_candidates(root: Path, candidates: list[dict], quarantine: Path | None = None) -> tuple[set[str], dict]:
    """Recompute the reverse-import gate immediately before any move."""
    index = build_dependency_index(root)
    candidate_modules = {row["module"] for row in candidates}
    eligible: set[str] = set()
    blocked: dict[str, str] = {}
    for row in candidates:
        module = row["module"]
        source = root / row["path"]
        if not source.is_file():
            blocked[module] = "missing-source"
            continue
        if source_hash(source) != row.get("sha256"):
            blocked[module] = "stale-source"
            continue
        if quarantine is not None and (quarantine / row["path"]).exists():
            blocked[module] = "quarantine-collision"
            continue
        importers = set(index.reverse_imports.get(module, ()))
        outside = sorted(importer for importer in importers if importer not in candidate_modules)
        if outside:
            blocked[module] = "fresh-live-importers:" + ",".join(outside[:8])
            continue
        eligible.add(module)
    # A blocked candidate is a retained importer, not an eligible island member.
    while True:
        remove = {module for module in eligible
                  if set(index.reverse_imports.get(module, ())) - eligible}
        if not remove:
            break
        for module in remove:
            blocked[module] = "retained-importer"
        eligible.difference_update(remove)
    return eligible, {"checked_modules": len(candidates), "eligible_modules": len(eligible), "blocked": blocked}


def apply_quarantine(root: Path, inventory: dict, quarantine: Path) -> tuple[list[dict], dict]:
    candidates = [row for row in inventory["modules"] if row["closed_historical_island"]]
    eligible, gate = _fresh_closed_candidates(root, candidates, quarantine)
    quarantine.mkdir(parents=True, exist_ok=True)
    results: list[dict] = []
    moved: list[tuple[Path, Path]] = []
    try:
        for row in candidates:
            module = row["module"]
            if module not in eligible:
                results.append({"module": module, "status": "quarantine-collision-skipped" if gate["blocked"].get(module) == "quarantine-collision" else "fresh-graph-or-source-gate-skipped"})
                continue
            source = root / row["path"]
            destination = quarantine / row["path"]
            if destination.exists():
                results.append({"module": module, "status": "quarantine-collision-skipped"})
                continue
            if not source.is_file() or source_hash(source) != row["sha256"]:
                results.append({"module": module, "status": "stale-source-skipped"})
                continue
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.move(str(source), str(destination))
            moved.append((source, destination))
            results.append({
                "module": module,
                "status": "quarantined",
                "source": row["path"],
                "quarantine": str(destination.relative_to(root)),
                "sha256": row["sha256"],
                "rollback": f"move {destination} {source}",
            })
    except BaseException:
        for source, destination in reversed(moved):
            if destination.exists() and not source.exists():
                source.parent.mkdir(parents=True, exist_ok=True)
                shutil.move(str(destination), str(source))
        raise
    return results, gate


def restore_quarantine(root: Path, results: list[dict]) -> list[dict]:
    restored = []
    for row in reversed(results):
        if row.get("status") != "quarantined":
            continue
        source = root / row["source"]
        quarantine = root / row["quarantine"]
        if source.exists() or not quarantine.exists():
            restored.append({"module": row["module"], "status": "restore-skipped"})
            continue
        source.parent.mkdir(parents=True, exist_ok=True)
        shutil.move(str(quarantine), str(source))
        restored.append({"module": row["module"], "status": "restored"})
    return restored


def run_existing_safe_stages(root: Path) -> dict:
    """Run the already-reviewed YM mechanical stages when their reports exist."""
    required = root / ".dashi/round-stranded/ym-migration-plan.json"
    if not required.is_file():
        return {"status": "skipped", "reason": "no-reviewed-YM-plan"}
    command = [sys.executable, "scripts/round_migration_driver.py", "--auto"]
    completed = subprocess.run(command, cwd=root, capture_output=True, text=True)
    return {
        "status": "completed" if completed.returncode == 0 else "failed",
        "returncode": completed.returncode,
        "stdout_tail": completed.stdout[-2000:],
        "stderr_tail": completed.stderr[-2000:],
    }
def apply_quarantine(root: Path, inventory: dict, quarantine: Path) -> list[dict]:
    quarantine.mkdir(parents=True, exist_ok=True)
    applied = []
    for row in inventory["modules"]:
        if not row["closed_historical_island"]:
            continue
        source = root / row["path"]
        if not source.is_file() or source_hash(source) != row["sha256"]:
            applied.append({"module": row["module"], "status": "stale-source-skipped"})
            continue
        destination = quarantine / row["path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            applied.append({"module": row["module"], "status": "quarantine-collision-skipped"})
            continue
        shutil.move(str(source), str(destination))
        applied.append({
            "module": row["module"],
            "status": "quarantined",
            "source": row["path"],
            "quarantine": str(destination.relative_to(root)),
            "sha256": row["sha256"],
            "rollback": f"move {destination} {source}",
        })
    return applied


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/repository-cleanup-inventory.json"))
    parser.add_argument("--filter-output", type=Path, default=Path(".dashi/round-stranded/round-search-filter.json"))
    parser.add_argument("--quarantine", type=Path, default=Path(".dashi/round-stranded/repository-cleanup-quarantine"))
    parser.add_argument("--apply", action="store_true", help="update .rgignore and quarantine closed historical islands")
    parser.add_argument("--run-existing-stages", action="store_true", help="run existing reviewed mechanical import/rewrite stages before quarantine")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    shared_index = build_dependency_index(root)
    inventory = build_inventory(root, shared_index)
    output = args.output if args.output.is_absolute() else root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(inventory, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    filter_report = build_filter_report(root, shared_index)
    filter_output = args.filter_output if args.filter_output.is_absolute() else root / args.filter_output
    filter_output.parent.mkdir(parents=True, exist_ok=True)
    filter_output.write_text(json.dumps(filter_report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    stage_receipt = {"status": "not-requested"}
    if args.apply:
        update_rgignore(root, filter_report, Path(".rgignore"))
        update_rgignore(root, filter_report, Path(".ignore"))
        if args.run_existing_stages:
            stage_receipt = run_existing_safe_stages(root)
    quarantine_path = args.quarantine if args.quarantine.is_absolute() else root / args.quarantine
    if args.apply and stage_receipt.get("status") != "failed":
        applied, fresh_gate = apply_quarantine(root, inventory, quarantine_path)
    else:
        applied, fresh_gate = [], {"status": "skipped", "reason": "existing-stage-failure"}
    if args.apply:
        update_rgignore(root, filter_report, Path(".rgignore"))
    quarantine_path = args.quarantine if args.quarantine.is_absolute() else root / args.quarantine
    applied = apply_quarantine(root, inventory, quarantine_path) if args.apply else []
    receipt = {
        "schema_version": 1,
        "purpose": "checkpointed repository-wide mechanical cleanup receipt",
        "completed_at": datetime.now(timezone.utc).isoformat(),
        "apply": args.apply,
        "inventory": inventory["inventory"],
        "search_filter": {
            "eligible_patterns": len(filter_report["eligible_patterns"]),
            "updated": args.apply,
        },
        "existing_safe_stages": stage_receipt,
        "quarantine": {
            "attempted": inventory["inventory"]["closed_historical_modules"] if args.apply else 0,
            "applied": sum(item["status"] == "quarantined" for item in applied),
            "results": applied,
            "fresh_reverse_import_gate": fresh_gate,
            "path": str(quarantine_path.relative_to(root)) if quarantine_path.is_relative_to(root) else str(quarantine_path),
        },
        "agda_invoked": False,
        "mathematical_declarations_moved": False,
        "rollback_available": True,
    }
    receipt_path = root / ".dashi/round-stranded/repository-cleanup-receipt.json"
    receipt_path.parent.mkdir(parents=True, exist_ok=True)
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "inventory": inventory["inventory"],
        "filter_patterns": len(filter_report["eligible_patterns"]),
        "quarantined": receipt["quarantine"]["applied"],
        "output": str(output),
        "receipt": str(receipt_path),
        "agda_invoked": False,
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
