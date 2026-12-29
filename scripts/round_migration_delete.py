#!/usr/bin/env python3
"""Apply only ledger-approved historical-module deletion candidates.

The ledger remains the authority for the deletion gate.  This tool adds the
mechanical final step: it verifies the source hash and current importer lists,
then moves approved files into a checkpoint quarantine rather than destroying
them.  A later cleanup may purge that quarantine after review.  Without
``--apply`` it is a read-only plan generator.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
from datetime import datetime, timezone
from pathlib import Path


def source_hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_deletion_plan(repo_root: Path, ledger: dict,
                        verified_modules: set[str] | None = None,
                        include_source_orphans: bool = False,
                        authorize_closed_orphans: bool = False) -> dict:
    candidates = []
    source_orphans = []
    blocked = []
    ledger_modules = {module.get("module") for module in ledger.get("modules", [])}
    for row in ledger.get("modules", []):
        path = repo_root / row.get("path", "")
        source_unreachable = not (
            row.get("nonhistorical_importers")
            or row.get("reverse_cone_nonhistorical_consumers")
            or row.get("reverse_cone_umbrella_consumers")
        )
        if source_unreachable and path.is_file():
            # ``importers`` is the reverse-import edge: modules that directly
            # import this source. It is not this module's dependency list.
            historical_importers = [importer for importer in row.get("importers", [])
                                    if importer in ledger_modules]
            unindexed_importers = [importer for importer in row.get("importers", [])
                                   if importer not in ledger_modules]
            source_orphan = {
                "module": row.get("module"),
                "path": row.get("path"),
                "source_sha256": source_hash(path),
                "ledger_safe_to_delete": bool(row.get("safe_to_delete")),
                "package_ids": row.get("package_ids", []),
                "migration_action": row.get("migration_action"),
                "historical_importers": historical_importers,
                "unindexed_importers": unindexed_importers,
            }
            source_orphans.append(source_orphan)
        if not row.get("safe_to_delete") and not include_source_orphans:
            continue
        if not source_unreachable:
            blocked.append({"module": row.get("module"), "reason": "current-consumer-recheck"})
            continue
        closed_gate_candidate = authorize_closed_orphans and include_source_orphans
        if not closed_gate_candidate and row.get("module") not in (verified_modules or set()):
            blocked.append({"module": row.get("module"), "reason": "missing-clean-verification-receipt"})
            continue
        if not path.is_file():
            blocked.append({"module": row.get("module"), "reason": "missing-source"})
            continue
        candidates.append({
            "module": row["module"],
            "path": row["path"],
            "source_sha256": source_hash(path),
            "migration_action": row.get("migration_action"),
            "authorization_basis": "closed-source-orphan-island" if closed_gate_candidate else "ledger-and-verification-receipt",
        })
    orphan_modules = {item["module"] for item in source_orphans}
    # A deletable island is closed in the reverse direction: every direct
    # importer of every member is also in the island. Dependencies on live
    # canonical modules are harmless; live consumers outside the island are
    # not, and are represented by an importer outside ``orphan_modules``.
    closed_orphans = [
        item for item in source_orphans
        if not item["unindexed_importers"]
        and all(importer in orphan_modules for importer in item["historical_importers"])
    ]
    open_orphans = [item for item in source_orphans if item not in closed_orphans]
    if authorize_closed_orphans:
        closed_modules = {item["module"] for item in closed_orphans}
        retained_candidates = []
        for candidate in candidates:
            if candidate["module"] in closed_modules:
                retained_candidates.append(candidate)
            else:
                blocked.append({
                    "module": candidate["module"],
                    "reason": "open-orphan-island",
                })
        candidates = retained_candidates
    return {
        "schema_version": 1,
        "purpose": "fail-closed historical Round deletion gate and recoverable quarantine plan",
        "candidate_count": len(candidates),
        "source_orphan_count": len(source_orphans),
        "source_orphans": source_orphans,
        "closed_source_orphan_count": len(closed_orphans),
        "closed_source_orphans": closed_orphans,
        "open_source_orphan_count": len(open_orphans),
        "blocked_count": len(blocked),
        "candidates": candidates,
        "blocked": blocked,
        "verified_module_count": len(verified_modules or set()),
        "include_source_orphans": include_source_orphans,
        "authorize_closed_orphans": authorize_closed_orphans,
        "closed_orphan_gate": {
            "eligible": bool(authorize_closed_orphans and include_source_orphans and not open_orphans),
            "requires_no_unindexed_importers": True,
            "requires_no_open_orphan_islands": True,
            "candidate_basis": "current source/reverse-consumer graph, not stale package evidence",
        },
        "applied": [],
        "deletion_authorized": False,
    }


def apply_deletions(repo_root: Path, report: dict, quarantine: Path) -> list[dict]:
    # A ledger may predate a cross-programme import or a concurrent source edit.
    # Check the complete live graph again, then take a reverse-closed subset
    # of hash-current, non-colliding candidates before moving anything.
    try:
        from scripts.round_consolidation_ledger import _build_scoped_index
    except ModuleNotFoundError:
        from round_consolidation_ledger import _build_scoped_index
    index = _build_scoped_index(repo_root, repo_root)
    quarantine.mkdir(parents=True, exist_ok=True)
    results = []
    candidates = report.get("candidates", [])
    eligible = {c["module"] for c in candidates
                if (repo_root / c["path"]).is_file()
                and source_hash(repo_root / c["path"]) == c.get("source_sha256")
                and not (quarantine / c["path"]).exists()}
    while True:
        closed = {m for m in eligible
                  if set(index.reverse_imports.get(m, ())) <= eligible}
        if closed == eligible:
            break
        eligible = closed
    for candidate in candidates:
        if candidate["module"] not in eligible:
            results.append({"module": candidate["module"],
                            "status": "fresh-graph-or-source-gate-skipped"})
            continue
        source = repo_root / candidate["path"]
        if not source.is_file():
            results.append({"module": candidate["module"], "status": "missing-source"})
            continue
        current = source_hash(source)
        if current != candidate.get("source_sha256"):
            results.append({"module": candidate["module"], "status": "stale-source-skipped", "current_sha256": current})
            continue
        destination = quarantine / candidate["path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        if destination.exists():
            results.append({"module": candidate["module"], "status": "quarantine-collision-skipped"})
            continue
        shutil.move(str(source), str(destination))
        results.append({
            "module": candidate["module"],
            "status": "quarantined",
            "source": candidate["path"],
            "quarantine": str(destination),
            "source_sha256": current,
            "applied_at": datetime.now(timezone.utc).isoformat(),
            "rollback": f"move {destination} {source}",
        })
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--ledger", type=Path, default=Path(".dashi/round-stranded/ym-consolidation-ledger.json"))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-migration-deletion-plan.json"))
    parser.add_argument("--apply", action="store_true", help="quarantine all currently eligible files after hash recheck")
    parser.add_argument("--include-source-orphans", action="store_true",
                        help="include current-source-unreachable historical files even when package ledger evidence is stale")
    parser.add_argument("--authorize-closed-orphans", action="store_true",
                        help="authorize closed historical-only orphan islands from the fresh source graph; requires --include-source-orphans")
    parser.add_argument("--quarantine", type=Path, default=Path(".dashi/round-stranded/deletion-quarantine"))
    parser.add_argument("--verification-manifest", type=Path,
                        default=Path(".dashi/round-stranded/ym-deletion-verification.json"),
                        help="JSON manifest listing modules with clean sanctioned verification receipts")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    ledger_path = args.ledger if args.ledger.is_absolute() else root / args.ledger
    verification_path = args.verification_manifest if args.verification_manifest.is_absolute() else root / args.verification_manifest
    verification = json.loads(verification_path.read_text(encoding="utf-8")) if verification_path.is_file() else {}
    verified_modules = set(verification.get("verified_modules", []))
    report = build_deletion_plan(
        root, json.loads(ledger_path.read_text(encoding="utf-8")), verified_modules,
        args.include_source_orphans, args.authorize_closed_orphans,
    )
    if args.apply:
        quarantine = args.quarantine if args.quarantine.is_absolute() else root / args.quarantine
        report["applied"] = apply_deletions(root, report, quarantine)
        report["deletion_authorized"] = all(
            item.get("status") == "quarantined" for item in report["applied"]
        ) if report["applied"] else False
    output = args.output if args.output.is_absolute() else root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "candidate_count": report["candidate_count"],
        "quarantined_count": sum(item.get("status") == "quarantined" for item in report.get("applied", [])),
        "output": str(output),
        "deletion_authorized": report["deletion_authorized"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
