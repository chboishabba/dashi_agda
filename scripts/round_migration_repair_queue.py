#!/usr/bin/env python3
"""Normalize structural preflight diagnostics into an executable repair queue.

The structural Agda index can identify repeated dependent-projection and field
failures, but a ``likely`` suggestion without exact edits is not safe to apply
mechanically.  This report deduplicates those suggestions, while preserving
every source location and leaving exact machine-safe edits available to the
checkpointed preflight applier.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
from datetime import datetime, timezone
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any


def _diagnostics(preflight: dict[str, Any]) -> list[dict[str, Any]]:
    result = []
    for report in preflight.get("reports", []):
        for check in report.get("checks", []):
            diagnostic = check.get("diagnostic")
            if not diagnostic:
                continue
            result.append({
                "target": report.get("target"),
                "status": report.get("status"),
                "diagnostic": diagnostic,
            })
    return result


def _fingerprint(diagnostic: dict[str, Any]) -> tuple[str, str, str, str]:
    return (
        str(diagnostic.get("root_cause", "unknown")),
        str(diagnostic.get("found", "")),
        str(diagnostic.get("expected", "")),
        str(diagnostic.get("hint", "")),
    )


def _generated_candidate(diagnostic: dict[str, Any], observed_line: str | None) -> dict[str, Any] | None:
    """Generate only a locally determined edit; do not apply it here."""
    if not observed_line or diagnostic.get("root_cause") != "implicit-projection-receiver":
        return None
    message = str(diagnostic.get("message", ""))
    if "equation171DefinesTOperationMass" in message and "source" in message:
        pattern = "Eq171.equation171DefinesTOperationMass _"
        if pattern in observed_line:
            return {
                "rule": "fill-equation171-source-receiver",
                "replacement": "Eq171.equation171DefinesTOperationMass source",
                "before_line": observed_line,
                "after_line": observed_line.replace(
                    pattern, "Eq171.equation171DefinesTOperationMass source", 1
                ),
                "requires_kernel_check": True,
            }
    return None


def build_queue(preflight: dict[str, Any], repo_root: Path | None = None) -> dict[str, Any]:
    rows = []
    groups: dict[tuple[str, str, str, str], dict[str, Any]] = {}
    applicability = Counter()
    root_causes = Counter()
    for item in _diagnostics(preflight):
        diagnostic = item["diagnostic"]
        fixes = diagnostic.get("fixes", [])
        machine_safe = [
            fix for fix in fixes
            if fix.get("applicability") == "machine_safe" and fix.get("edits")
        ]
        location = {
            "valid": True,
            "reason": "not-checked",
        }
        if repo_root is not None:
            source = repo_root / str(item["target"])
            line_number = diagnostic.get("line")
            if not source.is_file():
                location = {"valid": False, "reason": "missing-source"}
            else:
                lines = source.read_text(encoding="utf-8").splitlines()
                if not isinstance(line_number, int) or not (1 <= line_number <= len(lines)):
                    location = {
                        "valid": False,
                        "reason": "line-out-of-range",
                        "line_count": len(lines),
                    }
                elif diagnostic.get("found") and str(diagnostic["found"]) not in lines[line_number - 1]:
                    location = {
                        "valid": False,
                        "reason": "found-text-not-on-reported-line",
                        "observed_line": lines[line_number - 1],
                    }
                elif (
                    diagnostic.get("found")
                    and str(diagnostic.get("found")) != "_"
                    and re.search(
                        rf"[{{(][^}})]*\b{re.escape(str(diagnostic['found']))}\b[^}})]*[}})]",
                        lines[line_number - 1],
                    )
                ):
                    location = {
                        "valid": False,
                        "reason": "shadowed-binder",
                        "observed_line": lines[line_number - 1],
                    }
                elif (
                    (message_match := re.match(
                        r"\s*([A-Za-z][A-Za-z0-9_']*(?:\.[A-Za-z][A-Za-z0-9_']*)*)\s+uses\b",
                        str(diagnostic.get("message", "")),
                    ))
                    and message_match.group(1) not in lines[line_number - 1]
                ):
                    location = {
                        "valid": False,
                        "reason": "diagnostic-symbol-not-on-reported-line",
                        "diagnostic_symbol": message_match.group(1),
                        "observed_line": lines[line_number - 1],
                    }
                else:
                    location = {
                        "valid": True,
                        "reason": "source-location-matches",
                        "observed_line": lines[line_number - 1],
                    }
        stale = not location["valid"]
        observed_line = location.get("observed_line")
        generated_candidate = (
            _generated_candidate(diagnostic, observed_line)
            if not stale else None
        )
        exact = bool(machine_safe) and not stale
        action = (
            "discard-stale-index-diagnostic" if stale
            else ("apply-machine-safe" if exact else (
                "generated-edit-awaiting-kernel-check"
                if generated_candidate else "semantic-review"
            ))
        )
        root_cause = diagnostic.get("root_cause", "unknown")
        root_causes[root_cause] += 1
        if fixes:
            for fix in fixes:
                applicability[fix.get("applicability", "unknown")] += 1
        row = {
            "target": item["target"],
            "status": item["status"],
            "diagnostic_id": diagnostic.get("id"),
            "root_cause": root_cause,
            "line": diagnostic.get("line"),
            "column": diagnostic.get("column"),
            "found": diagnostic.get("found"),
            "expected": diagnostic.get("expected"),
            "message": diagnostic.get("message"),
            "hint": diagnostic.get("hint"),
            "action": action,
            "machine_safe_fix_count": len(machine_safe),
            "fixes": fixes,
            "location_validation": location,
            "generated_candidate": generated_candidate,
        }
        if repo_root is not None:
            source = repo_root / str(item["target"])
            row["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest() if source.is_file() else None
        rows.append(row)
        key = _fingerprint(diagnostic)
        group = groups.setdefault(key, {
            "root_cause": root_cause,
            "found": diagnostic.get("found"),
            "expected": diagnostic.get("expected"),
            "hint": diagnostic.get("hint"),
            "message": diagnostic.get("message"),
            "action": action,
            "stale_index_occurrences": 0,
            "occurrences": [],
        })
        if stale:
            group["stale_index_occurrences"] += 1
        group["occurrences"].append({
            "target": item["target"],
            "line": diagnostic.get("line"),
            "column": diagnostic.get("column"),
            "diagnostic_id": diagnostic.get("id"),
        })

    generated_count = sum(bool(row.get("generated_candidate")) for row in rows)
    exact_count = sum(row["action"] == "apply-machine-safe" for row in rows)
    stale_count = sum(row["action"] == "discard-stale-index-diagnostic" for row in rows)
    return {
        "schema_version": 1,
        "purpose": "deduplicated migration repair queue from structural preflight",
        "preflight_target_count": preflight.get("target_count", 0),
        "diagnostic_count": len(rows),
        "automatable_exact_edit_count": exact_count,
        "generated_candidate_count": generated_count,
        "semantic_review_count": len(rows) - exact_count - stale_count - generated_count,
        "stale_index_diagnostic_count": stale_count,
        "root_cause_counts": dict(sorted(root_causes.items())),
        "fix_applicability_counts": dict(sorted(applicability.items())),
        "groups": sorted(
            groups.values(),
            key=lambda group: (group["root_cause"], str(group.get("found")), str(group.get("expected"))),
        ),
        "rows": rows,
        "policy": {
            "exact_machine_safe_edits_may_be_applied_with_checkpoints": True,
            "likely_suggestions_without_edits_are_not_auto_applied": True,
            "semantic_review_is_not_a_missing_migration_mapping": True,
            "deletion_authorized": False,
        },
    }


def apply_generated_candidates(repo_root: Path, report: dict[str, Any], checkpoint_dir: Path) -> list[dict[str, Any]]:
    """Apply only exact generated line replacements with hash/checkpoint guards."""
    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    results = []
    for row in report.get("rows", []):
        candidate = row.get("generated_candidate")
        if row.get("action") != "generated-edit-awaiting-kernel-check" or not candidate:
            continue
        source = repo_root / str(row["target"])
        if not source.is_file():
            results.append({"target": row["target"], "status": "missing-source"})
            continue
        current_hash = hashlib.sha256(source.read_bytes()).hexdigest()
        if row.get("source_sha256") != current_hash:
            results.append({"target": row["target"], "status": "stale-source-skipped", "current_sha256": current_hash})
            continue
        lines = source.read_text(encoding="utf-8").splitlines(keepends=True)
        line_number = row.get("line")
        if not isinstance(line_number, int) or not (1 <= line_number <= len(lines)):
            results.append({"target": row["target"], "status": "line-out-of-range"})
            continue
        newline = "\n" if lines[line_number - 1].endswith("\n") else ""
        actual = lines[line_number - 1].rstrip("\n")
        if actual != candidate["before_line"]:
            results.append({"target": row["target"], "status": "line-mismatch"})
            continue
        checkpoint = checkpoint_dir / f"{source.name}.{current_hash[:16]}.bak"
        if not checkpoint.exists():
            shutil.copy2(source, checkpoint)
        lines[line_number - 1] = candidate["after_line"] + newline
        source.write_text("".join(lines), encoding="utf-8")
        results.append({
            "target": row["target"],
            "status": "applied",
            "rule": candidate["rule"],
            "checkpoint": str(checkpoint),
            "before_sha256": current_hash,
            "after_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "applied_at": datetime.now(timezone.utc).isoformat(),
            "requires_kernel_check": True,
        })
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=Path(".dashi/round-stranded/ym-preflight-repairs.json"))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-migration-repair-queue.json"))
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--apply-generated-candidates", action="store_true")
    parser.add_argument("--checkpoint-dir", type=Path, default=Path(".dashi/round-stranded/repair-checkpoints"))
    args = parser.parse_args()
    report = build_queue(json.loads(args.input.read_text(encoding="utf-8")), args.repo_root.resolve())
    if args.apply_generated_candidates:
        report["applied_generated_candidates"] = apply_generated_candidates(
            args.repo_root.resolve(), report,
            args.checkpoint_dir if args.checkpoint_dir.is_absolute() else args.repo_root / args.checkpoint_dir,
        )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "diagnostic_count": report["diagnostic_count"],
        "group_count": len(report["groups"]),
        "automatable_exact_edit_count": report["automatable_exact_edit_count"],
        "semantic_review_count": report["semantic_review_count"],
        "stale_index_diagnostic_count": report["stale_index_diagnostic_count"],
        "output": str(args.output),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
