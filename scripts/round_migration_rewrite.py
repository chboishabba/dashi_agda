#!/usr/bin/env python3
"""Generate/apply fail-closed canonical import rewrites.

Only explicit imports whose complete imported-name set maps to one canonical
module are eligible.  Open imports, partial mappings, aliases, mixed targets,
and contextual imports remain review/probe work.  Applying a rewrite creates a
checkpoint and marks the source for a sanctioned Agda check; this tool never
invokes Agda or authorizes deletion.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

def _hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_rewrite_plan(repo_root: Path, plan: dict) -> dict:
    candidates = []
    queued = []
    deferred = Counter()
    for row in plan.get("rows", []):
        if row.get("status") != "rewrite-ready":
            deferred[row.get("status", "unknown")] += 1
            continue
        imported = row.get("imported_names")
        mapped = row.get("mapped_declarations", {})
        reason = None
        target_modules = set()
        if not imported:
            reason = "open-or-unrestricted-import"
        elif set(imported) != set(mapped):
            reason = "partial-declaration-mapping"
        else:
            for target in mapped.values():
                target_modules.add(str(target).split("::", 1)[0])
            if len(target_modules) != 1:
                reason = "mixed-canonical-targets"
        source = repo_root / row["consumer_path"]
        if reason:
            queued.append({
                "consumer_path": row["consumer_path"],
                "line": row.get("line"),
                "historical_module": row.get("historical_module"),
                "action": "review-required",
                "reason": reason,
            })
            continue
        if not source.is_file():
            queued.append({
                "consumer_path": row["consumer_path"],
                "line": row.get("line"),
                "action": "missing-source",
            })
            continue
        lines = source.read_text(encoding="utf-8").splitlines(keepends=True)
        line_number = row.get("line")
        if not isinstance(line_number, int) or not (1 <= line_number <= len(lines)):
            queued.append({
                "consumer_path": row["consumer_path"],
                "line": line_number,
                "action": "line-out-of-range",
            })
            continue
        before = lines[line_number - 1]
        historical = str(row["historical_module"])
        target = next(iter(target_modules))
        if historical not in before:
            queued.append({
                "consumer_path": row["consumer_path"],
                "line": line_number,
                "action": "line-mismatch",
            })
            continue
        after = before.replace(historical, target, 1)
        candidates.append({
            "consumer_path": row["consumer_path"],
            "line": line_number,
            "historical_module": historical,
            "canonical_module": target,
            "before_line": before.rstrip("\n"),
            "after_line": after.rstrip("\n"),
            "source_sha256": _hash(source),
            "action": "rewrite-ready",
            "requires_kernel_check": True,
        })
    return {
        "schema_version": 1,
        "purpose": "fail-closed canonical import rewrite plan",
        "candidate_count": len(candidates),
        "review_queue_count": len(queued),
        "deferred_row_count": sum(deferred.values()),
        "deferred_status_counts": dict(sorted(deferred.items())),
        "candidates": candidates,
        "review_queue": queued,
        "agda_invoked": False,
        "deletion_authorized": False,
    }


def apply_rewrites(repo_root: Path, report: dict, checkpoint_dir: Path) -> list[dict]:
    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    results = []
    by_file = {}
    for candidate in report.get("candidates", []):
        by_file.setdefault(candidate["consumer_path"], []).append(candidate)
    for relative, candidates in sorted(by_file.items()):
        source = repo_root / relative
        if not source.is_file():
            results.append({"consumer_path": relative, "status": "missing-source"})
            continue
        current_hash = _hash(source)
        if any(candidate.get("source_sha256") != current_hash for candidate in candidates):
            results.append({"consumer_path": relative, "status": "stale-source-skipped"})
            continue
        lines = source.read_text(encoding="utf-8").splitlines(keepends=True)
        edits = {}
        invalid = False
        for candidate in candidates:
            line = candidate["line"]
            if line in edits or not (1 <= line <= len(lines)):
                invalid = True
                break
            if lines[line - 1].rstrip("\n") != candidate["before_line"]:
                invalid = True
                break
            edits[line] = candidate["after_line"] + ("\n" if lines[line - 1].endswith("\n") else "")
        if invalid:
            results.append({"consumer_path": relative, "status": "line-revalidation-failed"})
            continue
        checkpoint = checkpoint_dir / f"{source.name}.{current_hash[:16]}.bak"
        if not checkpoint.exists():
            shutil.copy2(source, checkpoint)
        for line, replacement in edits.items():
            lines[line - 1] = replacement
        source.write_text("".join(lines), encoding="utf-8")
        results.append({
            "consumer_path": relative,
            "status": "applied",
            "rewritten_line_count": len(edits),
            "checkpoint": str(checkpoint),
            "before_sha256": current_hash,
            "after_sha256": _hash(source),
            "requires_kernel_check": True,
            "applied_at": datetime.now(timezone.utc).isoformat(),
        })
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--plan", type=Path, default=Path(".dashi/round-stranded/ym-migration-plan.json"))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-migration-rewrite-plan.json"))
    parser.add_argument("--apply", action="store_true")
    parser.add_argument("--checkpoint-dir", type=Path, default=Path(".dashi/round-stranded/rewrite-checkpoints"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    report = build_rewrite_plan(root, json.loads((root / args.plan).read_text(encoding="utf-8")))
    if args.apply:
        checkpoint = args.checkpoint_dir if args.checkpoint_dir.is_absolute() else root / args.checkpoint_dir
        report["applied"] = apply_rewrites(root, report, checkpoint)
    output = args.output if args.output.is_absolute() else root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "candidate_count": report["candidate_count"],
        "review_queue_count": report["review_queue_count"],
        "applied_count": sum(item.get("status") == "applied" for item in report.get("applied", [])),
        "output": str(output),
        "deletion_authorized": False,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
