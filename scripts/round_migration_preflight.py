#!/usr/bin/env python3
"""Run the repository's structural Agda preflight over migration consumers.

This uses ``.venv/bin/dashi-agda`` rather than invoking Agda.  It can apply
only fixes marked ``machine_safe`` by the preflight checker, with a checkpoint
before every edit and a recheck afterward.  Likely/speculative fixes remain in
the JSON queue for explicit review or kernel validation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
from datetime import datetime, timezone
from pathlib import Path


def _hash(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _run(binary: Path, root: Path, target: str, timeout_seconds: float) -> dict:
    command = [str(binary), "next-error", target, "--root", str(root), "--require-fix", "--json"]
    try:
        result = subprocess.run(
            command, cwd=root, capture_output=True, text=True, check=False,
            timeout=timeout_seconds,
        )
    except subprocess.TimeoutExpired as exc:
        return {
            "status": "preflight-timeout",
            "timeout_seconds": timeout_seconds,
            "stdout": exc.stdout or "",
            "stderr": exc.stderr or "",
            "returncode": None,
        }
    try:
        payload = json.loads(result.stdout)
    except json.JSONDecodeError:
        payload = {"status": "runner-error", "stdout": result.stdout, "stderr": result.stderr}
    payload["returncode"] = result.returncode
    return payload


def _targets(root: Path, plan: dict) -> list[str]:
    return sorted({row["consumer_path"] for row in plan.get("rows", []) if row.get("consumer_path")})


def run(root: Path, plan: dict, binary: Path, checkpoint_dir: Path,
        apply_machine_safe: bool, max_targets: int = 0,
        max_fixes_per_target: int = 8, timeout_seconds: float = 30.0) -> dict:
    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    targets = _targets(root, plan)
    if max_targets:
        targets = targets[:max_targets]
    reports = []
    for target in targets:
        path = root / target
        target_report = {"target": target, "fixes": [], "checks": []}
        if not path.is_file():
            target_report["status"] = "missing-source"
            reports.append(target_report)
            continue
        for _ in range(max_fixes_per_target + 1):
            payload = _run(binary, root, target, timeout_seconds)
            target_report["checks"].append(payload)
            if payload.get("status") == "preflight-timeout":
                target_report["status"] = "preflight-timeout"
                break
            diagnostic = payload.get("diagnostic")
            if not diagnostic:
                target_report["status"] = payload.get("status", "clean")
                break
            fixes = diagnostic.get("fixes", [])
            safe = [
                (index, fix) for index, fix in enumerate(fixes)
                if fix.get("applicability") == "machine_safe" and fix.get("edits")
            ]
            if not apply_machine_safe or not safe:
                target_report["status"] = "fix-queued"
                break
            index, fix = safe[0]
            before = _hash(path)
            checkpoint = checkpoint_dir / f"{path.name}.{before[:16]}.bak"
            if not checkpoint.exists():
                shutil.copy2(path, checkpoint)
            command = [
                str(binary), "apply-fix", target, diagnostic["diagnostic_id"],
                "--fix", str(index), "--root", str(root), "--json",
            ]
            try:
                applied = subprocess.run(
                    command, cwd=root, capture_output=True, text=True, check=False,
                    timeout=timeout_seconds,
                )
            except subprocess.TimeoutExpired as exc:
                target_report["status"] = "preflight-apply-timeout"
                target_report["checks"].append({
                    "status": "preflight-apply-timeout",
                    "timeout_seconds": timeout_seconds,
                    "stdout": exc.stdout or "",
                    "stderr": exc.stderr or "",
                })
                break
            try:
                applied_payload = json.loads(applied.stdout)
            except json.JSONDecodeError:
                applied_payload = {"status": "runner-error", "stdout": applied.stdout, "stderr": applied.stderr}
            target_report["fixes"].append({
                "diagnostic_id": diagnostic["diagnostic_id"],
                "fix_index": index,
                "title": fix.get("title"),
                "applicability": fix.get("applicability"),
                "before_sha256": before,
                "checkpoint": str(checkpoint),
                "apply_result": applied_payload,
                "applied_at": datetime.now(timezone.utc).isoformat(),
            })
            if applied.returncode != 0 or not applied_payload.get("resolved", False):
                target_report["status"] = "fix-failed-or-unresolved"
                break
        else:
            target_report["status"] = "fix-budget-exhausted"
        reports.append(target_report)
    return {
        "schema_version": 1,
        "purpose": "structural Agda preflight and checkpointed machine-safe migration repairs",
        "target_count": len(targets),
        "apply_machine_safe": apply_machine_safe,
        "timeout_seconds": timeout_seconds,
        "agda_invoked": False,
        "deletion_authorized": False,
        "reports": reports,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--plan", type=Path, default=Path(".dashi/round-stranded/ym-migration-plan.json"))
    parser.add_argument("--binary", type=Path, default=Path(".venv/bin/dashi-agda"))
    parser.add_argument("--checkpoint-dir", type=Path,
                        default=Path(".dashi/round-stranded/preflight-checkpoints"))
    parser.add_argument("--output", type=Path,
                        default=Path(".dashi/round-stranded/ym-preflight-repairs.json"))
    parser.add_argument("--apply-machine-safe", action="store_true")
    parser.add_argument("--max-targets", type=int, default=0)
    parser.add_argument("--max-fixes-per-target", type=int, default=8)
    parser.add_argument("--timeout-seconds", type=float, default=30.0,
                        help="bound each LSP preflight/checkpoint operation")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    binary = args.binary if args.binary.is_absolute() else root / args.binary
    checkpoint = args.checkpoint_dir if args.checkpoint_dir.is_absolute() else root / args.checkpoint_dir
    plan_path = args.plan if args.plan.is_absolute() else root / args.plan
    report = run(
        root,
        json.loads(plan_path.read_text(encoding="utf-8")),
        binary,
        checkpoint,
        args.apply_machine_safe,
        args.max_targets,
        args.max_fixes_per_target,
        args.timeout_seconds,
    )
    output = args.output if args.output.is_absolute() else root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "target_count": report["target_count"],
        "fixed_count": sum(bool(item["fixes"]) for item in report["reports"]),
        "output": str(output),
        "agda_invoked": False,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
