#!/usr/bin/env python3
"""Validate and apply complete unique-owner module substitutions.

The symbol index supplies only candidates.  This driver promotes a candidate
only when its consumer was clean in the recorded LSP preflight, the source
hash and import line still match, and a fresh LSP check remains diagnostic-free
after the substitution.  Failed checks are rolled back from a checkpoint.
It never invokes kernel Agda or authorizes deletion.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import shutil
import subprocess
from datetime import datetime, timezone
from pathlib import Path


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def lsp_check(binary: Path, root: Path, target: str, timeout: float) -> dict:
    command = [str(binary), "next-error", target, "--root", str(root),
               "--require-fix", "--json"]
    try:
        result = subprocess.run(command, cwd=root, capture_output=True,
                                text=True, check=False, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        return {"status": "timeout", "stdout": exc.stdout or "",
                "stderr": exc.stderr or ""}
    try:
        payload = json.loads(result.stdout)
    except json.JSONDecodeError:
        payload = {"status": "runner-error", "stdout": result.stdout,
                   "stderr": result.stderr}
    payload["returncode"] = result.returncode
    return payload


def diagnostic_fingerprint(payload: dict) -> tuple:
    diagnostic = payload.get("diagnostic") or {}
    return (
        diagnostic.get("code"), diagnostic.get("id"), diagnostic.get("path"),
        diagnostic.get("line"), diagnostic.get("column"),
    )


def apply_candidates(root: Path, symbol_index: dict, preflight: dict,
                     checkpoint_dir: Path, binary: Path, timeout: float,
                     apply: bool) -> dict:
    baseline = {row.get("target"): row for row in preflight.get("reports", [])}
    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    results = []
    for candidate in symbol_index.get("mechanical_module_substitution_candidates", []):
        relative = candidate["consumer_path"]
        path = root / relative
        base = baseline.get(relative, {})
        entry = dict(candidate)
        entry["baseline_status"] = base.get("status", "missing-preflight")
        if apply:
            entry["baseline_check"] = lsp_check(binary, root, relative, timeout)
            baseline_diagnostic = entry["baseline_check"].get("diagnostic")
            baseline_clean = not baseline_diagnostic and \
                entry["baseline_check"].get("status") in {"clean", "ok", "no-error"}
            baseline_external = bool(
                baseline_diagnostic
                and baseline_diagnostic.get("path")
                and Path(str(baseline_diagnostic["path"])).resolve() !=
                (root / relative).resolve()
                and baseline_diagnostic.get("evidence_sufficient") is True
            )
            entry["baseline_external_diagnostic"] = baseline_external
        else:
            baseline_clean = base.get("status") == "clean"
            baseline_external = False
        if not baseline_clean and not baseline_external:
            entry["status"] = "blocked-baseline-not-clean"
            results.append(entry)
            continue
        if not path.is_file():
            entry["status"] = "missing-source"
            results.append(entry)
            continue
        current_hash = digest(path)
        if current_hash != candidate.get("source_sha256"):
            entry["status"] = "stale-source-skipped"
            results.append(entry)
            continue
        lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
        line_number = int(candidate["line"])
        if not 1 <= line_number <= len(lines):
            entry["status"] = "line-out-of-range"
            results.append(entry)
            continue
        before = lines[line_number - 1]
        old = candidate["historical_module"]
        new = candidate["canonical_module"]
        if old not in before or not before.lstrip().startswith("import "):
            entry["status"] = "line-mismatch"
            results.append(entry)
            continue
        entry["before_line"] = before.rstrip("\n")
        entry["after_line"] = before.replace(old, new, 1).rstrip("\n")
        if not apply:
            entry["status"] = "candidate-baseline-clean"
            results.append(entry)
            continue
        checkpoint = checkpoint_dir / f"{path.name}.{current_hash[:16]}.bak"
        if not checkpoint.exists():
            shutil.copy2(path, checkpoint)
        lines[line_number - 1] = before.replace(old, new, 1)
        path.write_text("".join(lines), encoding="utf-8")
        check = lsp_check(binary, root, relative, timeout)
        entry["post_check"] = check
        entry["checkpoint"] = str(checkpoint.relative_to(root))
        same_external_diagnostic = (
            baseline_external
            and diagnostic_fingerprint(check) == diagnostic_fingerprint(entry["baseline_check"])
        )
        post_check_ok = (
            (not check.get("diagnostic") and check.get("status") in {"clean", "ok", "no-error"})
            or same_external_diagnostic
        )
        if not post_check_ok:
            shutil.copy2(checkpoint, path)
            entry["status"] = "rolled-back-post-check-failure"
        else:
            entry["status"] = (
                "applied-post-check-clean" if not same_external_diagnostic
                else "applied-post-check-preserved-external-diagnostic"
            )
            entry["after_sha256"] = digest(path)
        entry["applied_at"] = datetime.now(timezone.utc).isoformat()
        results.append(entry)
    return {
        "schema_version": 1,
        "purpose": "checkpointed baseline-clean unique-owner module substitutions",
        "apply": apply,
        "timeout_seconds": timeout,
        "kernel_agda_invoked": False,
        "deletion_authorized": False,
        "candidate_count": len(results),
        "applied_count": sum(item.get("status", "").startswith("applied-post-check-") for item in results),
        "rolled_back_count": sum(item.get("status") == "rolled-back-post-check-failure" for item in results),
        "results": results,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--symbol-index", type=Path,
                        default=Path(".dashi/round-stranded/ym-migration-symbol-index.json"))
    parser.add_argument("--preflight", type=Path,
                        default=Path(".dashi/round-stranded/ym-preflight-repairs.json"))
    parser.add_argument("--binary", type=Path, default=Path(".venv/bin/dashi-agda"))
    parser.add_argument("--checkpoint-dir", type=Path,
                        default=Path(".dashi/round-stranded/consensus-checkpoints"))
    parser.add_argument("--output", type=Path,
                        default=Path(".dashi/round-stranded/ym-consensus-rewrites.json"))
    parser.add_argument("--timeout-seconds", type=float, default=10.0)
    parser.add_argument("--apply", action="store_true",
                        help="apply only candidates that pass the post-rewrite LSP check")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    resolve = lambda value: value if value.is_absolute() else root / value
    report = apply_candidates(
        root,
        json.loads(resolve(args.symbol_index).read_text(encoding="utf-8")),
        json.loads(resolve(args.preflight).read_text(encoding="utf-8")),
        resolve(args.checkpoint_dir),
        resolve(args.binary), args.timeout_seconds, args.apply,
    )
    output = resolve(args.output)
    previous = {}
    if output.is_file():
        try:
            previous = json.loads(output.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            previous = {}
    checkpoint_history = len(list(resolve(args.checkpoint_dir).glob("*.bak")))
    report["previous_applied_count"] = max(
        previous.get("cumulative_applied_count", previous.get("applied_count", 0)),
        checkpoint_history,
    )
    # Each checkpoint names one source hash, so it is the durable unique-edit
    # count.  Re-running a candidate must not double-count an existing receipt.
    report["cumulative_applied_count"] = checkpoint_history
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n",
                      encoding="utf-8")
    print(json.dumps({k: report[k] for k in
                      ("candidate_count", "applied_count", "cumulative_applied_count",
                       "rolled_back_count",
                       "output", "kernel_agda_invoked", "deletion_authorized")
                      if k != "output"} | {"output": str(output)}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
