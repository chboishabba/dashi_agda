#!/usr/bin/env python3
"""Probe whether selected historical imports are needed by Agda elaboration.

The probe is isolated in a disposable source copy.  It removes only the
selected import lines, invokes the repository-sanctioned Agda checker, and
records the result.  A passing probe is evidence for that exact consumer
variant only; it is not a declaration mapping or deletion authorization.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import signal
import subprocess
import tarfile
import tempfile
from datetime import datetime, timezone
from collections import defaultdict
from pathlib import Path


AGDA_FAILURE_PATTERNS = (
    ("parse-error", "[ParseError]"),
    ("unsafe-import-boundary", "[CoInfectiveImport]"),
    ("unequal-terms", "Unequal terms"),
    ("unsolved-metas", "[UnsolvedMetaVariables]"),
    ("termination", "Termination checking failed"),
)
SPLITTABLE_FAILURE_CLASSES = {"unequal-terms", "unsolved-metas", "termination"}


def _text(value: str | bytes | None) -> str:
    """Normalize subprocess output across Python versions and timeout paths."""
    if value is None:
        return ""
    if isinstance(value, bytes):
        return value.decode("utf-8", errors="replace")
    return value


def classify_agda_failure(output: str) -> tuple[str, str | None]:
    """Return a stable failure class and the first useful diagnostic line."""
    for failure_class, marker in AGDA_FAILURE_PATTERNS:
        if marker not in output:
            continue
        lines = output.splitlines()
        for index, line in enumerate(lines):
            if marker in line:
                context = " ".join(part.strip() for part in lines[index:index + 2] if part.strip())
                return failure_class, context[:1000]
        return failure_class, marker
    return ("none", None)


def prepare_probe_root(repo_root: Path) -> tuple[tempfile.TemporaryDirectory, Path]:
    """Create one disposable source copy for all variants of one consumer."""
    temp = tempfile.TemporaryDirectory(prefix="dashi-round-probe-")
    probe_root = Path(temp.name) / "repo"
    probe_root.mkdir(parents=True)
    archive = Path(temp.name) / "repo.tar"
    with archive.open("wb") as handle:
        subprocess.run(["git", "archive", "HEAD"], cwd=repo_root,
                       check=True, stdout=handle)
    with tarfile.open(archive) as handle:
        # Python 3.14 warns unless extraction is explicitly restricted.  The
        # archive is produced from this repository, but keeping the safe
        # extraction mode makes the disposable probe robust on Colab images.
        try:
            handle.extractall(probe_root, filter="data")
        except TypeError:  # Python < 3.12 compatibility
            handle.extractall(probe_root)
    subprocess.run([
        "rsync", "-a", "--include=*/", "--include=*.agda",
        "--include=*.lagda", "--exclude=*", f"{repo_root}/", f"{probe_root}/",
    ], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    diff = subprocess.run(
        ["git", "diff", "--", "*.agda"], cwd=repo_root, check=True,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
    ).stdout
    if diff:
        applied = subprocess.run(["git", "apply", "-"], cwd=probe_root,
                                 input=diff, capture_output=True, text=True)
        if applied.returncode != 0:
            already_present = subprocess.run(
                ["git", "apply", "--reverse", "--check", "-"],
                cwd=probe_root, input=diff, capture_output=True, text=True,
            )
            if already_present.returncode != 0:
                raise subprocess.CalledProcessError(
                    applied.returncode, applied.args,
                    output=applied.stdout, stderr=applied.stderr,
                )
    return temp, probe_root


def run_probe(repo_root: Path, audit: dict, consumer: str, selected_rows: list[dict] | None = None,
              timeout: int = 900, rss_limit: int = 8192,
              prepared_root: Path | None = None) -> dict:
    audit_rows = [row for row in audit["rows"] if row["consumer"] == consumer]
    rows = audit_rows if selected_rows is None else selected_rows
    anchor_rows = rows or audit_rows
    if not anchor_rows:
        raise ValueError(f"no context-audit rows for consumer: {consumer}")
    consumer_path = repo_root / anchor_rows[0]["consumer_path"]
    source_sha256 = hashlib.sha256(consumer_path.read_bytes()).hexdigest()
    remove_lines = {row["historical_module"]: row["line"] for row in rows}

    temporary = None
    if prepared_root is None:
        temporary, probe_root = prepare_probe_root(repo_root)
    else:
        probe_root = prepared_root
    try:
        target = probe_root / anchor_rows[0]["consumer_path"]
        lines = target.read_text(encoding="utf-8").splitlines(keepends=True)
        removed = []
        for number, line in enumerate(lines, 1):
            matched = next((module for module, line_number in remove_lines.items()
                            if number == line_number and module in line), None)
            if matched:
                removed.append(matched)
            else:
                removed.append(None)
        original_text = "".join(lines)
        target.write_text("".join(line for line, marker in zip(lines, removed) if marker is None), encoding="utf-8")

        command = [
            "scripts/run_agda29_parallel_check.sh",
            rows[0]["consumer_path"],
        ]
        process = subprocess.Popen(
            command,
            cwd=probe_root,
            env={**os.environ,
                 "DASHI_NO_TMUX": "1",
                 "AGDA_JOBS": "1",
                 "DASHI_AGDA_RSS_LIMIT_MB": str(rss_limit)},
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        try:
            stdout, stderr = process.communicate(timeout=timeout)
            returncode = process.returncode
            status = "probe-pass" if returncode == 0 else "probe-fail"
        except subprocess.TimeoutExpired as exc:
            os.killpg(process.pid, signal.SIGTERM)
            try:
                stdout, stderr = process.communicate(timeout=30)
            except subprocess.TimeoutExpired as cleanup_exc:
                os.killpg(process.pid, signal.SIGKILL)
                stdout, stderr = process.communicate()
                stdout = _text(stdout) + _text(cleanup_exc.stdout)
                stderr = _text(stderr) + _text(cleanup_exc.stderr)
            returncode = 124
            status = "probe-timeout"
            stdout = _text(stdout) + _text(exc.stdout)
            stderr = _text(stderr) + _text(exc.stderr)
        failure_class, first_diagnostic = classify_agda_failure(stdout + stderr)
        if returncode != 0 and failure_class == "none":
            failure_class = "checker-infrastructure-or-unclassified"
            first_diagnostic = (stdout + stderr)[-1000:].strip() or "checker returned nonzero without a recognized diagnostic"
        result = {
            "consumer": consumer,
            "consumer_path": anchor_rows[0]["consumer_path"],
            "removed_historical_modules": [row["historical_module"] for row in rows],
            "removed_imports": [
                {"historical_module": row["historical_module"], "line": row["line"]}
                for row in rows
            ],
            "removed_line_count": len(rows),
            "source_sha256": source_sha256,
            "batch_key": hashlib.sha256(json.dumps(
                [(row["historical_module"], row["line"]) for row in rows],
                sort_keys=True,
            ).encode("utf-8")).hexdigest(),
            "command": f"DASHI_NO_TMUX=1 AGDA_JOBS=1 DASHI_AGDA_RSS_LIMIT_MB={rss_limit} " + " ".join(command),
            "returncode": returncode,
            "status": status,
            "failure_class": failure_class,
            "first_diagnostic": first_diagnostic,
            "authorization": "batch-evidence-only",
            "probe_kind": "baseline" if not rows else "import-removal-batch",
            "output_tail": (stdout + stderr)[-6000:],
        }
        target.write_text(original_text, encoding="utf-8")
        return result
    finally:
        if temporary is not None:
            temporary.cleanup()


def adaptive_probe(repo_root: Path, audit: dict, consumer: str, rows: list[dict],
                   timeout: int, max_probes: int, rss_limit: int,
                   prepared_root: Path | None = None) -> list[dict]:
    """Probe a consumer in batches, splitting failed batches conservatively.

    A passing batch is evidence only for that exact edited variant.  A failed
    batch is recursively split so one hidden elaboration dependency does not
    hide the other candidates.  The result deliberately does not authorize
    individual import removal.
    """
    queue = [rows]
    receipts: list[dict] = []
    temporary = None
    if prepared_root is None:
        temporary, probe_root = prepare_probe_root(repo_root)
    else:
        probe_root = prepared_root
    try:
      while queue and len(receipts) < max_probes:
        batch = queue.pop(0)
        receipt = run_probe(repo_root, audit, consumer, batch, timeout, rss_limit, probe_root)
        receipt["batch_index"] = len(receipts)
        receipts.append(receipt)
        if receipt["status"] == "probe-fail" and len(batch) > 1 and len(receipts) < max_probes:
            failure_class = receipt.get("failure_class")
            if failure_class not in SPLITTABLE_FAILURE_CLASSES:
                baseline = run_probe(
                    repo_root, audit, consumer, selected_rows=[], timeout=timeout,
                    rss_limit=rss_limit, prepared_root=probe_root,
                )
                baseline["batch_index"] = len(receipts)
                receipts.append(baseline)
                if baseline["status"] == "probe-fail":
                    receipts.append({
                        "consumer": consumer,
                        "status": "baseline-failure",
                        "authorization": "none",
                        "failure_class": baseline.get("failure_class"),
                        "first_diagnostic": baseline.get("first_diagnostic"),
                    })
                    continue
                # The untouched consumer passes, so this non-splittable
                # failure was introduced by the batch removal. Isolate it.
            midpoint = len(batch) // 2
            queue.insert(0, batch[midpoint:])
            queue.insert(0, batch[:midpoint])
      if queue:
        receipts.append({
            "consumer": consumer,
            "status": "probe-budget-exhausted",
            "authorization": "none",
            "remaining_batch_count": len(queue),
        })
      return receipts
    finally:
      if temporary is not None:
        temporary.cleanup()


def build_probe_plan(audit: dict) -> dict:
    """Emit deterministic context-probe tasks without invoking Agda."""
    grouped: dict[str, list[dict]] = defaultdict(list)
    for row in audit.get("rows", []):
        grouped[row["consumer"]].append(row)
    tasks = []
    for consumer, rows in sorted(grouped.items()):
        imports = [
            {"historical_module": row["historical_module"], "line": row["line"]}
            for row in sorted(rows, key=lambda item: (item.get("line", 0), item["historical_module"]))
        ]
        batch_key = hashlib.sha256(json.dumps(imports, sort_keys=True).encode("utf-8")).hexdigest()
        tasks.append({
            "task_id": batch_key[:16],
            "consumer": consumer,
            "consumer_path": rows[0]["consumer_path"],
            "import_count": len(imports),
            "imports": imports,
            "command": (
                "DASHI_NO_TMUX=1 AGDA_JOBS=1 "
                f"DASHI_AGDA_RSS_LIMIT_MB=49152 scripts/run_agda29_parallel_check.sh "
                f"{rows[0]['consumer_path']}"
            ),
            "status": "queued",
        })
    return {
        "schema_version": 1,
        "purpose": "deterministic Agda context-probe task plan; no checks or edits performed",
        "consumer_count": len(tasks),
        "import_edge_count": sum(task["import_count"] for task in tasks),
        "tasks": tasks,
        "agda_invoked": False,
        "deletion_authorized": False,
    }


def apply_probed_batches(repo_root: Path, probe: dict, checkpoint_root: Path) -> list[dict]:
    """Apply only exact passing probe batches whose source hash still matches.

    The probe is authoritative only for the exact import lines it removed in
    the disposable copy.  Overlapping or stale receipts are skipped and
    reported rather than guessed around.
    """
    receipts = probe.get("receipts", [])
    if "receipt" in probe:
        receipts = [probe["receipt"]]
    by_consumer: dict[str, list[dict]] = defaultdict(list)
    for receipt in receipts:
        if (
            receipt.get("status") == "probe-pass"
            and receipt.get("authorization") == "batch-evidence-only"
            and receipt.get("source_sha256")
            and receipt.get("removed_imports")
            and receipt.get("consumer_path")
            and "scripts/run_agda29_parallel_check.sh" in receipt.get("command", "")
        ):
            by_consumer[receipt["consumer_path"]].append(receipt)

    checkpoint_root.mkdir(parents=True, exist_ok=True)
    applied = []
    for relative_path, consumer_receipts in sorted(by_consumer.items()):
        path = repo_root / relative_path
        if not path.is_file():
            continue
        current_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        expected = {receipt.get("source_sha256") for receipt in consumer_receipts}
        if len(expected) != 1 or current_hash not in expected:
            applied.append({"consumer_path": relative_path, "status": "stale-source-skipped", "current_sha256": current_hash})
            continue
        removals = {}
        overlap = False
        for receipt in consumer_receipts:
            for item in receipt["removed_imports"]:
                line = item["line"]
                if line in removals and removals[line] != item["historical_module"]:
                    overlap = True
                removals[line] = item["historical_module"]
        if overlap:
            applied.append({"consumer_path": relative_path, "status": "overlapping-batches-skipped"})
            continue
        original = path.read_text(encoding="utf-8").splitlines(keepends=True)
        invalid = [
            line for line, module in removals.items()
            if line < 1 or line > len(original) or module not in original[line - 1]
        ]
        if invalid:
            applied.append({"consumer_path": relative_path, "status": "import-line-mismatch-skipped", "lines": sorted(invalid)})
            continue
        checkpoint = checkpoint_root / (path.name + "." + current_hash[:16] + ".bak")
        if not checkpoint.exists():
            shutil.copy2(path, checkpoint)
        updated = "".join(line for number, line in enumerate(original, 1) if number not in removals)
        path.write_text(updated, encoding="utf-8")
        updated_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        applied.append({
            "consumer_path": relative_path,
            "status": "applied",
            "removed_imports": [
                {"historical_module": module, "line": line}
                for line, module in sorted(removals.items())
            ],
            "before_sha256": current_hash,
            "after_sha256": updated_hash,
            "checkpoint": str(checkpoint),
            "applied_at": datetime.now(timezone.utc).isoformat(),
            "rollback": f"copy {checkpoint} back to {path}",
        })
    return applied


def write_result(output: Path, result: dict) -> None:
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_suffix(output.suffix + ".tmp")
    temporary.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(output)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("consumer", nargs="?", help="consumer module to probe")
    parser.add_argument("--all", action="store_true", help="probe every audited consumer")
    parser.add_argument("--adaptive", action="store_true",
                        help="split failed consumer batches to isolate context dependencies")
    parser.add_argument("--plan-only", action="store_true",
                        help="emit deterministic consumer/import tasks without invoking Agda")
    parser.add_argument("--max-probes", type=int, default=32,
                        help="maximum Agda invocations per consumer in adaptive mode")
    parser.add_argument("--timeout", type=int, default=900)
    parser.add_argument("--rss-limit", type=int, default=8192,
                        help="DASHI_AGDA_RSS_LIMIT_MB passed to the sanctioned wrapper")
    parser.add_argument("--resume", action="store_true",
                        help="resume a prior --all output and skip completed consumers")
    parser.add_argument("--max-consumers", type=int, default=0,
                        help="stop after this many newly processed consumers (0 means all)")
    parser.add_argument("--apply-probed-batches", action="store_true",
                        help="apply exact passing batches from the existing output after source-hash checks")
    parser.add_argument("--checkpoint-dir", type=Path,
                        default=Path(".dashi/round-stranded/probe-checkpoints"))
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--audit", type=Path, default=Path(".dashi/round-stranded/ym-context-audit.json"))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-context-probe.json"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    audit = json.loads((root / args.audit).read_text(encoding="utf-8"))
    if args.all and args.consumer:
        parser.error("pass either a consumer or --all, not both")
    if not args.all and not args.consumer:
        parser.error("a consumer or --all is required")
    if args.plan_only:
        if not args.all:
            parser.error("--plan-only requires --all")
        result = build_probe_plan(audit)
        output = root / args.output
        write_result(output, result)
        print(json.dumps({
            "consumer_count": result["consumer_count"],
            "import_edge_count": result["import_edge_count"],
            "output": str(output),
            "agda_invoked": False,
        }, indent=2))
        return 0
    if args.all:
        grouped: dict[str, list[dict]] = defaultdict(list)
        for row in audit["rows"]:
            grouped[row["consumer"]].append(row)
        output = root / args.output
        prior = {}
        if args.resume and output.is_file():
            existing = json.loads(output.read_text(encoding="utf-8"))
            if existing.get("schema_version") == 2:
                for receipt in existing.get("receipts", []):
                    consumer = receipt.get("consumer")
                    if consumer:
                        prior.setdefault(consumer, []).append(receipt)
        receipts = [receipt for consumer in sorted(prior) for receipt in prior[consumer]]
        processed = 0
        shared_temporary, shared_root = prepare_probe_root(root)
        try:
            for consumer, rows in sorted(grouped.items()):
                existing_receipts = prior.get(consumer, [])
                if existing_receipts and not any(
                    receipt.get("status") == "probe-budget-exhausted"
                    for receipt in existing_receipts
                ):
                    continue
                if args.max_consumers and processed >= args.max_consumers:
                    break
                if existing_receipts:
                    receipts = [receipt for receipt in receipts if receipt.get("consumer") != consumer]
                if args.adaptive:
                    receipts.extend(adaptive_probe(
                        root, audit, consumer, rows, args.timeout, args.max_probes,
                        args.rss_limit, prepared_root=shared_root,
                    ))
                else:
                    receipts.append(run_probe(
                        root, audit, consumer, rows, args.timeout, args.rss_limit,
                        prepared_root=shared_root,
                    ))
                processed += 1
                write_result(output, {
                    "schema_version": 2,
                    "purpose": "Agda context probe receipts; batch evidence never authorizes deletion",
                    "consumer_count": len(grouped),
                    "processed_consumer_count": len({receipt.get("consumer") for receipt in receipts if receipt.get("consumer")}),
                    "receipt_count": len(receipts),
                    "receipts": receipts,
                    "deletion_authorized": False,
                })
        finally:
            shared_temporary.cleanup()
        result = {
            "schema_version": 2,
            "purpose": "Agda context probe receipts; batch evidence never authorizes deletion",
            "consumer_count": len(grouped),
            "receipt_count": len(receipts),
            "receipts": receipts,
            "deletion_authorized": False,
        }
    else:
        rows = [row for row in audit["rows"] if row["consumer"] == args.consumer]
        result = {
            "schema_version": 2,
            "purpose": "Agda context probe receipt; batch evidence never authorizes deletion",
            "receipt": run_probe(root, audit, args.consumer, rows, args.timeout, args.rss_limit),
            "deletion_authorized": False,
        }
    output = root / args.output
    applied_batches = []
    if args.apply_probed_batches:
        if not output.is_file():
            parser.error("--apply-probed-batches requires an existing probe output")
        existing = json.loads(output.read_text(encoding="utf-8"))
        applied_batches = apply_probed_batches(root, existing, root / args.checkpoint_dir)
        existing["applied_batches"] = applied_batches
        existing["deletion_authorized"] = False
        write_result(output, existing)
        result = existing
        print(json.dumps({
            "consumer_count": result.get("consumer_count", 0),
            "receipt_count": result.get("receipt_count", 0),
            "applied_batch_results": applied_batches,
            "deletion_authorized": False,
        }, indent=2))
        return 0
    write_result(output, result)
    print(json.dumps({
        "consumer_count": result.get("consumer_count", 1),
        "receipt_count": result.get("receipt_count", 1),
        "deletion_authorized": result["deletion_authorized"],
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
