#!/usr/bin/env python3
"""Read-only mechanical acceptance of the committed historical-round campaign."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

try:
    from scripts.agda_import_cone import build_dependency_index
except ModuleNotFoundError:
    from agda_import_cone import build_dependency_index

BASE = Path(".dashi/round-stranded")
ARCHIVE = BASE / "repository-cleanup-quarantine"
CAMPAIGN = BASE / "repository-cleanup-full-campaign.json"


def run(root, *args, allowed=(0,)):
    result = subprocess.run(args, cwd=root, capture_output=True, timeout=90)
    if result.returncode not in allowed:
        raise RuntimeError(f"{args!r}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def tree(root, ref):
    rows = run(root, "git", "ls-tree", "-r", "-z", ref)
    return {os.fsdecode(path): meta.split()[2].decode()
            for entry in rows.split(b"\0") if entry
            for meta, path in [entry.split(b"\t", 1)]
            if meta.split()[1] == b"blob"}


def blob_hash(path, algorithm):
    data = path.read_bytes()
    return hashlib.new(algorithm, f"blob {len(data)}\0".encode() + data).hexdigest()


def candidate_paths(path):
    data = json.loads(path.read_text())
    return {row["path"] for row in data["modules"] if row["closed_historical_island"]}


def rg_files(root, *flags):
    return {os.fsdecode(p).removeprefix("./")
            for p in run(root, "rg", "--files", "--null", *flags,
                         allowed=(0, 1)).split(b"\0") if p}


def removed_live_imports(index, head, *reference_trees):
    """Detect lost live sources regardless of whether they were quarantined."""
    reference_paths = set().union(*(set(t) for t in reference_trees))
    removed = sorted(p for p in reference_paths - set(head)
                     if p.startswith("DASHI/") and p.endswith(".agda"))
    broken = []
    for path in removed:
        module = ".".join(Path(path).with_suffix("").parts)
        importers = sorted(index.reverse_imports.get(module, ()))
        if importers:
            broken.append({"source": path, "module": module, "importers": importers})
    return broken


def accept(root, baseline=None, campaign_inventory=None, upstream="origin/master"):
    summary = json.loads((root / CAMPAIGN).read_text())
    before = tree(root, summary["base_commit"])
    head = tree(root, "HEAD")
    algorithm = run(root, "git", "rev-parse", "--show-object-format").decode().strip()
    errors = []
    warnings = []
    prefix = ARCHIVE.as_posix() + "/"
    archives = {p[len(prefix):]: p for p in head if p.startswith(prefix) and p.endswith(".agda")}
    # Identify this campaign's additions, not older archival material.
    moved = {src: dst for src, dst in archives.items() if dst not in before}
    if len(moved) != summary["exact_matches_quarantined"]:
        errors.append({"archive_count": len(moved), "expected": summary["exact_matches_quarantined"]})
    missing = [p for p in head if p.startswith("DASHI/") and p.endswith(".agda")
               and not (root / p).is_file()]
    if missing:
        errors.append({"incomplete_checkout": missing})
    index = build_dependency_index(root)
    visible = rg_files(root)
    visible_hidden = rg_files(root, "--hidden")
    forced = rg_files(root, "--hidden", "--no-ignore", "-g", "!.git/**")
    for src, dst in sorted(moved.items()):
        file = root / dst
        if src in head or (root / src).exists():
            errors.append({"source_still_present": src})
        if not file.is_file() or before.get(src) != head[dst] or blob_hash(file, algorithm) != head[dst]:
            errors.append({"archive_content_mismatch": src})
        module = ".".join(Path(src).with_suffix("").parts)
        if index.reverse_imports.get(module):
            errors.append({"live_importers": src, "importers": index.reverse_imports[module]})
        if dst in visible or dst in visible_hidden or dst not in forced:
            errors.append({"archive_search_visibility": dst})
    active = {p for p in head if p.startswith("DASHI/") and p.endswith(".agda")}
    hidden_active = sorted(active - visible)
    if hidden_active:
        errors.append({"active_proofs_hidden": hidden_active})
    if any(p.startswith(BASE.as_posix() + "/") for p in visible_hidden):
        errors.append({"generated_receipts_visible": True})
    count = summary["candidate_count"]
    absent = summary["already_absent_from_pr_tree"]
    if count != len(moved) + absent or summary["content_mismatches"] or summary["destination_collisions"]:
        errors.append({"campaign_count_or_conflict_mismatch": True})
    reconciliation = {"original_reported_candidates": 1143, "campaign_count": count,
                      "reported_difference": 1143 - count, "reported_already_absent": absent,
                      "identity_reconciliation": "not-available"}
    if campaign_inventory:
        planned = candidate_paths(campaign_inventory)
        absent_paths = planned - set(moved)
        if len(planned) != count or not set(moved) <= planned or len(absent_paths) != absent:
            errors.append({"campaign_manifest_count_mismatch": True})
        present_absent = sorted(p for p in absent_paths if p in before or p in head or (root / p).exists())
        if present_absent:
            errors.append({"claimed_absent_present": present_absent})
        reconciliation["already_absent_paths"] = sorted(absent_paths)
        if baseline:
            original = candidate_paths(baseline)
            if len(original) != 1143:
                errors.append({"baseline_manifest_count": len(original)})
            reconciliation.update(identity_reconciliation="complete",
                                  baseline_only=sorted(original - planned),
                                  campaign_only=sorted(planned - original))
    if reconciliation["identity_reconciliation"] != "complete":
        warnings.append("Original full candidate inventories not supplied; aggregate counts are not identity reconciliation.")
    upstream_report = {"ref": upstream, "status": "unavailable"}
    upstream_tree = {}
    try:
        upstream_tree = tree(root, upstream)
        conflicts = sorted(src for src in moved
                           if src in upstream_tree and upstream_tree[src] != before.get(src))
        upstream_report = {"ref": upstream, "status": "checked",
                           "changed_archived_sources": conflicts,
                           "head": run(root, "git", "rev-parse", upstream).decode().strip()}
        if conflicts:
            errors.append({"upstream_changed_archived_sources": conflicts})
    except RuntimeError as exc:
        warnings.append(str(exc))
    # The archive receipt alone misses sources deleted outside that campaign.
    # Compare against the original tree AND reconciled upstream, including
    # modules formerly labelled "already absent". Never infer absence is safe.
    removed_imports = removed_live_imports(index, head, before, upstream_tree)
    if removed_imports:
        errors.append({"removed_live_imports": removed_imports})
    dirty = run(root, "git", "status", "--porcelain", "--untracked-files=no").decode()
    if dirty:
        errors.append({"tracked_worktree_dirty": dirty})
    return {"status": "fail" if errors else "partial" if warnings else "pass",
            "head": run(root, "git", "rev-parse", "HEAD").decode().strip(),
            "archive_files_checked": len(moved), "active_proofs_checked": len(active),
            "campaign": reconciliation, "upstream": upstream_report,
            "removed_live_imports": removed_imports,
            "errors": errors, "warnings": warnings, "agda_invoked": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--baseline-inventory", type=Path)
    parser.add_argument("--campaign-inventory", type=Path)
    parser.add_argument("--upstream", default="origin/master")
    parser.add_argument("--output", type=Path, default=BASE / "repository-cleanup-acceptance.json")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    try:
        report = accept(root, args.baseline_inventory, args.campaign_inventory, args.upstream)
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        report = {"status": "fail", "errors": [str(exc)], "agda_invoked": False}
    output = root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "archive_files_checked": report.get("archive_files_checked"),
                      "errors": len(report.get("errors", [])), "warnings": report.get("warnings", []),
                      "receipt": str(output)}, indent=2))
    return {"pass": 0, "fail": 1, "partial": 2}[report["status"]]


if __name__ == "__main__":
    raise SystemExit(main())
