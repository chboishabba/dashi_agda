#!/usr/bin/env python3
"""Generate evidence-backed default search-noise rules.

The filter is deliberately conservative: historical ``R###``/``Round###``
Agda files are retained unless a separate migration gate proves them retired.
Only generated, non-Agda surfaces with repository evidence of being outside the
Agda source graph are emitted as default ``rg`` exclusions.
"""

from __future__ import annotations

import argparse
import json
import os
from datetime import datetime, timezone
from pathlib import Path

try:
    from scripts.agda_import_cone import build_dependency_index
except ModuleNotFoundError:
    from agda_import_cone import build_dependency_index


KNOWN_GENERATED_DIRS = {
    ".dashi": "generated migration/audit receipts",
    ".git": "version-control internals",
    "__pycache__": "Python bytecode cache",
    ".pytest_cache": "pytest cache",
    "_build": "build output",
    "build": "build output",
    "dist": "distribution output",
    "MAlonzo": "Agda generated Haskell output",
    "artifacts": "generated artifacts",
    "logs": "execution logs",
    "temp-DOWNLOADED": "temporary downloaded material",
}


def _evidence(root: Path, index) -> list[dict]:
    imported_paths = {record.path.resolve() for record in index.files}
    rows: list[dict] = []
    # Only repository-root generated surfaces become default rules. This keeps
    # the filter O(number of root entries) instead of walking the entire
    # evidence/archive tree a second time after the Agda index is built.
    for path in sorted(root.iterdir()):
        if not path.is_dir() or path.name not in KNOWN_GENERATED_DIRS:
            continue
        files = [item for item in path.iterdir() if item.is_file()]
        agda_files = [item for item in files if item.suffix == ".agda"]
        imported = sorted(str(item.relative_to(root)) for item in files if item.resolve() in imported_paths)
        rows.append({
            "path": str(path.relative_to(root)),
            "pattern": str(path.relative_to(root)) + "/",
            "reason": KNOWN_GENERATED_DIRS[path.name],
    for current, directories, names in os.walk(root):
        current_path = Path(current)
        directories[:] = sorted(directories)
        name = current_path.name
        if name not in KNOWN_GENERATED_DIRS:
            continue
        # One evidence row per generated root. Do not repeatedly rescan nested
        # generated directories such as every .dashi receipt subtree.
        directories[:] = []
        files = [current_path / item for item in names]
        agda_files = [item for item in files if item.suffix == ".agda"]
        imported = sorted(str(item.relative_to(root)) for item in files if item.resolve() in imported_paths)
        rows.append({
            "path": str(current_path.relative_to(root)),
            "pattern": str(current_path.relative_to(root)) + "/",
            "reason": KNOWN_GENERATED_DIRS[name],
            "file_count": len(files),
            "agda_file_count": len(agda_files),
            "imported_source_paths": imported,
            "eligible": not agda_files and not imported,
        })
    return rows


def build_report(root: Path, index=None) -> dict:
    index = index or build_dependency_index(root)
    rows = _evidence(root, index)
    eligible = [row for row in rows if row["eligible"]]
    return {
        "schema_version": 1,
        "purpose": "evidence-backed default rg search-noise filter",
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "policy": {
            "retain_historical_agda": True,
            "ignore_only_non_agda_unimported_surfaces": True,
            "filename_only_historical_filter": False,
            "legacy_filename_filter_removed_on_apply": True,
        },
        "inventory": {
            "agda_files": len(index.files),
            "agda_modules": len(index.module_to_record),
        },
        "directories": rows,
        # Nested generated directories are retained in the evidence report,
        # but default rg rules stay at repository-root granularity. The
        # root-level patterns are the stable, evidence-backed search surface;
        # nested paths remain discoverable through explicit searches.
        "eligible_patterns": [
            row["pattern"] for row in eligible
            if Path(row["path"]).parent == Path(".")
        ],
    }


def update_rgignore(root: Path, report: dict, path: Path) -> None:
    target = path if path.is_absolute() else root / path
    existing = target.read_text(encoding="utf-8") if target.is_file() else ""
    # Remove the old filename-only historical block. Unique Round/RNNN Agda
    # sources remain discoverable; only evidence-backed generated surfaces are
    # hidden by default.
    legacy_begin = "# BEGIN historical round search filter"
    legacy_end = "# END historical round search filter"
    if legacy_begin in existing and legacy_end in existing:
        before = existing.split(legacy_begin, 1)[0]
        after = existing.split(legacy_end, 1)[1].lstrip("\n")
        existing = before + after
    begin = "# BEGIN generated round-search-filter"
    end = "# END generated round-search-filter"
    block = [begin, "# Generated by scripts/round_search_filter.py; do not edit inside this block."]
    block.extend(report["eligible_patterns"])
    block.append(end)
    generated = "\n".join(block) + "\n"
    if begin in existing and end in existing:
        before = existing.split(begin, 1)[0]
        after = existing.split(end, 1)[1].lstrip("\n")
        content = before + generated + after
    else:
        content = existing.rstrip("\n") + ("\n\n" if existing.strip() else "") + generated
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content, encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/round-search-filter.json"))
    parser.add_argument("--rgignore", type=Path, default=Path(".rgignore"))
    parser.add_argument("--apply", action="store_true", help="update .rgignore after writing the evidence report")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    report = build_report(root)
    output = args.output if args.output.is_absolute() else root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if args.apply:
        update_rgignore(root, report, args.rgignore)
    print(json.dumps({
        "agda_files": report["inventory"]["agda_files"],
        "eligible_patterns": len(report["eligible_patterns"]),
        "rgignore_updated": args.apply,
        "output": str(output),
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
