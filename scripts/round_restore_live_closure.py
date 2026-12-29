#!/usr/bin/env python3
"""Plan and stage exact transitive restoration of missing live Agda sources.

Run only after reconciling the migration branch with upstream. Dry-run by
default. Never commits, merges, deletes archives or changes existing sources.
"""
from __future__ import annotations

import argparse
from collections import deque
import json
from pathlib import Path

try:
    from scripts.agda_import_cone import build_dependency_index, parse_imports, strip_agda_comments
    from scripts.round_cleanup_acceptance import ARCHIVE, CAMPAIGN, run, tree
except ModuleNotFoundError:
    from agda_import_cone import build_dependency_index, parse_imports, strip_agda_comments
    from round_cleanup_acceptance import ARCHIVE, CAMPAIGN, run, tree


def restoration_closure(seeds, present, available, read_imports):
    """Each missing reachable module is visited once; retain parent evidence."""
    seen = set(present)
    selected = {}
    unresolved = {}
    queue = deque(sorted(seeds))
    while queue:
        module, importer = queue.popleft()
        if not module.startswith("DASHI."):
            continue
        if module in unresolved:
            if importer not in unresolved[module]:
                unresolved[module].append(importer)
            continue
        if module in seen:
            continue
        seen.add(module)
        if module not in available:
            unresolved[module] = [importer]
            continue
        selected[module] = importer
        queue.extend((dep, module) for dep in sorted(read_imports(module)))
    return selected, unresolved


def plan(root, upstream):
    head = tree(root, "HEAD")
    upstream_head = run(root, "git", "rev-parse", upstream).decode().strip()
    run(root, "git", "merge-base", "--is-ancestor", upstream_head, "HEAD")
    if run(root, "git", "status", "--porcelain", "--untracked-files=no"):
        raise RuntimeError("Tracked worktree must be clean before restoration")
    before_ref = json.loads((root / CAMPAIGN).read_text())["base_commit"]
    before = tree(root, before_ref)
    current_master = tree(root, upstream_head)
    index = build_dependency_index(root)

    def module_path(p):
        return ".".join(Path(p).with_suffix("").parts)

    def is_source(p):
        return p.startswith("DASHI/") and p.endswith(".agda")

    active = {module_path(p): p for p in head if is_source(p)}
    missing_checkout = [p for p in active.values() if not (root / p).is_file()]
    if missing_checkout:
        raise RuntimeError("Incomplete checkout: " + repr(missing_checkout[:10]))
    available = {}
    # Latest upstream wins if both contain a source. Preserve exact blob IDs.
    for ref, paths in ((before_ref, before), (upstream_head, current_master)):
        for p, sha in paths.items():
            if is_source(p) and p not in head:
                available[module_path(p)] = (p, sha, ref)

    def read_imports(module):
        path, sha, _ = available[module]
        data = run(root, "git", "cat-file", "blob", sha).decode("utf-8")
        return parse_imports(strip_agda_comments(data).splitlines())

    seeds = [(m, i) for m, importers in index.reverse_imports.items()
             for i in importers]
    selected, unresolved = restoration_closure(seeds, active, available, read_imports)
    prefix = ARCHIVE.as_posix() + "/"
    entries = []
    blockers = []
    for module, importer in sorted(selected.items()):
        path, sha, ref = available[module]
        entries.append(dict(module=module, path=path, blob=sha, ref=ref, required_by=importer))
        if (root / path).exists() or (root / path).is_symlink():
            blockers.append(dict(path=path, reason="untracked path collision"))
        if prefix + path in head or (root / (prefix + path)).exists():
            blockers.append(dict(path=path, reason="archive overlap; reconcile campaign ledger explicitly"))
    return dict(head=run(root, "git", "rev-parse", "HEAD").decode().strip(),
                upstream=upstream_head, campaign_base=before_ref, restore=entries,
                unknown_internal_imports=unresolved, blockers=blockers)


def apply(root, report):
    if report["blockers"]:
        raise RuntimeError("Restoration has archive or filesystem conflicts; nothing staged")
    # Unknown internal dependencies of restored modules must not be hidden.
    restored = {e["module"] for e in report["restore"]}
    if any(parent in restored for parents in report["unknown_internal_imports"].values()
           for parent in parents):
        raise RuntimeError("Restored source depends on an unavailable internal module")
    if run(root, "git", "rev-parse", "HEAD").decode().strip() != report["head"]:
        raise RuntimeError("HEAD changed after planning")
    if run(root, "git", "status", "--porcelain", "--untracked-files=no"):
        raise RuntimeError("Tracked worktree changed after planning")
    for e in report["restore"]:
        path = root / e["path"]
        if path.exists() or path.is_symlink():
            raise RuntimeError("Path appeared after planning: " + e["path"])
    by_ref = {}
    for entry in report["restore"]:
        by_ref.setdefault(entry["ref"], []).append(entry["path"])
    for ref, paths in sorted(by_ref.items()):
        for start in range(0, len(paths), 64):
            run(root, "git", "restore", "--source=" + ref, "--staged", "--worktree", "--",
                *paths[start:start + 64])
    for e in report["restore"]:
        actual = run(root, "git", "rev-parse", ":" + e["path"]).decode().strip()
        if actual != e["blob"]:
            raise RuntimeError("Restored blob differs: " + e["path"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--upstream", default="origin/master")
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    root = args.repo_root.resolve()
    report = plan(root, args.upstream)
    print(json.dumps(report, indent=2, sort_keys=True), flush=True)
    if args.apply:
        apply(root, report)
    return 1 if report["blockers"] or report["unknown_internal_imports"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
