#!/usr/bin/env python3
"""Discover all live historical-R migration bundles from the source graph.

This report is deliberately independent of the reviewed declaration mapping.
It prevents the absence of a mapping entry from being mistaken for evidence
that a historical module is bookkeeping-only.  The report is advisory: it
never edits Agda, promotes a recipient, or authorizes deletion.
"""

from __future__ import annotations

import argparse
import json
import re
from collections import defaultdict, deque
from pathlib import Path
from typing import Any

try:
    from scripts.agda_import_cone import (
        DependencyIndex, ModuleRecord, parse_agda_file,
    )
except ModuleNotFoundError:
    from agda_import_cone import DependencyIndex, ModuleRecord, parse_agda_file


ROUND_RE = re.compile(r"(?:R\d+|Round\d+)")
DECL_RE = re.compile(
    r"^[ \t]*(?:([A-Za-z][A-Za-z0-9_']*)[ \t]*:|"
    r"(?:record|data|postulate)[ \t]+([A-Za-z][A-Za-z0-9_']*))",
    re.MULTILINE,
)
IMPORT_RE = re.compile(
    r"^[ \t]*(?P<open>open[ \t]+)?import[ \t]+"
    r"(?P<module>[A-Za-z0-9_.]+)(?P<rest>.*)$"
)


def historical(module: str) -> bool:
    return bool(ROUND_RE.search(module))


def declarations(path: Path) -> list[str]:
    if not path.is_file():
        return []
    text = path.read_text(encoding="utf-8")
    return sorted({first or second for first, second in DECL_RE.findall(text)})


def import_metadata(path: Path, imported_module: str) -> dict[str, Any]:
    if not path.is_file():
        return {"found": False, "hazards": ["missing-consumer-source"]}
    for line in path.read_text(encoding="utf-8").splitlines():
        match = IMPORT_RE.match(line)
        if not match or match.group("module") != imported_module:
            continue
        rest = match.group("rest")
        hazards = []
        if match.group("open"):
            hazards.append("opened-namespace")
        if " as " in rest:
            hazards.append("module-alias-scope")
        if "public" in rest:
            hazards.append("public-reexport")
        if "using" not in rest:
            hazards.append("no-using-clause")
        if "hiding" in rest or "renaming" in rest:
            hazards.append("import-name-transformation")
        return {
            "found": True,
            "line": line.strip(),
            "hazards": sorted(set(hazards)),
            "source_reference_evidence": any(
                marker in rest
                for marker in (" as ", "using", "hiding", "renaming")
            ),
        }
    return {"found": False, "hazards": ["unparsed-import-edge"]}


def historical_components(index: DependencyIndex, historical_modules: set[str]) -> list[list[str]]:
    adjacency: dict[str, set[str]] = defaultdict(set)
    for module in historical_modules:
        for imported in index.direct_imports.get(module, ()):
            if imported in historical_modules:
                adjacency[module].add(imported)
                adjacency[imported].add(module)
    components = []
    unseen = set(historical_modules)
    while unseen:
        start = min(unseen)
        queue = deque([start])
        component = []
        unseen.remove(start)
        while queue:
            current = queue.popleft()
            component.append(current)
            for neighbor in sorted(adjacency[current]):
                if neighbor in unseen:
                    unseen.remove(neighbor)
                    queue.append(neighbor)
        components.append(sorted(component))
    return sorted(components, key=lambda item: item[0])


def reverse_cone(index: DependencyIndex, module: str) -> set[str]:
    seen = {module}
    queue = deque(index.reverse_imports.get(module, ()))
    while queue:
        current = queue.popleft()
        if current in seen:
            continue
        seen.add(current)
        queue.extend(index.reverse_imports.get(current, ()))
    return seen


def build_scoped_index(repo_root: Path, scope: Path) -> DependencyIndex:
    """Build the migration graph without scanning unrelated repo families."""
    ignored = {".git", ".dashi", ".cache", ".venv", "__pycache__", "build", "dist"}
    paths = sorted(path for path in repo_root.rglob("*.agda")
                   if not ignored.intersection(path.relative_to(repo_root).parts))
    records: list[ModuleRecord] = []
    module_to_record: dict[str, ModuleRecord] = {}
    path_to_module: dict[Path, str] = {}
    direct_imports: dict[str, tuple[str, ...]] = {}
    reverse_imports: dict[str, set[str]] = defaultdict(set)
    for path in paths:
        record = parse_agda_file(path, repo_root)
        records.append(record)
        module_to_record.setdefault(record.module, record)
        path_to_module[record.path] = record.module
        direct_imports[record.module] = record.imports
        for imported in record.imports:
            reverse_imports[imported].add(record.module)
    return DependencyIndex(
        repo_root=repo_root,
        files=tuple(records),
        module_to_record=module_to_record,
        path_to_module=path_to_module,
        direct_imports=direct_imports,
        reverse_imports={
            module: tuple(sorted(importers))
            for module, importers in reverse_imports.items()
        },
    )


def build_discovery(repo_root: Path, ledger: dict[str, Any], scope: Path | None = None) -> dict[str, Any]:
    scope = scope or (repo_root / "DASHI/Physics/YangMills")
    index = build_scoped_index(repo_root, scope)
    ledger_rows = {
        row.get("module", ""): row for row in ledger.get("modules", [])
    }
    historical_modules = {
        module for module, record in index.module_to_record.items()
        if historical(module) and record.path.is_relative_to(scope)
    }
    terminal_recipients = set(ledger.get("terminal_recipients", []))
    bundles = []
    module_to_bundle: dict[str, str] = {}

    for component in historical_components(index, historical_modules):
        component_set = set(component)
        direct_external = set()
        reverse_external = set()
        source_declarations = set()
        context_edges = []
        source_edges = []
        for module in component:
            record = index.module_to_record.get(module)
            if record is None:
                continue
            source_declarations.update(declarations(record.path))
            direct = set(index.reverse_imports.get(module, ()))
            direct_external.update(item for item in direct if not historical(item))
            cone = reverse_cone(index, module)
            reverse_external.update(item for item in cone if not historical(item))
            for consumer in sorted(direct_external.intersection(direct)):
                metadata = import_metadata(
                    index.module_to_record[consumer].path, module
                )
                edge = {
                    "historical_module": module,
                    "consumer": consumer,
                    **metadata,
                }
                if metadata.get("source_reference_evidence"):
                    source_edges.append(edge)
                elif metadata.get("hazards"):
                    context_edges.append(edge)
                else:
                    source_edges.append(edge)

        terminal_routes = sorted(reverse_external.intersection(terminal_recipients))
        if source_edges:
            kind = "live-source-bundle"
        elif context_edges:
            kind = "live-context-bundle"
        elif reverse_external:
            kind = "live-import-bundle"
        else:
            kind = "orphan-bundle"
        if len(terminal_routes) == 1:
            recipient_status = "single-terminal-route"
        elif terminal_routes:
            recipient_status = "ambiguous-terminal-route"
        elif direct_external:
            recipient_status = "anchor-route-review-required"
        else:
            recipient_status = "no-terminal-route"
        bundle_id = "historical-component-" + str(len(bundles) + 1).zfill(4)
        for module in component:
            module_to_bundle[module] = bundle_id
        bundles.append({
            "bundle_id": bundle_id,
            "kind": kind,
            "historical_modules": component,
            "historical_module_count": len(component),
            "source_declaration_count": len(source_declarations),
            "source_declarations": sorted(source_declarations),
            "direct_nonhistorical_consumers": sorted(direct_external),
            "recipient_anchor_candidates": sorted(direct_external),
            "reverse_cone_nonhistorical_consumers": sorted(reverse_external),
            "terminal_route_candidates": terminal_routes,
            "recipient_status": recipient_status,
            "source_edges": source_edges,
            "context_edges": context_edges,
            "ledger_actions": sorted({
                ledger_rows[module].get("migration_action")
                for module in component
                if module in ledger_rows and ledger_rows[module].get("migration_action")
            }),
            "deletion_eligible": kind == "orphan-bundle",
            "policy": "discovery-only; no mapping, rewrite, or deletion authorized",
        })

    return {
        "schema_version": 1,
        "purpose": "general historical-R bundle discovery",
        "historical_module_count": len(historical_modules),
        "bundle_count": len(bundles),
        "kind_counts": {
            kind: sum(bundle["kind"] == kind for bundle in bundles)
            for kind in sorted({bundle["kind"] for bundle in bundles})
        },
        "recipient_status_counts": {
            status: sum(bundle["recipient_status"] == status for bundle in bundles)
            for status in sorted({bundle["recipient_status"] for bundle in bundles})
        },
        "bundles": bundles,
        "module_to_bundle": dict(sorted(module_to_bundle.items())),
        "terminal_recipient_manifest_count": len(terminal_recipients),
        "policy": {
            "mapping_entries_are_not_required_for_discovery": True,
            "source_bearing_live_bundles_are_not_bookkeeping": True,
            "terminal_routes_are_candidates_not_authorizations": True,
            "deletion_requires_fresh_zero_consumer_scan": True,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--scope", type=Path, default=Path("DASHI/Physics/YangMills"),
                        help="source subtree to scan; defaults to the YM migration scope")
    parser.add_argument("--ledger", type=Path,
                        default=Path(".dashi/round-stranded/ym-consolidation-ledger.json"))
    parser.add_argument("--output", type=Path,
                        default=Path(".dashi/round-stranded/ym-historical-bundle-discovery.json"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    report = build_discovery(
        root,
        json.loads((root / args.ledger).read_text(encoding="utf-8")),
        root / args.scope,
    )
    output = root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "historical_module_count": report["historical_module_count"],
        "bundle_count": report["bundle_count"],
        "kind_counts": report["kind_counts"],
        "output": str(output),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
