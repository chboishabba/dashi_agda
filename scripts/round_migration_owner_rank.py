#!/usr/bin/env python3
"""Rank existing canonical owners for shared historical-Round bundles.

This is a static preflight.  It does not claim record-type compatibility and
does not authorize a rewrite.  It removes the mechanical work from owner
review by checking source existence, historical imports, direct consumer
relationships, and import-graph cycle risk.
"""

from __future__ import annotations

import argparse
import json
from collections import deque
from pathlib import Path

try:
    from scripts.round_migration_plan import module_path, parse_import_lines
except ModuleNotFoundError:  # direct ``python scripts/...`` invocation
    from round_migration_plan import module_path, parse_import_lines


def import_graph(repo_root: Path, modules: set[str]) -> dict[str, set[str]]:
    """Load only named modules; transitive paths are loaded on demand."""
    graph: dict[str, set[str]] = {}
    pending = deque(modules)
    seen = set()
    while pending:
        module = pending.popleft()
        if module in seen:
            continue
        seen.add(module)
        path = module_path(repo_root, module)
        if not path.is_file():
            graph[module] = set()
            continue
        children = {item["module"] for item in parse_import_lines(path)}
        graph[module] = children
        pending.extend(child for child in children if child not in seen and child.startswith("DASHI."))
    return graph


def reachable(graph: dict[str, set[str]], start: str, target: str) -> bool:
    seen = {start}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for child in graph.get(current, ()):
            if child == target:
                return True
            if child not in seen:
                seen.add(child)
                queue.append(child)
    return False


def rank(repo_root: Path, bundle_plan: dict) -> dict:
    roots = {
        candidate
        for bundle in bundle_plan.get("shared_structural_bundles", [])
        for candidate in bundle.get("owner_candidates", [])
    }
    graph = import_graph(repo_root, roots)
    results = []
    for bundle in bundle_plan.get("shared_structural_bundles", []):
        historical = bundle["historical_module"]
        consumers = set(bundle.get("live_consumers", []))
        candidates = []
        for candidate in bundle.get("owner_candidates", []):
            path = module_path(repo_root, candidate)
            exists = path.is_file()
            imports_historical = historical in graph.get(candidate, set())
            cycle_consumers = sorted(
                consumer for consumer in consumers
                if reachable(graph, candidate, consumer)
            ) if exists else []
            consumer_imports_owner = sorted(
                consumer for consumer in consumers
                if candidate in graph.get(consumer, set())
            )
            round_imports = sorted(
                imported for imported in graph.get(candidate, set())
                if "Round" in imported or any(part.startswith("R") and part[1:].isdigit()
                                               for part in imported.split("."))
            )
            score = 0
            score += 4 if exists else -100
            score += 3 if not imports_historical else -20
            score -= 10 * len(cycle_consumers)
            score += min(2, len(consumer_imports_owner))
            candidates.append({
                "module": candidate,
                "source_exists": exists,
                "imports_historical_source_directly": imports_historical,
                "round_import_count": len(round_imports),
                "round_imports": round_imports,
                "live_consumers_already_importing_owner": consumer_imports_owner,
                "cycle_risk_consumers": cycle_consumers,
                "cycle_risk": bool(cycle_consumers),
                "static_score": score,
                "static_status": (
                    "reject-missing-owner" if not exists else
                    "reject-direct-historical-import" if imports_historical else
                    "reject-import-cycle" if cycle_consumers else
                    "static-owner-candidate"
                ),
            })
        candidates.sort(key=lambda item: (-item["static_score"], item["module"]))
        results.append({
            "historical_module": historical,
            "source_kind": bundle.get("source_kind"),
            "consumer_count": len(consumers),
            "candidates": candidates,
            "recommendation": "semantic-record-compatibility-review",
            "policy": "static ranking only; no recipient assignment or rewrite authorized",
        })
    return {
        "schema_version": 1,
        "purpose": "static owner ranking for shared historical Round bundles",
        "bundle_count": len(results),
        "bundles": results,
        "rewrite_authorized": False,
        "deletion_authorized": False,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--bundle-plan", type=Path,
                        default=Path(".dashi/round-stranded/ym-live-bundle-plan.json"))
    parser.add_argument("--output", type=Path,
                        default=Path(".dashi/round-stranded/ym-owner-ranking.json"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    report = rank(root, json.loads((root / args.bundle_plan).read_text(encoding="utf-8")))
    output = root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "bundle_count": report["bundle_count"],
        "output": str(output),
        "rewrite_authorized": False,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
