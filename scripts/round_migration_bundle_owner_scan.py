#!/usr/bin/env python3
"""Find existing non-Round owners for unresolved shared structural bundles.

This is an owner-discovery report only.  It never assigns a recipient or
rewrites an import; a unique same-name owner is still subject to bundle
closure and sanctioned verification.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path

try:
    from scripts.round_migration_symbol_index import build_symbol_declarations
except ModuleNotFoundError:
    from round_migration_symbol_index import build_symbol_declarations


def build_report(root: Path, bundles: dict) -> dict:
    shared = bundles.get("shared_structural_bundles", [])
    names = {
        declaration.get("name")
        for bundle in shared
        for declaration in bundle.get("declarations", [])
        if declaration.get("name")
    }
    owners = build_symbol_declarations(root, names)
    rows = []
    for bundle in shared:
        declarations = []
        for declaration in bundle.get("declarations", []):
            name = declaration.get("name", "")
            candidates = list(owners.get(name, ()))
            if not candidates:
                evidence = "no-current-owner"
            elif len(candidates) == 1:
                evidence = "same-name-unique"
            else:
                evidence = "same-name-ambiguous"
            declarations.append({
                "name": name,
                "evidence": evidence,
                "candidate_modules": candidates,
            })
        rows.append({
            "historical_module": bundle.get("historical_module"),
            "recipient_status": bundle.get("recipient_status"),
            "declarations": declarations,
            "bundle_action": (
                "recipient-candidate-review" if any(
                    item["evidence"] == "same-name-unique" for item in declarations
                ) else "no-existing-owner-evidence"
            ),
        })
    counts = Counter(item["evidence"] for row in rows for item in row["declarations"])
    return {
        "schema_version": 1,
        "purpose": "fail-closed owner discovery for unresolved shared structural bundles",
        "bundle_count": len(rows),
        "declaration_count": sum(len(row["declarations"]) for row in rows),
        "evidence_counts": dict(sorted(counts.items())),
        "rows": rows,
        "policy": {
            "no_recipient_assignment": True,
            "same_name_is_candidate_only": True,
            "deletion_authorized": False,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--bundles", type=Path, default=Path(".dashi/round-stranded/ym-live-bundle-plan.json"))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-shared-bundle-owner-scan.json"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    bundles = json.loads((root / args.bundles).read_text(encoding="utf-8"))
    report = build_report(root, bundles)
    output = root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"bundle_count": report["bundle_count"],
                      "evidence_counts": report["evidence_counts"],
                      "output": str(output)}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
