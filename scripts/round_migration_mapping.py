#!/usr/bin/env python3
"""Promote mechanically proven terminal declaration mappings.

The package candidate report is evidence, not a mapping.  This narrow bridge
automates the only promotion that is safe without semantic review: a non-empty
signature *and* body hash match with exactly one non-Round target, where the
target is already listed in the reviewed terminal-recipient manifest.  It
never promotes signature-only, ambiguous, nonterminal, or Round targets.
"""

from __future__ import annotations

import argparse
import json
import re
from pathlib import Path


ROUND_RE = re.compile(r"(?:R\d+|Round\d+)")


def is_round(value: str) -> bool:
    return bool(ROUND_RE.search(value))


def terminal_exact_candidates(report: dict) -> list[dict[str, str]]:
    result = []
    for row in report.get("mapping_candidates", []):
        source = str(row.get("source", ""))
        target = str(row.get("target", ""))
        if (
            row.get("evidence") in {"exact-unique", "exact-selected-owner"}
            and row.get("target_is_terminal_recipient") is True
            and source and target and not is_round(target)
            and "::" not in source and "::" not in target
            and "." in source and "." in target
        ):
            result.append({"source": source, "target": target,
                           "evidence": str(row["evidence"]),
                           "package_id": str(row.get("package_id", ""))})
    return sorted(result, key=lambda row: row["source"])


def promote(mapping_doc: dict, candidates: list[dict[str, str]]) -> tuple[dict, list[dict]]:
    declarations = mapping_doc.setdefault("declarations", {})
    promoted = []
    for candidate in candidates:
        source = candidate["source"]
        target = candidate["target"]
        existing = declarations.get(source)
        if existing is not None:
            if existing != target:
                raise ValueError(f"conflicting mapping for {source}: {existing} != {target}")
            continue
        declarations[source] = target
        promoted.append(candidate)
    return mapping_doc, promoted


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidates", type=Path,
                        default=Path(".dashi/round-stranded/ym-migration-candidates.json"))
    parser.add_argument("--mapping", type=Path,
                        default=Path("config/ym-round-consolidation-mapping.json"))
    parser.add_argument("--apply", action="store_true",
                        help="write the mechanically proven mappings")
    args = parser.parse_args()
    report = json.loads(args.candidates.read_text(encoding="utf-8"))
    mapping = json.loads(args.mapping.read_text(encoding="utf-8"))
    candidates = terminal_exact_candidates(report)
    _, promoted = promote(mapping, candidates)
    if args.apply:
        args.mapping.write_text(json.dumps(mapping, indent=2, sort_keys=True) + "\n",
                                encoding="utf-8")
    print(json.dumps({
        "candidate_count": len(candidates),
        "promoted_count": len(promoted),
        "promoted": promoted,
        "applied": args.apply,
        "output": str(args.mapping),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
