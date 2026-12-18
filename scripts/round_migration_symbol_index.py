#!/usr/bin/env python3
"""Build a fail-closed symbol/owner index for unresolved Round imports.

This is discovery, not semantic authorization.  It combines the live import
plan with a repository-wide declaration index and the streamed package
candidate report.  Unique same-name matches are useful owner candidates;
ambiguous matches, signature-only matches, and absent matches remain review
queues.  The script never edits Agda or writes the canonical mapping file.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

try:
    from scripts.agda_import_cone import strip_agda_comments
    from scripts.round_migration_plan import declared_names
except ModuleNotFoundError:
    from agda_import_cone import strip_agda_comments
    from round_migration_plan import declared_names


ROUND_RE = re.compile(r"(?:R\d+|Round\d+)")

# Repository-local generated trees can contain shadow copies of Agda modules
# (notably the Nix/LSP cache).  They are not source owners and must never enter
# the canonical-owner index or its stat cache.
IGNORED_TREE_PARTS = {
    ".git", ".dashi", ".cache", ".venv", "__pycache__", "build", "dist",
}


def source_path(path: Path) -> bool:
    return path.is_file() and not any(part in IGNORED_TREE_PARTS for part in path.parts)


def historical(module: str) -> bool:
    return bool(ROUND_RE.search(module))


def module_name(path: Path, root: Path) -> str:
    return ".".join(path.relative_to(root).with_suffix("").parts)


def build_symbol_declarations(repo_root: Path,
                              wanted_names: set[str] | None = None) -> dict[str, tuple[str, ...]]:
    """Return declaration name -> sorted nonhistorical owner modules."""
    owners: dict[str, set[str]] = defaultdict(set)
    for path in sorted(repo_root.rglob("*.agda")):
        if not source_path(path):
            continue
        module = module_name(path, repo_root)
        if historical(module):
            continue
        for name in declared_names(path):
            if name and not name.startswith("_") and (
                wanted_names is None or name in wanted_names
            ):
                owners[name].add(module)
    return {name: tuple(sorted(modules)) for name, modules in owners.items()}


def source_stat_manifest(repo_root: Path) -> dict[str, tuple[int, int]]:
    return {
        str(path.relative_to(repo_root)): (path.stat().st_size, path.stat().st_mtime_ns)
        for path in sorted(repo_root.rglob("*.agda"))
        if source_path(path)
    }


def declaration_block_hash(repo_root: Path, module: str, name: str) -> str | None:
    """Hash a top-level declaration block after comment/whitespace normalization."""
    path = repo_root / Path(*module.split(".")).with_suffix(".agda")
    if not path.is_file():
        return None
    lines = strip_agda_comments(path.read_text(encoding="utf-8")).splitlines()
    start_pattern = re.compile(
        rf"^(?:{re.escape(name)}\s*:|(?:record|data|postulate)\s+{re.escape(name)}\b)"
    )
    start = next((index for index, line in enumerate(lines)
                  if start_pattern.match(line)), None)
    if start is None:
        return None
    end = len(lines)
    for index in range(start + 1, len(lines)):
        line = lines[index]
        if line and not line[0].isspace() and re.match(
            r"^(?:[A-Za-z][A-Za-z0-9_']*\s*:|(?:record|data|postulate)\s+)", line
        ):
            end = index
            break
    normalized = "\n".join(
        " ".join(line.split()) for line in lines[start:end] if line.strip()
    )
    return hashlib.sha256(normalized.encode("utf-8")).hexdigest()


def build_symbol_report(repo_root: Path, plan: dict, candidates: dict,
                        mapping: dict | None = None,
                        owners: dict[str, tuple[str, ...]] | None = None) -> dict:
    owners = owners if owners is not None else build_symbol_declarations(repo_root)
    candidate_index = {
        (row.get("module", ""), row.get("name", "")): row
        for row in candidates.get("rows", [])
    }
    exact_by_source = {}
    for row in candidates.get("mapping_candidates", []):
        exact_by_source[row.get("source", "")] = row
    mapping = (mapping or {}).get("declarations", mapping or {})
    rows = []
    for edge in plan.get("rows", []):
        if edge.get("status") != "mapping-incomplete":
            continue
        module = edge.get("historical_module", "")
        names = edge.get("used_names", [])
        declarations = []
        for name in names:
            package = candidate_index.get((module, name), {})
            source_id = f"{module}.{name}"
            exact = exact_by_source.get(source_id)
            same_name = list(owners.get(name, ()))
            if exact:
                evidence = "exact-terminal" if exact.get("target_is_terminal_recipient") else "exact-nonterminal"
                targets = [str(exact.get("target", "")).rsplit(".", 1)[0]]
            elif package.get("status") in {"signature-only", "exact-ambiguous"}:
                evidence = str(package["status"])
                targets = [str(item.get("symbol_id", "")).rsplit(".", 1)[0]
                           for item in package.get("candidates", [])]
            elif len(same_name) == 1:
                source_hash = declaration_block_hash(repo_root, module, name)
                target_hash = declaration_block_hash(repo_root, same_name[0], name)
                evidence = (
                    "text-exact-unique"
                    if source_hash and target_hash and source_hash == target_hash
                    else "same-name-unique"
                )
                targets = same_name
            elif same_name:
                evidence = "same-name-ambiguous"
                targets = same_name
            else:
                evidence = "no-symbol-match"
                targets = []
            declarations.append({
                "name": name,
                "source": source_id,
                "evidence": evidence,
                "candidate_targets": sorted(set(targets)),
                "package_status": package.get("status"),
                "mapped_target": mapping.get(source_id),
                "source_declaration_block_sha256": (
                    declaration_block_hash(repo_root, module, name)
                    if evidence == "text-exact-unique" else None
                ),
                "target_declaration_block_sha256": (
                    declaration_block_hash(repo_root, same_name[0], name)
                    if evidence == "text-exact-unique" else None
                ),
            })
        rows.append({
            "consumer": edge.get("consumer"),
            "consumer_path": edge.get("consumer_path"),
            "line": edge.get("line"),
            "historical_module": module,
            "import_alias": edge.get("import_alias"),
            "used_names": names,
            "declarations": declarations,
            "edge_evidence": dict(Counter(item["evidence"] for item in declarations)),
        })
        # A complete same-owner consensus is a mechanical module-substitution
        # candidate only when the import is explicit and the proposed owner is
        # not the consumer itself.  Alias scope is preserved by the rewrite;
        # exports, opened namespaces, and other context hazards stay blocked.
        row = rows[-1]
        owner_modules = {
            item["candidate_targets"][0]
            for item in declarations
            if len(item["candidate_targets"]) == 1
        }
        complete_unique = bool(declarations) and all(
            len(item["candidate_targets"]) == 1 for item in declarations
        ) and len(owner_modules) == 1
        consumer_module = str(edge.get("consumer", ""))
        hazards = set(edge.get("context_hazard_reasons", []))
        owner = next(iter(owner_modules), "")
        eligible = (
            complete_unique
            and owner != consumer_module
            and not edge.get("open_import")
            and not (hazards - {"module-alias-scope"})
            and not historical(owner)
        )
        row["mechanical_action"] = (
            "module-substitution-candidate" if eligible
            else "owner-consensus-review" if complete_unique
            else "mapping-required"
        )
        if eligible:
            row["mechanical_rewrite"] = {
                "from_module": module,
                "to_module": owner,
                "preserve_alias": bool(edge.get("import_alias")),
            }
    declaration_rows = [item for row in rows for item in row["declarations"]]
    exact_target_rows = [item for item in declaration_rows
                         if item["evidence"] == "exact-terminal"]
    mechanical_candidates = []
    for row in rows:
        if row.get("mechanical_action") != "module-substitution-candidate":
            continue
        source = repo_root / str(row["consumer_path"])
        mechanical_candidates.append({
            "consumer": row["consumer"],
            "consumer_path": row["consumer_path"],
            "line": row["line"],
            "historical_module": row["historical_module"],
            "canonical_module": row["mechanical_rewrite"]["to_module"],
            "import_alias": row.get("import_alias"),
            "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()
            if source.is_file() else None,
            "requires_lsp_recheck": True,
            "action": "module-substitution-candidate",
        })
    action_counts = Counter(row.get("mechanical_action", "mapping-required")
                            for row in rows)
    return {
    "schema_version": 2,
        "purpose": "mechanical symbol and canonical-owner discovery for unresolved historical imports",
        "declaration_owner_count": len(owners),
        "mapping_incomplete_edge_count": len(rows),
        "mapping_incomplete_declaration_use_count": len(declaration_rows),
        "evidence_counts": dict(sorted(Counter(item["evidence"] for item in declaration_rows).items())),
        "exact_terminal_candidate_count": len(exact_target_rows),
        "unique_owner_candidate_count": sum(item["evidence"] in {"same-name-unique", "text-exact-unique"} for item in declaration_rows),
        "text_exact_unique_candidate_count": sum(item["evidence"] == "text-exact-unique" for item in declaration_rows),
        "ambiguous_owner_candidate_count": sum(item["evidence"] == "same-name-ambiguous" for item in declaration_rows),
        "mechanical_action_counts": dict(sorted(action_counts.items())),
        "mechanical_module_substitution_candidate_count": action_counts[
            "module-substitution-candidate"
        ],
        "mechanical_module_substitution_candidates": mechanical_candidates,
        "rows": rows,
        "policy": {
            "same_name_is_candidate_only": True,
            "ambiguous_matches_require_review": True,
            "no_mapping_written": True,
            "deletion_authorized": False,
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--plan", type=Path, default=Path(".dashi/round-stranded/ym-migration-plan.json"))
    parser.add_argument("--candidates", type=Path, default=Path(".dashi/round-stranded/ym-migration-candidates.json"))
    parser.add_argument("--mapping", type=Path, default=Path("config/ym-round-consolidation-mapping.json"))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-migration-symbol-index.json"))
    parser.add_argument("--cache", type=Path, default=Path(".dashi/round-stranded/ym-symbol-owner-cache.json"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    resolve = lambda value: value if value.is_absolute() else root / value
    cache_path = resolve(args.cache)
    manifest = source_stat_manifest(root)
    plan = json.loads(resolve(args.plan).read_text(encoding="utf-8"))
    candidates = json.loads(resolve(args.candidates).read_text(encoding="utf-8"))
    mapping = json.loads(resolve(args.mapping).read_text(encoding="utf-8"))
    wanted_names = {
        name for row in plan.get("rows", [])
        if row.get("status") == "mapping-incomplete"
        for name in row.get("used_names", [])
    }
    owners = None
    cache_hit = False
    if cache_path.is_file():
        try:
            cache = json.loads(cache_path.read_text(encoding="utf-8"))
            if cache.get("schema_version") == 2 and cache.get("source_stat_manifest") == {
                key: list(value) for key, value in manifest.items()
            }:
                owners = {
                    key: tuple(value) for key, value in cache.get("owners", {}).items()
                }
                cache_hit = True
        except (OSError, json.JSONDecodeError):
            owners = None
    if owners is None:
        owners = build_symbol_declarations(root, wanted_names)
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        cache_path.write_text(json.dumps({
            "schema_version": 2,
            "source_stat_manifest": {key: list(value) for key, value in manifest.items()},
            "owners": owners,
        }, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    report = build_symbol_report(
        root,
        plan,
        candidates,
        mapping,
        owners,
    )
    # Reuse the expensive owner index when the source tree is unchanged.
    report["cache_hit"] = cache_hit
    output = resolve(args.output)
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "mapping_incomplete_edge_count": report["mapping_incomplete_edge_count"],
        "evidence_counts": report["evidence_counts"],
        "unique_owner_candidate_count": report["unique_owner_candidate_count"],
        "output": str(output),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
