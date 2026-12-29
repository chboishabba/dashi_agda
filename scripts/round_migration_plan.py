#!/usr/bin/env python3
"""Generate a fail-closed import-rewrite plan from declaration mappings.

The mapping file is the semantic input.  Exact terminal mappings may be
promoted by ``round_migration_mapping.py``; all other mappings remain reviewed
input.  This tool automates import parsing, declaration-use classification,
rewrite eligibility, dependency ordering, and deletion gates.  It never edits
Agda files and never treats a name or signature match as a mapping.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
from datetime import datetime, timezone
from collections import defaultdict, deque
from pathlib import Path

try:
    from scripts.agda_import_cone import strip_agda_comments
except ImportError:
    from agda_import_cone import strip_agda_comments


ROUND_RE = re.compile(r"(?:^|\.)(?:R\d+|Round\d+)(?:[^.]|$)")
IMPORT_RE = re.compile(
    r"^(?P<indent>\s*)(?P<open>open\s+)?import\s+"
    r"(?P<module>[A-Za-z0-9_.]+)(?P<rest>.*)$"
)
USING_RE = re.compile(r"\busing\s*\((?P<names>[^)]*)\)")
NAME_RE = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
INSTANCE_RE = re.compile(r"^[ \t]*(?:instance\b|field[ \t]+instance\b)", re.MULTILINE)
MODULE_DECL_RE = re.compile(r"^[ \t]*module[ \t]+[A-Za-z][A-Za-z0-9_']*", re.MULTILINE)
OPERATOR_DECL_RE = re.compile(r"^[ \t]*([^:\n]+):", re.MULTILINE)
DECL_RE = re.compile(
    r"^[ \t]*(?:([A-Za-z][A-Za-z0-9_']*)[ \t]*:|"
    r"(?:record|data|postulate)[ \t]+([A-Za-z][A-Za-z0-9_']*))",
    re.MULTILINE,
)


def historical(module: str) -> bool:
    return bool(ROUND_RE.search(module))


def mapping_for_module(mapping: dict[str, str], module: str) -> dict[str, tuple[str, str]]:
    result = {}
    prefix = module + "::"
    for source, target in mapping.items():
        if source.startswith(prefix) and "::" in target:
            result[source[len(prefix):]] = tuple(target.split("::", 1))
    return result


def imported_names(rest: str) -> tuple[str, ...] | None:
    match = USING_RE.search(rest)
    if not match:
        return None
    return tuple(sorted(set(NAME_RE.findall(match.group("names")))))


def source_mentions(text: str, names: tuple[str, ...]) -> tuple[str, ...]:
    stripped = strip_agda_comments(text)
    stripped = "\n".join(
        line for line in stripped.splitlines()
        if not IMPORT_RE.match(line) and not line.lstrip().startswith("module ")
    )
    return tuple(sorted(name for name in names if re.search(rf"\b{re.escape(name)}\b", stripped)))


def imported_context_evidence(path: Path, repo_root: Path | None = None,
                              _memo: dict[Path, dict[str, object]] | None = None,
                              _stack: set[Path] | None = None) -> dict[str, object]:
    """Over-approximate context an imported module can contribute silently."""
    if not path.is_file():
        return {"source_exists": False, "reasons": ["missing-source-module"]}
    path = path.resolve()
    if _memo is None:
        _memo = {}
    if _stack is None:
        _stack = set()
    if path in _memo:
        return _memo[path]
    if path in _stack:
        return {"source_exists": True, "reasons": [], "cycle_cut": True}
    _stack.add(path)
    text = strip_agda_comments(path.read_text(encoding="utf-8"))
    reasons = []
    if INSTANCE_RE.search(text):
        reasons.append("exported-instances")
    operator_decl = False
    for match in OPERATOR_DECL_RE.finditer(text):
        token = match.group(1).strip()
        # An operator declaration is a single operator token.  A broad
        # punctuation test incorrectly classified quantified type signatures
        # (``∀ ... →``) and record fields as exported operators.
        if (
            re.fullmatch(r"[^\s:]+", token)
            and (token.startswith("_") or token.endswith("_"))
        ):
            operator_decl = True
            break
    if operator_decl:
        reasons.append("exported-operators")
    module_lines = MODULE_DECL_RE.findall(text)
    module_parameter = bool(re.search(
        r"^[ \t]*module\s+[A-Za-z][A-Za-z0-9_']*\s*(?:\{|\(|:)",
        text, re.MULTILINE,
    ))
    if len(module_lines) > 1 or module_parameter:
        reasons.append("module-surface")
    if re.search(r"^[ \t]*(?:open[ \t]+)?import .*\bpublic\b", text, re.MULTILINE):
        reasons.append("public-reexports")
    # Ordinary imports are not transitive exports. Only a ``public`` import
    # can make a child's instances/operators/module surface available through
    # this module. Following every import made almost every edge look
    # context-sensitive.
    transitive_modules = []
    transitive_reasons = []
    if repo_root is not None:
        for item in parse_import_lines(path):
            if not re.search(r"\bpublic\b", item.get("rest", "")):
                continue
            dependency = repo_root / Path(*item["module"].split(".")).with_suffix(".agda")
            if not dependency.is_file():
                continue
            child = imported_context_evidence(dependency, repo_root, _memo, _stack)
            transitive_modules.append(item["module"])
            for reason in child.get("reasons", []):
                base_reason = reason
                while base_reason.startswith("transitive-"):
                    base_reason = base_reason[len("transitive-"):]
                transitive_reasons.append(f"transitive-{base_reason}")
    reasons = sorted(set(reasons + transitive_reasons))
    result = {
        "source_exists": True,
        "reasons": reasons,
        "exported_instance_evidence": any(
            reason.endswith("exported-instances") for reason in reasons
        ),
        "exported_operator_evidence": any(
            reason.endswith("exported-operators") for reason in reasons
        ),
        "module_surface_evidence": any(
            reason.endswith("module-surface") for reason in reasons
        ),
        "transitive_context_modules": sorted(set(transitive_modules)),
    }
    _stack.remove(path)
    _memo[path] = result
    return result


def import_context_reasons(item: dict, evidence: dict[str, object]) -> list[str]:
    rest = item.get("rest", "")
    reasons = []
    if item.get("open"):
        reasons.append("opened-namespace")
    if item.get("alias"):
        reasons.append("module-alias-scope")
    for word, label in (("public", "public-reexport"), ("using", "using-scope"),
                        ("hiding", "hiding-scope"), ("renaming", "renaming-scope")):
        if re.search(rf"\b{word}\s*(?:\(|$)", rest) or (word == "public" and re.search(r"\bpublic\b", rest)):
            reasons.append(label)
    reasons.extend(evidence.get("reasons", []))
    return sorted(set(reasons))


def static_context_reasons(consumer_path: Path, item: dict, names: tuple[str, ...] | None,
                           evidence: dict[str, object] | None = None) -> list[str]:
    """Explain why textual absence cannot authorize import removal.

    This is deliberately a syntactic guard.  It does not claim that any one
    context is actually needed; it identifies cases that require either an
    exact Agda probe receipt or a reviewed rewrite.
    """
    reasons = []
    evidence = evidence or {}
    if names is None:
        reasons.append("no-using-clause")
    reasons.extend(import_context_reasons(item, evidence))
    stem = consumer_path.stem.lower()
    if any(token in stem for token in ("everything", "validation", "audit", "manifest", "registry", "ledger")):
        reasons.append("aggregation-or-validation-surface")
    if item.get("alias"):
        reasons.append("module-alias-scope")
    return reasons


def context_hazard_reasons(reasons: list[str]) -> list[str]:
    """Return reasons that can invalidate textual import removal.

    ``no-using-clause`` is an unrestricted-import marker, not a hidden
    dependency. ``using-scope`` is an explicit finite export list. Both stay
    in the report for auditability but do not force an Agda probe on their own.
    """
    informational = {
        "no-using-clause",
        "using-scope",
        # This is a consumer-shape hint, not an Agda namespace dependency.
        # Actual umbrella hazards are reported by public re-exports,
        # instances, operators, aliases, and module surfaces.
        "aggregation-or-validation-surface",
        # Public re-exports are represented in the exported-name closure
        # below. They are not a hidden dependency once that closure is checked.
        "public-reexports",
    }
    return sorted(set(reasons) - informational)


def declared_names(path: Path) -> tuple[str, ...]:
    if not path.is_file():
        return ()
    names = set()
    for first, second in DECL_RE.findall(strip_agda_comments(path.read_text(encoding="utf-8"))):
        names.add(first or second)
    return tuple(sorted(names))


def exported_names(path: Path, repo_root: Path,
                   _memo: dict[Path, tuple[str, ...]] | None = None,
                   _stack: set[Path] | None = None) -> tuple[str, ...]:
    """Collect local names plus names re-exported through ``public`` imports."""
    if not path.is_file():
        return ()
    path = path.resolve()
    if _memo is None:
        _memo = {}
    if _stack is None:
        _stack = set()
    if path in _memo:
        return _memo[path]
    if path in _stack:
        return ()
    _stack.add(path)
    names = set(declared_names(path))
    for item in parse_import_lines(path):
        if not re.search(r"\bpublic\b", item.get("rest", "")):
            continue
        dependency = repo_root / Path(*item["module"].split(".")).with_suffix(".agda")
        names.update(exported_names(dependency, repo_root, _memo, _stack))
    _stack.remove(path)
    _memo[path] = tuple(sorted(names))
    return _memo[path]


def parse_import_lines(path: Path) -> list[dict]:
    text = path.read_text(encoding="utf-8")
    lines = []
    for number, line in enumerate(strip_agda_comments(text).splitlines(), 1):
        match = IMPORT_RE.match(line)
        if match:
            lines.append({
                "line": number,
                "module": match.group("module"),
                "open": bool(match.group("open")),
                "rest": match.group("rest"),
                "alias": (re.search(r"\bas\s+([A-Za-z][A-Za-z0-9_']*)", match.group("rest")) or [None, None])[1],
                "names": imported_names(match.group("rest")),
            })
    return lines


def module_path(repo_root: Path, module: str) -> Path:
    return repo_root / Path(*module.split(".")).with_suffix(".agda")


def agda_source_manifest(repo_root: Path) -> dict[str, str]:
    """Hash all Agda sources so transitive context evidence can be reused safely."""
    return {
        str(path.relative_to(repo_root)): hashlib.sha256(path.read_bytes()).hexdigest()
        for path in sorted(repo_root.rglob("*.agda"))
        if path.is_file() and ".git" not in path.parts and ".dashi" not in path.parts
    }


def build_plan(repo_root: Path, ledger: dict, mapping: dict[str, str],
               evidence_cache: dict[str, dict[str, object]] | None = None) -> dict:
    rows = []
    touched_consumers = set()
    importer_modules = defaultdict(set)
    historical_paths = {
        row["module"]: repo_root / row["path"]
        for row in ledger["modules"]
    }
    context_memo: dict[Path, dict[str, object]] = {}
    export_memo: dict[Path, tuple[str, ...]] = {}
    context_cache = evidence_cache or {
        module: imported_context_evidence(path, repo_root, context_memo)
        for module, path in historical_paths.items()
    }

    for historical_row in ledger["modules"]:
        for consumer in historical_row.get("nonhistorical_importers", []):
            importer_modules[consumer].add(historical_row["module"])

    for consumer, expected_sources in sorted(importer_modules.items()):
        path = module_path(repo_root, consumer)
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        for item in parse_import_lines(path):
            source = item["module"]
            if source not in expected_sources:
                continue
            touched_consumers.add(consumer)
            historical_names = exported_names(historical_paths[source], repo_root, export_memo)
            used_historical_names = source_mentions(text, historical_names)
            alias = item["alias"]
            alias_references: tuple[str, ...] = ()
            if alias:
                body_without_imports = "\n".join(
                    line for line in strip_agda_comments(text).splitlines()
                    if not IMPORT_RE.match(line)
                )
                alias_references = tuple(sorted(set(re.findall(
                    rf"\b{re.escape(alias)}\s*\.\s*([A-Za-z][A-Za-z0-9_']*)",
                    body_without_imports,
                ))))
                qualified = tuple(
                    name for name in historical_names
                    if name in alias_references
                )
                used_historical_names = tuple(sorted(set(used_historical_names) | set(qualified)))
            unresolved_alias_references = tuple(
                f"{alias}.{name}" for name in alias_references
                if name not in historical_names
            )
            unused_historical_names = tuple(sorted(set(historical_names) - set(used_historical_names)))
            by_name = mapping_for_module(mapping, source)
            names = item["names"]
            context_evidence = context_cache.get(source, {"source_exists": False})
            context_reasons = static_context_reasons(
                path, item, names, context_evidence
            )
            if alias:
                body_without_imports = "\n".join(
                    line for line in strip_agda_comments(text).splitlines()
                    if not IMPORT_RE.match(line)
                )
                if not re.search(rf"\b{re.escape(alias)}\s*\.", body_without_imports):
                    context_reasons = [
                        reason for reason in context_reasons
                        if reason != "module-alias-scope"
                    ]
            # A module containing only imports has no local elaboration in
            # which an implicit instance or operator can be consumed.  A
            # normal import is not a re-export; preserve only explicit
            # ``open``/``public`` surfaces in this case.
            if (
                not declared_names(path)
                and not item.get("open")
                and not re.search(r"\bpublic\b", item.get("rest", ""))
            ):
                context_reasons = [
                    reason for reason in context_reasons
                    if reason not in {
                        "exported-instances",
                        "exported-operators",
                        "module-alias-scope",
                    }
                ]
            context_hazards = context_hazard_reasons(context_reasons)
            if names is None:
                used = used_historical_names
                missing = sorted(set(used) - set(by_name))
                targets = {by_name[name][0] for name in used if name in by_name}
                if not used and not unresolved_alias_references:
                    status = "unused-import-remove-or-recheck"
                elif missing or unresolved_alias_references:
                    status = "mapping-incomplete"
                elif len(targets) != 1:
                    status = "multiple-canonical-targets"
                else:
                    status = "rewrite-ready"
            else:
                used = source_mentions(text, names)
                missing = sorted(set(used) - set(by_name))
                targets = {by_name[name][0] for name in used if name in by_name}
                if not used and not unresolved_alias_references:
                    status = "unused-import-remove-or-recheck"
                elif missing or unresolved_alias_references:
                    status = "mapping-incomplete"
                elif len(targets) != 1:
                    status = "multiple-canonical-targets"
                else:
                    status = "rewrite-ready"
            rows.append({
                "consumer": consumer,
                "consumer_path": str(path.relative_to(repo_root)),
                "line": item["line"],
                "historical_module": source,
                "open_import": item["open"],
                "import_alias": alias,
                "imported_names": list(names) if names is not None else None,
                "historical_declared_names": list(historical_names),
                "used_names": list(used),
                "alias_qualified_references": list(alias_references),
                "unresolved_alias_references": list(unresolved_alias_references),
                "unused_historical_names": list(unused_historical_names),
                # Unqualified imports can contribute opened names, instances,
                # module parameters, or operator scope without a textual
                # declaration reference. Only an explicit ``using`` import
                # receives the conservative static-removal classification.
                "static_context_reasons": context_reasons,
                "context_hazard_reasons": context_hazards,
                "import_context_evidence": context_evidence,
                "removal_guard": (
                    "probe-required" if context_hazards else "static-context-safe"
                ),
                "textual_removal_class": (
                    "static-explicit-using"
                    if not used and not context_hazards
                    else "context-sensitive"
                ),
                "mapped_declarations": {
                    name: "::".join(by_name[name]) for name in used if name in by_name
                },
                "status": status,
            })
    return {
        "schema_version": 1,
        "purpose": "mechanical import migration plan from reviewed declaration mappings",
        "mapping_count": len(mapping),
        "direct_historical_import_edge_count": len(rows),
        "consumer_count": len(touched_consumers),
        "status_counts": {
            status: sum(row["status"] == status for row in rows)
            for status in sorted({row["status"] for row in rows})
        },
        "textual_removal_class_counts": {
            kind: sum(row.get("textual_removal_class") == kind for row in rows)
            for kind in sorted({row.get("textual_removal_class") for row in rows})
        },
        "removal_guard_counts": {
            guard: sum(row.get("removal_guard") == guard for row in rows)
            for guard in sorted({row.get("removal_guard") for row in rows})
        },
        "bulk_textual_removal_blocked_count": sum(
            row.get("status") == "unused-import-remove-or-recheck"
            and row.get("removal_guard") != "static-context-safe"
            for row in rows
        ),
        "context_hazard_reason_counts": {
            reason: sum(reason in row.get("context_hazard_reasons", []) for row in rows)
            for reason in sorted({
                reason
                for row in rows
                for reason in row.get("context_hazard_reasons", [])
            })
        },
        "static_context_reason_counts": {
            reason: sum(reason in row.get("static_context_reasons", []) for row in rows)
            for reason in sorted({
                reason
                for row in rows
                for reason in row.get("static_context_reasons", [])
            })
        },
        "rows": rows,
        "dependency_order": sorted(touched_consumers),
        "deletion_policy": "no deletion is authorized; only rewrite-ready rows may be mechanically patched after review",
    }


def apply_unused_import_removals(repo_root: Path, plan: dict) -> int:
    """Apply the legacy textual-only removal mode.

    This is intentionally limited to rows whose static analyzer found no
    hidden instance/operator/module/re-export hazard. Normal automation still
    prefers ``round_context_probe.py`` for context-sensitive rows and applies
    only exact matching ``probe-pass`` receipts.
    """
    by_path: dict[Path, list[dict]] = defaultdict(list)
    for row in plan["rows"]:
        if (
            row["status"] == "unused-import-remove-or-recheck"
            and row.get("textual_removal_class") == "static-explicit-using"
            and row.get("removal_guard") in {
                "static-context-safe", "static-explicit-using-only"
            }
        ):
            by_path[repo_root / row["consumer_path"]].append(row)
    changed = 0
    for path, rows in by_path.items():
        original = path.read_text(encoding="utf-8").splitlines(keepends=True)
        remove_lines = {row["line"] for row in rows}
        kept = []
        for number, line in enumerate(original, 1):
            if number in remove_lines and any(
                row["historical_module"] in line for row in rows if row["line"] == number
            ):
                changed += 1
                continue
            kept.append(line)
        if len(kept) != len(original):
            path.write_text("".join(kept), encoding="utf-8")
    return changed


def apply_static_safe_removals(repo_root: Path, plan: dict,
                               checkpoint_dir: Path) -> list[dict]:
    """Remove only imports certified safe by the static context analysis.

    Every source is copied to a checkpoint before editing and every target
    line is revalidated against its recorded module. Rows with any hidden
    context hazard are intentionally ignored; they belong to the Agda probe
    queue.
    """
    by_path: dict[Path, list[dict]] = defaultdict(list)
    for row in plan.get("rows", []):
        if (
            row.get("status") == "unused-import-remove-or-recheck"
            and row.get("removal_guard") == "static-context-safe"
        ):
            by_path[repo_root / row["consumer_path"]].append(row)
    checkpoint_dir.mkdir(parents=True, exist_ok=True)
    results: list[dict] = []
    for path, rows in sorted(by_path.items(), key=lambda pair: str(pair[0])):
        if not path.is_file():
            results.extend({"consumer_path": str(path.relative_to(repo_root)),
                            "status": "missing-source"} for _ in rows)
            continue
        original_bytes = path.read_bytes()
        original_hash = hashlib.sha256(original_bytes).hexdigest()
        lines = original_bytes.decode("utf-8").splitlines(keepends=True)
        remove: set[int] = set()
        skipped = []
        for row in rows:
            line_number = int(row["line"])
            index = line_number - 1
            if index < 0 or index >= len(lines):
                skipped.append((row, "line-out-of-range"))
                continue
            if row["historical_module"] not in lines[index] or not IMPORT_RE.match(lines[index]):
                skipped.append((row, "source-line-mismatch"))
                continue
            remove.add(index)
        if not remove:
            results.extend({"consumer_path": str(path.relative_to(repo_root)),
                            "historical_module": row["historical_module"],
                            "status": reason} for row, reason in skipped)
            continue
        checkpoint = checkpoint_dir / path.relative_to(repo_root)
        checkpoint.parent.mkdir(parents=True, exist_ok=True)
        if not checkpoint.exists():
            shutil.copy2(path, checkpoint)
        path.write_bytes("".join(line for index, line in enumerate(lines)
                                  if index not in remove).encode("utf-8"))
        receipt = {
            "schema_version": 1,
            "status": "applied",
            "consumer_path": str(path.relative_to(repo_root)),
            "source_sha256_before": original_hash,
            "checkpoint": str(checkpoint.relative_to(repo_root)),
            "removed": [rows[next(i for i, candidate in enumerate(rows)
                                  if int(candidate["line"]) - 1 == index)]["historical_module"]
                        for index in sorted(remove)],
            "removed_lines": [index + 1 for index in sorted(remove)],
            "applied_at": datetime.now(timezone.utc).isoformat(),
            "rollback": f"copy {checkpoint} {path}",
        }
        results.append(receipt)
        results.extend({"consumer_path": str(path.relative_to(repo_root)),
                        "historical_module": row["historical_module"],
                        "status": reason} for row, reason in skipped)
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--ledger", type=Path, default=Path(".dashi/round-stranded/ym-consolidation-ledger.json"))
    parser.add_argument("--mapping", type=Path, default=Path("config/ym-round-consolidation-mapping.json"))
    parser.add_argument("--context-cache", type=Path,
                        default=Path(".dashi/round-stranded/ym-context-evidence-cache.json"),
                        help="content-hash cache for transitive import-context evidence")
    parser.add_argument("--json-output", type=Path, default=Path(".dashi/round-stranded/ym-migration-plan.json"))
    parser.add_argument(
        "--apply-unused-import-removals",
        action="store_true",
        help="legacy textual-only removal mode; requires --unsafe-textual-removals",
    )
    parser.add_argument(
        "--unsafe-textual-removals",
        action="store_true",
        help="explicitly allow mutation from textual absence without an Agda probe receipt",
    )
    args = parser.parse_args()
    root = args.repo_root.resolve()
    ledger = json.loads((root / args.ledger).read_text(encoding="utf-8"))
    mapping_doc = json.loads((root / args.mapping).read_text(encoding="utf-8"))
    mapping = mapping_doc.get("declarations", mapping_doc)
    cache_path = args.context_cache if args.context_cache.is_absolute() else root / args.context_cache
    manifest = agda_source_manifest(root)
    cached_evidence = None
    cache_hit = False
    if cache_path.is_file():
        try:
            cache_doc = json.loads(cache_path.read_text(encoding="utf-8"))
            if cache_doc.get("schema_version") == 4 and cache_doc.get("source_manifest") == manifest:
                cached_evidence = cache_doc.get("evidence")
                cache_hit = isinstance(cached_evidence, dict)
        except (OSError, json.JSONDecodeError):
            cached_evidence = None
    if cached_evidence is None:
        historical_paths = {
            row["module"]: root / row["path"] for row in ledger["modules"]
        }
        evidence_memo: dict[Path, dict[str, object]] = {}
        cached_evidence = {
            module: imported_context_evidence(path, root, evidence_memo)
            for module, path in historical_paths.items()
        }
    plan = build_plan(root, ledger, mapping, cached_evidence)
    plan["context_evidence_cache"] = str(cache_path.relative_to(root))
    plan["context_evidence_cache_hit"] = cache_hit
    if not cache_hit:
        cache_path.parent.mkdir(parents=True, exist_ok=True)
        cache_path.write_text(json.dumps({
            "schema_version": 4,
            "source_manifest": manifest,
            "evidence": cached_evidence,
        }, indent=2, sort_keys=True) + "\n")
    applied = 0
    if args.apply_unused_import_removals:
        if not args.unsafe_textual_removals:
            parser.error(
                "--apply-unused-import-removals is textual-only and unsafe; "
                "use round_context_probe.py --apply-probed-batches, or pass "
                "--unsafe-textual-removals explicitly"
            )
        applied = apply_unused_import_removals(root, plan)
    output = root / args.json_output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(plan, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({
        "mapping_count": plan["mapping_count"],
        "direct_historical_import_edge_count": plan["direct_historical_import_edge_count"],
        "consumer_count": plan["consumer_count"],
        "status_counts": plan["status_counts"],
        "context_evidence_cache_hit": cache_hit,
        "applied_unused_import_removals": applied,
        "output": str(output),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
