#!/usr/bin/env python3
from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

try:
    from scripts.agda_import_cone import strip_agda_comments
    from scripts.round_consolidation_ledger import is_historical_round_module
    from scripts.round_migration_plan import declared_names, parse_import_lines
except ModuleNotFoundError:
    from agda_import_cone import strip_agda_comments
    from round_consolidation_ledger import is_historical_round_module
    from round_migration_plan import declared_names, parse_import_lines


IGNORED_TREE_PARTS = {
    ".git", ".dashi", ".cache", ".venv", "__pycache__", "build", "dist",
}
DECL_START = re.compile(
    r"^(?P<name>[A-Za-z][A-Za-z0-9_']*)[ \t]*:|"
    r"^(?:record|data|postulate)[ \t]+(?P<decl>[A-Za-z][A-Za-z0-9_']*)\b"
)
DECL_NEXT = re.compile(
    r"^(?:[A-Za-z][A-Za-z0-9_']*[ \t]*:|(?:record|data|postulate|private|module)\b)"
)
IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_']*")
QUALIFIED = re.compile(r"\b([A-Za-z][A-Za-z0-9_']*)\.([A-Za-z][A-Za-z0-9_']*)\b")


def _module_name(path: Path, root: Path) -> str:
    return ".".join(path.relative_to(root).with_suffix("").parts)


def _source_paths(root: Path) -> list[Path]:
    return sorted(
        path for path in root.rglob("*.agda")
        if path.is_file() and not any(part in IGNORED_TREE_PARTS for part in path.parts)
    )


def _normalized(lines: list[str]) -> str:
    return "\n".join(" ".join(line.split()) for line in lines if line.strip())


def _signature_hash(lines: list[str]) -> str:
    signature: list[str] = []
    for line in lines:
        signature.append(line)
        if "=" in line or ":" in line and not line.rstrip().endswith(":"):
            break
    return hashlib.sha256(_normalized(signature).encode("utf-8")).hexdigest()


def _declaration_blocks(root: Path, path: Path, names: set[str]) -> dict[str, dict[str, Any]]:
    if not path.is_file():
        return {}
    lines = strip_agda_comments(path.read_text(encoding="utf-8")).splitlines()
    starts: dict[str, int] = {}
    for index, line in enumerate(lines):
        match = DECL_START.match(line)
        if not match:
            continue
        name = match.group("name") or match.group("decl")
        if name in names:
            starts.setdefault(name, index)
    result: dict[str, dict[str, Any]] = {}
    for name, start in starts.items():
        end = len(lines)
        for index in range(start + 1, len(lines)):
            line = lines[index]
            if line and not line[0].isspace() and DECL_NEXT.match(line):
                end = index
                break
        block = lines[start:end]
        normalized = _normalized(block)
        result[name] = {
            "name": name,
            "line": start + 1,
            "block_sha256": hashlib.sha256(normalized.encode("utf-8")).hexdigest(),
            "signature_sha256": _signature_hash(block),
            "normalized": normalized,
            "is_postulate": bool(re.match(r"^postulate\b", block[0])) if block else False,
        }
    return result


def _module_infos(root: Path, prefix: str) -> dict[str, dict[str, Any]]:
    infos: dict[str, dict[str, Any]] = {}
    for path in _source_paths(root):
        module = _module_name(path, root)
        if prefix and not module.startswith(prefix):
            continue
        text = strip_agda_comments(path.read_text(encoding="utf-8"))
        names = declared_names(path)
        info = {
            "module": module,
            "path": str(path.relative_to(root)),
            "historical": is_historical_round_module(module, path),
            "imports": parse_import_lines(path),
            "declarations": {name: None for name in names},
            "text": text,
        }
        info["declarations"].update(_declaration_blocks(root, path, set(names)))
        infos[module] = info
    for info in infos.values():
        local_names = set(info["declarations"])
        aliases_by_module = {
            item["module"]: set(_import_aliases(item)) for item in info["imports"]
        }
        for name in local_names:
            block = info["declarations"][name]
            if block is None:
                continue
            normalized = block.get("normalized", "")
            tokens = set(IDENTIFIER.findall(normalized))
            refs = sorted((tokens & local_names) - {name})
            qualified = set(QUALIFIED.findall(normalized))
            external_refs: set[tuple[str, str]] = set()
            for target_module, aliases in aliases_by_module.items():
                target = infos.get(target_module)
                if not target:
                    continue
                target_names = set(target["declarations"])
                for alias, target_name in qualified:
                    if alias in aliases and target_name in target_names:
                        external_refs.add((target_module, target_name))
            block["references"] = refs
            block["external_references"] = sorted(external_refs)
    return infos


def _import_aliases(item: dict[str, Any]) -> list[str]:
    aliases = [item["module"].rsplit(".", 1)[-1]]
    if item.get("alias"):
        aliases.append(item["alias"])
    return sorted(set(aliases))


def _used_names(text: str, source_names: set[str], item: dict[str, Any]) -> set[str]:
    body = "\n".join(
        line for line in text.splitlines()
        if not re.match(r"^\s*(?:open\s+)?import\s+", line) and not line.lstrip().startswith("module ")
    )
    used: set[str] = set()
    aliases = _import_aliases(item)
    for name in source_names:
        if any(re.search(rf"\b{re.escape(alias)}\.{re.escape(name)}\b", body) for alias in aliases):
            used.add(name)
            continue
        if item.get("open") and re.search(rf"\b{re.escape(name)}\b", body):
            used.add(name)
            continue
        if item.get("names") and name in item["names"] and re.search(rf"\b{re.escape(name)}\b", body):
            used.add(name)
    return used


def _terminal_owner(module: str, name: str, infos: dict[str, dict[str, Any]],
                    seen: set[str] | None = None) -> str:
    seen = seen or set()
    if module in seen:
        return module
    seen.add(module)
    info = infos.get(module)
    if not info:
        return module
    for item in info["imports"]:
        if "public" not in item.get("rest", ""):
            continue
        upstream = item["module"]
        upstream_info = infos.get(upstream)
        if not upstream_info or upstream_info["historical"]:
            continue
        if name in upstream_info["declarations"]:
            return _terminal_owner(upstream, name, infos, seen)
    return module


def _owner_evidence(root: Path, infos: dict[str, dict[str, Any]],
                    source_module: str, name: str) -> dict[str, Any]:
    source_info = infos.get(source_module, {})
    source_block = (source_info.get("declarations", {}).get(name) or {})
    raw_candidates = sorted(
        module for module, info in infos.items()
        if not info["historical"] and name in info["declarations"]
    )
    terminal_candidates = sorted(set(
        _terminal_owner(module, name, infos) for module in raw_candidates
    ))
    candidate_rows = []
    for module in terminal_candidates:
        target_block = (infos.get(module, {}).get("declarations", {}).get(name) or {})
        block_match = bool(
            source_block.get("block_sha256")
            and target_block.get("block_sha256")
            and source_block["block_sha256"] == target_block["block_sha256"]
        )
        signature_match = bool(
            source_block.get("signature_sha256")
            and target_block.get("signature_sha256")
            and source_block["signature_sha256"] == target_block["signature_sha256"]
        )
        if block_match:
            evidence = "exact-terminal-owner"
        elif signature_match:
            evidence = "signature-compatible-body-differs"
        else:
            evidence = "same-name-terminal-candidate"
        candidate_rows.append({
            "module": module,
            "evidence": evidence,
            "block_sha256": target_block.get("block_sha256"),
            "signature_sha256": target_block.get("signature_sha256"),
            "block_match": block_match,
            "signature_match": signature_match,
            "is_postulate": target_block.get("is_postulate", False),
            "references": target_block.get("references", []),
            "external_references": [
                f"{item[0]}.{item[1]}" for item in target_block.get("external_references", [])
            ],
        })
    if len(candidate_rows) == 1 and candidate_rows[0]["block_match"]:
        status = "exact-terminal-owner"
    elif len(candidate_rows) == 1:
        status = "terminal-owner-review"
    elif candidate_rows:
        status = "ambiguous-owner-review"
    else:
        status = "review-required"
    return {
        "name": name,
        "source": f"{source_module}.{name}",
        "source_line": source_block.get("line"),
        "source_block_sha256": source_block.get("block_sha256"),
        "source_signature_sha256": source_block.get("signature_sha256"),
        "source_references": source_block.get("references", []),
        "source_external_references": [
            f"{item[0]}.{item[1]}" for item in source_block.get("external_references", [])
        ],
        "candidates": candidate_rows,
        "terminal_owner_modules": terminal_candidates,
        "status": status,
        "strength_preserved": any(row["block_match"] or row["signature_match"] for row in candidate_rows),
    }


def _build_edges(root: Path, infos: dict[str, dict[str, Any]]) -> list[dict[str, Any]]:
    edges: list[dict[str, Any]] = []
    for module, info in sorted(infos.items()):
        if info["historical"]:
            continue
        for item in info["imports"]:
            source = infos.get(item["module"])
            if not source or not source["historical"]:
                continue
            source_names = set(source["declarations"])
            used = sorted(_used_names(info["text"], source_names, item))
            reasons: list[str] = []
            if item.get("open"):
                reasons.append("opened-namespace")
            if item.get("alias"):
                reasons.append("module-alias-scope")
            if "public" in item.get("rest", ""):
                reasons.append("facade-public-reexport")
            if not used:
                reasons.append("aggregate-or-unused-import")
            role = (
                "facade" if "facade-public-reexport" in reasons
                else "aggregate" if "aggregate-or-unused-import" in reasons
                else "terminal"
            )
            edges.append({
                "consumer": module,
                "consumer_path": info["path"],
                "line": item["line"],
                "historical_module": item["module"],
                "import_alias": item.get("alias"),
                "open_import": bool(item.get("open")),
                "using_names": list(item.get("names") or []),
                "used_names": used,
                "role": role,
                "context_hazard_reasons": sorted(set(reasons)),
                "mechanical_candidate": (
                    role == "terminal"
                    and not item.get("open")
                    and not (set(reasons) - {"module-alias-scope"})
                ),
            })
    return edges


class _Union:
    def __init__(self, values: list[tuple[str, str]]) -> None:
        self.parent = {value: value for value in values}

    def find(self, value: tuple[str, str]) -> tuple[str, str]:
        while self.parent[value] != value:
            self.parent[value] = self.parent[self.parent[value]]
            value = self.parent[value]
        return value

    def union(self, left: tuple[str, str], right: tuple[str, str]) -> None:
        self.parent[self.find(right)] = self.find(left)


def _topological_order(modules: set[str], infos: dict[str, dict[str, Any]]) -> list[str]:
    members = {module for module in modules if module in infos}
    indegree = {module: 0 for module in members}
    for module in members:
        for item in infos[module]["imports"]:
            if item["module"] in indegree:
                indegree[module] += 1
    ready = sorted(module for module, degree in indegree.items() if degree == 0)
    order: list[str] = []
    while ready:
        module = ready.pop(0)
        order.append(module)
        for candidate in sorted(members):
            if any(item["module"] == module for item in infos[candidate]["imports"]):
                indegree[candidate] -= 1
                if indegree[candidate] == 0:
                    ready.append(candidate)
                    ready.sort()
    return order if len(order) == len(members) else sorted(members)


def build_report(root: Path, prefix: str = "", focus: list[str] | None = None) -> dict[str, Any]:
    infos = _module_infos(root, prefix)
    edges = _build_edges(root, infos)
    declaration_owner_cache: dict[tuple[str, str], dict[str, Any]] = {}
    keys = sorted({
        (edge["historical_module"], name)
        for edge in edges for name in edge["used_names"]
    })
    union = _Union(keys)
    for module, name in keys:
        block = (infos.get(module, {}).get("declarations", {}).get(name) or {})
        for reference in block.get("references", []):
            other = (module, reference)
            if other in union.parent:
                union.union((module, name), other)
        for other in block.get("external_references", []):
            if tuple(other) in union.parent:
                union.union((module, name), tuple(other))
    groups: dict[tuple[str, str], list[tuple[str, str]]] = defaultdict(list)
    for key in keys:
        groups[union.find(key)].append(key)
    consumers_by_declaration: dict[tuple[str, str], list[dict[str, Any]]] = defaultdict(list)
    for edge in edges:
        for name in edge["used_names"]:
            consumers_by_declaration[(edge["historical_module"], name)].append(edge)
    bundles = []
    for representative in sorted(groups):
        declaration_keys = sorted(groups[representative])
        historical_module = representative[0]
        declarations = []
        for module, name in declaration_keys:
            cache_key = (module, name)
            if cache_key not in declaration_owner_cache:
                declaration_owner_cache[cache_key] = _owner_evidence(root, infos, module, name)
            evidence = declaration_owner_cache[cache_key]
            declarations.append({
                **evidence,
                "consumers": [
                    {
                        "consumer": edge["consumer"],
                        "consumer_path": edge["consumer_path"],
                        "line": edge["line"],
                        "role": edge["role"],
                    }
                    for edge in consumers_by_declaration.get(cache_key, [])
                ],
            })
        edge_rows = []
        seen_edges: set[tuple[str, str, int]] = set()
        for declaration in declarations:
            for edge in consumers_by_declaration.get((historical_module, declaration["name"]), []):
                key = (edge["consumer"], edge["historical_module"], edge["line"])
                if key in seen_edges:
                    continue
                seen_edges.add(key)
                edge_rows.append(edge)
        terminal_candidates = sorted({
            edge["consumer"] for edge in edge_rows if edge["role"] == "terminal"
        })
        facade_candidates = sorted({
            edge["consumer"] for edge in edge_rows if edge["role"] != "terminal"
        })
        owner_sets = [set(item["terminal_owner_modules"]) for item in declarations]
        consensus_owner = None
        if owner_sets and all(len(items) == 1 for items in owner_sets) and len(set.union(*owner_sets)) == 1:
            consensus_owner = next(iter(owner_sets[0]))
        owner_modules = sorted(set.union(*owner_sets)) if owner_sets else []
        dependency_modules = set(owner_modules) | set(terminal_candidates)
        if all(item["status"] == "exact-terminal-owner" for item in declarations) and consensus_owner:
            decision = "reuse-existing-terminal-owner"
        elif terminal_candidates and all(
            item["status"] in {"exact-terminal-owner", "terminal-owner-review"}
            for item in declarations
        ):
            decision = "inline-bundle-into-terminal-recipient"
        else:
            decision = "recipient-review-required"
        bundles.append({
            "bundle_id": f"{historical_module}#{declaration_keys[0][1]}",
            "historical_module": historical_module,
            "source_path": infos.get(historical_module, {}).get("path"),
            "declarations": declarations,
            "declaration_count": len(declarations),
            "consumers": edge_rows,
            "terminal_recipient_candidates": terminal_candidates,
            "facade_or_aggregate_candidates": facade_candidates,
            "terminal_owner_modules": owner_modules,
            "owner_consensus": consensus_owner,
            "recipient_decision": decision,
            "dependency_order": _topological_order(dependency_modules, infos),
            "deletion_authorized": False,
            "verification_required": True,
        })
    recipient_frontier: dict[str, dict[str, Any]] = {}
    for edge in edges:
        if edge["role"] != "terminal":
            continue
        row = recipient_frontier.setdefault(edge["consumer"], {
            "module": edge["consumer"],
            "path": edge["consumer_path"],
            "role": "terminal",
            "historical_modules": set(),
            "declaration_keys": set(),
            "bundle_ids": set(),
            "facade_edges": 0,
            "aggregate_edges": 0,
        })
        row["historical_modules"].add(edge["historical_module"])
        row["declaration_keys"].update(
            (edge["historical_module"], name) for name in edge["used_names"]
        )
    for bundle in bundles:
        for consumer in bundle["terminal_recipient_candidates"]:
            if consumer in recipient_frontier:
                recipient_frontier[consumer]["bundle_ids"].add(bundle["bundle_id"])
    for edge in edges:
        if edge["role"] in {"facade", "aggregate"} and edge["consumer"] in recipient_frontier:
            key = "facade_edges" if edge["role"] == "facade" else "aggregate_edges"
            recipient_frontier[edge["consumer"]][key] += 1
    recipient_rows = []
    for module, row in sorted(recipient_frontier.items()):
        owner_modules = sorted(set.union(*[
            set(declaration["terminal_owner_modules"])
            for declaration in [
                {
                    "terminal_owner_modules": declaration_owner_cache[key]["terminal_owner_modules"]
                }
                for key in row["declaration_keys"]
                if key in declaration_owner_cache
            ]
        ])) if row["declaration_keys"] else []
        recipient_rows.append({
            **row,
            "historical_modules": sorted(row["historical_modules"]),
            "declaration_keys": sorted(f"{module}.{name}" for module, name in row["declaration_keys"]),
            "bundle_ids": sorted(row["bundle_ids"]),
            "terminal_owner_modules": owner_modules,
            "status": (
                "terminal-recipient-candidate"
                if row["facade_edges"] == 0 and owner_modules
                else "terminal-consumer-review-required"
            ),
        })
    focus_by_module = {row["module"]: row for row in recipient_rows}
    focus_rows = []
    for module in focus or []:
        row = focus_by_module.get(module)
        focus_rows.append({
            "module": module,
            "status": row["status"] if row else "missing-or-not-terminal",
            "declaration_count": len(row["declaration_keys"]) if row else 0,
            "historical_module_count": len(row["historical_modules"]) if row else 0,
            "terminal_owner_modules": row["terminal_owner_modules"] if row else [],
            "bundle_ids": row["bundle_ids"] if row else [],
        })
    false_recipients = sorted(
        {
            (edge["consumer"], edge["historical_module"])
            for edge in edges if edge["role"] in {"facade", "aggregate"}
        }
    )
    summary = {
        "modules_scanned": len(infos),
        "historical_modules_scanned": sum(info["historical"] for info in infos.values()),
        "live_historical_modules": len({edge["historical_module"] for edge in edges}),
        "live_import_edges": len(edges),
        "terminal_edges": sum(edge["role"] == "terminal" for edge in edges),
        "facade_edges": sum(edge["role"] == "facade" for edge in edges),
        "aggregate_edges": sum(edge["role"] == "aggregate" for edge in edges),
        "declaration_edges": len(keys),
        "connected_bundles": len(bundles),
        "terminal_recipients": sum(row["status"] == "terminal-recipient-candidate" for row in recipient_rows),
        "recipient_review_rows": sum(row["status"] != "terminal-recipient-candidate" for row in recipient_rows),
        "false_recipient_pairs": len(false_recipients),
        "exact_owner_bundles": sum(bundle["recipient_decision"] == "reuse-existing-terminal-owner" for bundle in bundles),
        "inline_bundles": sum(bundle["recipient_decision"] == "inline-bundle-into-terminal-recipient" for bundle in bundles),
        "review_bundles": sum(bundle["recipient_decision"] == "recipient-review-required" for bundle in bundles),
        "deletion_authorized": False,
    }
    return {
        "schema_version": 1,
        "purpose": "fail-closed live declaration graph discovery and reconciled mathematical frontier",
        "scope_prefix": prefix,
        "sources": {
            "agda_sources": "current repository .agda files",
            "mapping_file_used": False,
        },
        "policy": {
            "mapping_is_discovery_output": True,
            "declaration_graph_drives_recipients": True,
            "no_duplicate_proof_owners": True,
            "no_deletion_authorization": True,
            "kernel_verification_required": True,
            "checkpoint_rollback_required_before_retirement": True,
        },
        "summary": summary,
        "bundles": bundles,
        "recipient_frontier": recipient_rows,
        "focus_recipients": focus_rows,
        "false_recipient_pairs": [
            {"consumer": consumer, "historical_module": module}
            for consumer, module in false_recipients
        ],
    }


def markdown(report: dict[str, Any]) -> str:
    summary = report["summary"]
    lines = [
        "# Live declaration graph migration frontier",
        "",
        "> Generated by `scripts/round_migration_graph_discovery.py`. This is discovery evidence, not proof authority.",
        "",
        f"- Scope prefix: `{report['scope_prefix'] or '(all modules)'}`",
        f"- Modules scanned: **{summary['modules_scanned']}**",
        f"- Live historical modules: **{summary['live_historical_modules']}**",
        f"- Live import edges: **{summary['live_import_edges']}** (terminal **{summary['terminal_edges']}**, facade **{summary['facade_edges']}**, aggregate **{summary['aggregate_edges']}**)",
        f"- Declaration edges: **{summary['declaration_edges']}**",
        f"- Connected bundles: **{summary['connected_bundles']}**",
        f"- Terminal recipient candidates: **{summary['terminal_recipients']}**; review rows: **{summary['recipient_review_rows']}**",
        f"- False recipient pairs: **{summary['false_recipient_pairs']}**",
        f"- Bundle actions: reuse **{summary['exact_owner_bundles']}**, inline **{summary['inline_bundles']}**, review **{summary['review_bundles']}**",
        "- Deletion authorized: **false**",
        "",
        "## Recipient frontier",
        "",
        "| Recipient | Declarations | Historical modules | Terminal owners | Status |",
        "|---|---:|---:|---|---|",
    ]
    for row in report["recipient_frontier"]:
        lines.append(
            f"| `{row['module']}` | {len(row['declaration_keys'])} | "
            f"{len(row['historical_modules'])} | {', '.join(f'`{item}`' for item in row['terminal_owner_modules']) or '—'} | "
            f"{row['status']} |"
        )
    if report["focus_recipients"]:
        lines += ["", "## Focus recipients", "", "| Recipient | Declarations | Historical modules | Status |", "|---|---:|---:|---|"]
        for row in report["focus_recipients"]:
            lines.append(
                f"| `{row['module']}` | {row['declaration_count']} | "
                f"{row['historical_module_count']} | {row['status']} |"
            )
    lines += ["", "## Connected bundles", "", "| Bundle | Declarations | Decision | Deletion |", "|---|---:|---|---|"]
    for bundle in report["bundles"]:
        lines.append(
            f"| `{bundle['bundle_id']}` | {bundle['declaration_count']} | "
            f"{bundle['recipient_decision']} | {'authorized' if bundle['deletion_authorized'] else 'blocked'} |"
        )
    lines += [
        "",
        "## Gate",
        "",
        "Recipient selection is derived from live declaration use, owner consensus, and terminal import role. Mapping data is an output for review. No bundle is retired until consumers are rewired, the sanctioned Agda check passes, and checkpoint rollback material is retained.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--prefix", default="")
    parser.add_argument("--focus", nargs="*", default=[])
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-graph-discovery.json"))
    parser.add_argument("--markdown-output", type=Path, default=Path("Docs/physics/YMClayLiveDeclarationGraphFrontier20261130.md"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    report = build_report(root, args.prefix, args.focus)
    output = root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    markdown_output = root / args.markdown_output
    markdown_output.parent.mkdir(parents=True, exist_ok=True)
    markdown_output.write_text(markdown(report), encoding="utf-8")
    print(json.dumps({
        "summary": report["summary"],
        "output": str(output),
        "markdown_output": str(markdown_output),
    }, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
