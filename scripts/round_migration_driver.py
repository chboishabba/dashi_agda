#!/usr/bin/env python3
"""Run the mechanical historical-R migration lifecycle.

This is the orchestration surface for discovery, classification, exact probe
receipt application, and report regeneration. It never chooses theorem
recipients, invokes Agda, or directly destroys historical files. Its deletion
stage only moves a statically closed island into a hash-checked quarantine.
Agda checks belong in
``round_context_probe.py`` (or the sanctioned external worker), whose exact
``probe-pass`` receipts are the only source edits this driver will apply.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path


def _run(root: Path, args: list[str]) -> None:
    subprocess.run([sys.executable, *args], cwd=root, check=True)


# Search hygiene is independent of theorem migration and Agda verification.
SEARCH_FILTER = "# BEGIN historical round search filter\n# Search-only: historical iteration files remain valid Agda sources.\n# Use rg --no-ignore -g '*.agda' PATTERN DASHI for historical searches.\nDASHI/**/*Round[0-9]*.agda\nDASHI/**/R[0-9][0-9][0-9]*.agda\nDASHI/**/*R[0-9][0-9][0-9]Exact.agda\nDASHI/**/*R[0-9][0-9][0-9][0-9]Exact.agda\n# END historical round search filter\n"


def tidy_search(root: Path) -> list[str]:
    """Keep default search filters in sync without moving or editing proof files."""
    start = "# BEGIN historical round search filter"
    end = "# END historical round search filter"
    changed = []
    for name in (".rgignore", ".ignore"):
        path = root / name
        previous = path.read_text(encoding="utf-8") if path.is_file() else ""
        if start in previous or end in previous:
            if previous.count(start) != 1 or previous.count(end) != 1 or previous.index(start) > previous.index(end):
                raise ValueError(f"malformed historical search filter: {path}")
            head, remainder = previous.split(start, 1)
            _, tail = remainder.split(end, 1)
            updated = head + SEARCH_FILTER.rstrip("\n") + tail
        else:
            updated = previous.rstrip("\n") + ("\n\n" if previous else "") + SEARCH_FILTER
        if updated != previous:
            path.write_text(updated, encoding="utf-8")
            changed.append(name)
    return changed


def refresh(root: Path, regenerate_bundles: bool = False,
            regenerate_candidates: bool = False) -> None:
    base = root / ".dashi/round-stranded"
    # Preserve reviewed YM artifacts, but make the whole-repository frontier
    # visible independently of their scope and package/endpoint evidence.
    _run(root, [
        "scripts/round_consolidation_ledger.py", "--repo-root", ".", "--scope", ".",
        "--json-output", str(base / "repo-consolidation-ledger.json"),
        "--markdown-output", str(base / "repo-consolidation-ledger.md"),
    ])
    _run(root, [
        "scripts/round_migration_bundle_discovery.py", "--repo-root", ".", "--scope", ".",
        "--ledger", str(base / "repo-consolidation-ledger.json"),
        "--output", str(base / "repo-historical-bundle-discovery.json"),
    ])
    _run(root, [
        "scripts/round_consolidation_ledger.py",
        "--repo-root", ".",
        "--json-output", str(base / "ym-consolidation-ledger.json"),
        "--markdown-output", str(base / "ym-consolidation-ledger.md"),
    ])
    _run(root, [
        "scripts/round_migration_bundle_discovery.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--output", str(base / "ym-historical-bundle-discovery.json"),
    ])
    _run(root, [
        "scripts/round_migration_delete.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--output", str(base / "ym-migration-deletion-plan.json"),
        "--include-source-orphans",
        "--authorize-closed-orphans",
    ])
    _run(root, [
        "scripts/round_migration_plan.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--json-output", str(base / "ym-migration-plan.json"),
    ])
    _run(root, [
        "scripts/round_migration_worklist.py",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--json-output", str(base / "ym-migration-worklist.json"),
        "--markdown-output", str(base / "ym-migration-worklist.md"),
    ])
    candidates_report = base / "ym-migration-candidates.json"
    if regenerate_candidates or not candidates_report.is_file():
        _run(root, [
            "scripts/round_migration_candidates.py",
            "--source", str(base / "ym-packages.jsonl"),
            "--ledger", str(base / "ym-consolidation-ledger.json"),
            "--output", str(candidates_report),
        ])
    _run(root, [
        "scripts/round_migration_symbol_index.py",
        "--repo-root", ".",
        "--plan", str(base / "ym-migration-plan.json"),
        "--candidates", str(candidates_report),
        "--mapping", "config/ym-round-consolidation-mapping.json",
        "--output", str(base / "ym-migration-symbol-index.json"),
    ])
    _run(root, [
        "scripts/round_migration_bundle_owner_scan.py",
        "--repo-root", ".",
        "--bundles", str(base / "ym-live-bundle-plan.json"),
        "--output", str(base / "ym-shared-bundle-owner-scan.json"),
    ])
    _run(root, [
        "scripts/round_migration_graph_discovery.py",
        "--repo-root", ".",
        "--prefix", "DASHI.Physics.YangMills",
        "--focus",
        "DASHI.Physics.YangMills.YMClayOriginalE1A3NativeF19WeightedBIDIExact",
        "DASHI.Physics.YangMills.YMClayE1D1CrossNumeratorCenteringExact",
        "DASHI.Physics.YangMills.YMClayE1D1OriginalCrossNumeratorNormalizedMomentFactorExact",
        "DASHI.Physics.YangMills.YMClayOriginalWilsonNativeMarkedPushforwardExact",
        "DASHI.Physics.YangMills.YMClayOriginalWilsonSpatialC3TimeMirrorBIDIExact",
        "DASHI.Physics.YangMills.YMClayY369OriginalSingerWilsonFourMarkSourceWeldExact",
        "--output", str(base / "ym-graph-discovery.json"),
        "--markdown-output", "Docs/physics/YMClayLiveDeclarationGraphFrontier20261130.md",
    ])
    _run(root, [
        "scripts/round_migration_rewrite.py",
        "--repo-root", ".",
        "--plan", str(base / "ym-migration-plan.json"),
        "--output", str(base / "ym-migration-rewrite-plan.json"),
    ])
    _run(root, [
        "scripts/round_context_audit.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--plan", str(base / "ym-migration-plan.json"),
        "--output", str(base / "ym-context-audit.json"),
    ])
    _run(root, [
        "scripts/round_context_probe.py",
        "--all", "--plan-only",
        "--repo-root", ".",
        "--audit", str(base / "ym-context-audit.json"),
        "--output", str(base / "ym-context-probe-plan.json"),
    ])
    bundle_plan = base / "ym-live-bundle-plan.json"
    if regenerate_bundles or not bundle_plan.is_file():
        _run(root, [
            "scripts/round_migration_bundle_plan.py",
            "--repo-root", ".",
            "--candidates", str(base / "ym-migration-candidates.json"),
            "--ledger", str(base / "ym-consolidation-ledger.json"),
            "--migration-plan", str(base / "ym-migration-plan.json"),
            "--output", str(bundle_plan),
        ])
    _run(root, [
        "scripts/round_migration_reconcile.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--plan", str(base / "ym-migration-plan.json"),
        "--candidates", str(base / "ym-migration-candidates.json"),
        "--bundles", str(base / "ym-live-bundle-plan.json"),
        "--discovery", str(base / "ym-historical-bundle-discovery.json"),
        "--output", str(base / "ym-migration-reconciliation.json"),
    ])
    _run(root, [
        "scripts/round_migration_lifecycle.py",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--plan", str(base / "ym-migration-plan.json"),
        "--probe", str(base / "ym-context-probe.json"),
        "--candidates", str(base / "ym-migration-candidates.json"),
        "--reconciliation", str(base / "ym-migration-reconciliation.json"),
        "--output", str(base / "ym-migration-lifecycle.json"),
    ])
    _run(root, [
        "scripts/round_migration_owner_rank.py",
        "--repo-root", ".",
    ])
    _run(root, ["scripts/round_migration_roadmap.py", "--repo-root", "."])


def apply_static_safe_removals(root: Path) -> list[dict]:
    """Apply only imports certified context-safe by the static plan."""
    try:
        from scripts.round_migration_plan import apply_static_safe_removals as apply_rows
    except ModuleNotFoundError:
        from round_migration_plan import apply_static_safe_removals as apply_rows
    base = root / ".dashi/round-stranded"
    plan_path = base / "ym-migration-plan.json"
    plan = json.loads(plan_path.read_text(encoding="utf-8"))
    results = apply_rows(root, plan, base / "static-removal-checkpoints")
    (base / "ym-static-removal-receipt.json").write_text(
        json.dumps({
            "schema_version": 1,
            "purpose": "hash-checked statically certified historical import removals",
            "applied": [item for item in results if item.get("status") == "applied"],
            "skipped": [item for item in results if item.get("status") != "applied"],
            "deletion_authorized": False,
        }, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    if any(item.get("status") == "applied" for item in results):
        refresh(root)
    return results


def refresh_repair_queue(root: Path) -> None:
    preflight = root / ".dashi/round-stranded/ym-preflight-repairs.json"
    if not preflight.is_file():
        return
    _run(root, [
        "scripts/round_migration_repair_queue.py",
        "--repo-root", ".",
        "--input", str(preflight),
        "--output", ".dashi/round-stranded/ym-migration-repair-queue.json",
    ])
    _run(root, ["scripts/round_migration_roadmap.py", "--repo-root", "."])


def apply_generated_repairs(root: Path) -> list[dict]:
    """Apply exact generated edits, then rebuild every derived report.

    The queue itself performs source-hash and line-content checks.  A second
    full refresh is mandatory because the preflight diagnostics and import
    graph are stale immediately after any edit.
    """
    base = root / ".dashi/round-stranded"
    _run(root, [
        "scripts/round_migration_repair_queue.py",
        "--repo-root", ".",
        "--input", str(base / "ym-preflight-repairs.json"),
        "--output", str(base / "ym-migration-repair-queue.json"),
        "--apply-generated-candidates",
    ])
    report = json.loads((base / "ym-migration-repair-queue.json").read_text(encoding="utf-8"))
    applied = report.get("applied_generated_candidates", [])
    if any(item.get("status") == "applied" for item in applied):
        refresh(root)
        refresh_repair_queue(root)
    return applied


def apply_rewrite_ready(root: Path) -> list[dict]:
    base = root / ".dashi/round-stranded"
    _run(root, [
        "scripts/round_migration_rewrite.py",
        "--repo-root", ".",
        "--plan", str(base / "ym-migration-plan.json"),
        "--output", str(base / "ym-migration-rewrite-plan.json"),
        "--apply",
    ])
    report = json.loads((base / "ym-migration-rewrite-plan.json").read_text(encoding="utf-8"))
    applied = report.get("applied", [])
    if any(item.get("status") == "applied" for item in applied):
        refresh(root)
    return applied


def apply_consensus_rewrites(root: Path) -> list[dict]:
    """Apply complete unique-owner substitutions with fresh LSP rollback checks."""
    base = root / ".dashi/round-stranded"
    _run(root, [
        "scripts/round_migration_consensus.py",
        "--repo-root", ".",
        "--symbol-index", str(base / "ym-migration-symbol-index.json"),
        "--preflight", str(base / "ym-preflight-repairs.json"),
        "--output", str(base / "ym-consensus-rewrites.json"),
        "--apply",
    ])
    report = json.loads((base / "ym-consensus-rewrites.json").read_text(encoding="utf-8"))
    applied = [item for item in report.get("results", [])
               if item.get("status", "").startswith("applied-post-check-")]
    if applied:
        refresh(root)
    return applied


def apply_safe_deletions(root: Path) -> list[dict]:
    base = root / ".dashi/round-stranded"
    _run(root, [
        "scripts/round_migration_delete.py",
        "--repo-root", ".",
        "--ledger", str(base / "ym-consolidation-ledger.json"),
        "--output", str(base / "ym-migration-deletion-plan.json"),
        "--include-source-orphans",
        "--authorize-closed-orphans",
        "--apply",
    ])
    report = json.loads((base / "ym-migration-deletion-plan.json").read_text(encoding="utf-8"))
    # Preserve the applied hash/rollback receipt before refresh regenerates the
    # plan against the now-quarantined source tree.
    (base / "ym-migration-deletion-receipt.json").write_text(
        json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
    return report.get("applied", [])


def promote_terminal_exact(root: Path) -> None:
    base = root / ".dashi/round-stranded"
    _run(root, [
        "scripts/round_migration_mapping.py",
        "--candidates", str(base / "ym-migration-candidates.json"),
        "--mapping", "config/ym-round-consolidation-mapping.json",
        "--apply",
    ])


def apply_probe_receipts(root: Path, probe_path: Path, checkpoint: Path) -> list[dict]:
    """Apply only exact passing batches, using the existing hash guard."""
    try:
        from scripts.round_context_probe import apply_probed_batches
    except ModuleNotFoundError:
        # Direct execution as ``python scripts/round_migration_driver.py``
        # puts ``scripts/`` rather than the repository root on sys.path.
        from round_context_probe import apply_probed_batches

    probe = json.loads(probe_path.read_text(encoding="utf-8"))
    applied = apply_probed_batches(root, probe, checkpoint)
    probe["applied_batches"] = applied
    probe["deletion_authorized"] = False
    probe_path.write_text(json.dumps(probe, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return applied


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--apply-probe-receipts", type=Path, default=None,
                        help="apply exact probe-pass batches from this JSON before refreshing reports")
    parser.add_argument("--checkpoint-dir", type=Path,
                        default=Path(".dashi/round-stranded/probe-checkpoints"))
    parser.add_argument("--preflight", action="store_true",
                        help="run structural preflight over migration consumers after refresh")
    parser.add_argument("--preflight-max-targets", type=int, default=0)
    parser.add_argument("--preflight-timeout-seconds", type=float, default=10.0,
                        help="bound each LSP preflight operation")
    parser.add_argument("--apply-machine-safe", action="store_true",
                        help="apply only preflight fixes classified machine_safe")
    parser.add_argument("--apply-static-safe-removals", action="store_true",
                        help="apply only hash-checked imports with no static context hazards")
    parser.add_argument("--apply-generated-repairs", action="store_true",
                        help="apply only exact generated repair candidates with checkpoints, then refresh all reports")
    parser.add_argument("--regenerate-bundles", action="store_true",
                        help="replace the reviewed bundle plan with a newly derived candidate bundle plan")
    parser.add_argument("--regenerate-candidates", action="store_true",
                        help="replace the reviewed candidate report with a newly derived package report")
    parser.add_argument("--apply-rewrite-ready", action="store_true",
                        help="apply only complete explicit canonical import rewrites with checkpoints, then refresh")
    parser.add_argument("--apply-consensus-rewrites", action="store_true",
                        help="apply complete unique-owner module substitutions with fresh LSP rollback checks")
    parser.add_argument("--promote-terminal-exact", action="store_true",
                        help="promote only exact unique terminal-recipient mappings before refreshing")
    parser.add_argument("--auto", action="store_true",
                        help="run local static/mechanical stages; use --preflight explicitly for bounded LSP checks")
    parser.add_argument("--apply-safe-deletions", action="store_true",
                        help="quarantine only ledger-approved deletion candidates, with hash and importer rechecks")
    parser.add_argument("--mechanical-cleanup", action="store_true",
                        help="run the repository-wide evidence-backed mechanical cleanup control plane")
    parser.add_argument("--apply-repository-cleanup", action="store_true",
                        help="with --mechanical-cleanup, update filters and quarantine closed historical islands")
    parser.add_argument("--tidy-search", action="store_true",
                        help="update search filters only; no proof edits, scan, Agda or quarantine")
    args = parser.parse_args()
    if args.mechanical_cleanup:
        command = [
            "scripts/round_migration_repository_cleanup.py",
            "--repo-root", ".",
        ]
        if args.apply_repository_cleanup:
            command.extend(["--apply", "--run-existing-stages"])
        _run(args.repo_root.resolve(), command)
        return 0
    if args.tidy_search:
        print(json.dumps({"search_filters_changed": tidy_search(args.repo_root.resolve()),
                          "proof_files_changed": 0, "agda_invoked": False}, indent=2))
        return 0
    if args.auto:
        args.promote_terminal_exact = True
        args.apply_static_safe_removals = True
        args.apply_generated_repairs = True
        args.apply_rewrite_ready = True
        args.apply_consensus_rewrites = True
        if args.apply_probe_receipts is None:
            default_probe = args.repo_root / ".dashi/round-stranded/ym-context-probe.json"
            if default_probe.is_file():
                args.apply_probe_receipts = default_probe
    root = args.repo_root.resolve()
    applied = []
    if args.apply_probe_receipts:
        probe = args.apply_probe_receipts
        if not probe.is_absolute():
            probe = root / probe
        if not probe.is_file():
            parser.error(f"probe receipt file does not exist: {probe}")
        checkpoint = args.checkpoint_dir
        if not checkpoint.is_absolute():
            checkpoint = root / checkpoint
        applied = apply_probe_receipts(root, probe, checkpoint)
    refresh(root, args.regenerate_bundles, args.regenerate_candidates)
    promoted = []
    if args.promote_terminal_exact:
        before = json.loads((root / "config/ym-round-consolidation-mapping.json").read_text(encoding="utf-8"))
        promote_terminal_exact(root)
        after = json.loads((root / "config/ym-round-consolidation-mapping.json").read_text(encoding="utf-8"))
        promoted = sorted(set(after.get("declarations", {})) - set(before.get("declarations", {})))
        refresh(root, args.regenerate_bundles, args.regenerate_candidates)
    if args.preflight:
        command = [
            "scripts/round_migration_preflight.py",
            "--repo-root", ".",
            "--output", ".dashi/round-stranded/ym-preflight-repairs.json",
        ]
        if args.preflight_max_targets:
            command.extend(["--max-targets", str(args.preflight_max_targets)])
        command.extend(["--timeout-seconds", str(args.preflight_timeout_seconds)])
        if args.apply_machine_safe:
            command.append("--apply-machine-safe")
        _run(root, command)
        if args.apply_machine_safe:
            refresh(root, args.regenerate_bundles, args.regenerate_candidates)
    refresh_repair_queue(root)
    static_removals = []
    if args.apply_static_safe_removals:
        static_removals = apply_static_safe_removals(root)
    generated_repairs = []
    if args.apply_generated_repairs:
        generated_repairs = apply_generated_repairs(root)
    rewrites = []
    if args.apply_rewrite_ready:
        rewrites = apply_rewrite_ready(root)
    consensus_rewrites = []
    if args.apply_consensus_rewrites:
        consensus_rewrites = apply_consensus_rewrites(root)
    quarantined = []
    if args.apply_safe_deletions:
        quarantined = apply_safe_deletions(root)
        if any(item.get("status") == "quarantined" for item in quarantined):
            refresh(root, args.regenerate_bundles, args.regenerate_candidates)
    auto_receipt = None
    if args.auto:
        base = root / ".dashi/round-stranded"
        auto_receipt = {
            "schema_version": 1,
            "purpose": "checkpointed mechanical YM historical-R migration lifecycle receipt",
            "completed_at": datetime.now(timezone.utc).isoformat(),
            "stages": [
                "deletion-gate-plan",
                "exact-terminal-mapping-promotion",
                "exact-context-probe-receipt-application",
                "symbol-owner-index",
                "static-context-safe-import-removal",
                "canonical-rewrite-application",
                "baseline-clean-consensus-rewrite-application",
                "derived-report-refresh",
            ],
            "preflight_ran": bool(args.preflight),
            "mapping_count": len(json.loads(
                (root / "config/ym-round-consolidation-mapping.json").read_text(encoding="utf-8")
            ).get("declarations", {})),
            "preflight": {
                "target_count": json.loads(
                    (base / "ym-preflight-repairs.json").read_text(encoding="utf-8")
                ).get("target_count", 0),
                "fixed_count": sum(bool(item.get("fixes")) for item in json.loads(
                    (base / "ym-preflight-repairs.json").read_text(encoding="utf-8")
                ).get("reports", [])),
            },
            "applied_probe_receipts": applied,
            "applied_generated_repairs": generated_repairs,
            "applied_static_safe_removals": [
                item for item in static_removals if item.get("status") == "applied"
            ],
            "applied_rewrites": rewrites,
            "applied_consensus_rewrites": consensus_rewrites,
            "quarantined_deletions": quarantined,
            "deletion_candidate_count": json.loads(
                (base / "ym-migration-deletion-plan.json").read_text(encoding="utf-8")
            ).get("candidate_count", 0),
            "deletion_authorized": False,
            "agda_invoked": False,
        }
        if args.preflight:
            auto_receipt["stages"].extend([
                "structural-preflight",
                "machine-safe-repair-application" if args.apply_machine_safe else "structural-preflight-only",
            ])
        (base / "ym-migration-auto-run.json").write_text(
            json.dumps(auto_receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    # All edits and receipts above are complete; regenerate the roadmap once
    # more so its snapshot reflects the final consensus report for this run.
    _run(root, ["scripts/round_migration_roadmap.py", "--repo-root", "."])
    print(json.dumps({
        "applied_batch_results": applied,
        "applied_count": sum(item.get("status") == "applied" for item in applied),
        "applied_generated_repairs": generated_repairs,
        "applied_static_safe_removals": [
            item for item in static_removals if item.get("status") == "applied"
        ],
        "applied_rewrites": rewrites,
        "applied_consensus_rewrites": consensus_rewrites,
        "quarantined_deletions": quarantined,
        "promoted_terminal_exact": promoted,
        "auto_receipt": str(root / ".dashi/round-stranded/ym-migration-auto-run.json") if auto_receipt else None,
        "refresh_complete": True,
        "agda_invoked": False,
        "deletion_authorized": False,
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
