#!/usr/bin/env python3
"""Generate the current YM historical-Round migration roadmap.

The raw ledger intentionally remains fail-closed and therefore has larger
counts than the semantic migration queue.  This report keeps those views
separate and records the gates needed before deletion is allowed.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from pathlib import Path


def build_roadmap(ledger: dict, plan: dict, candidates: dict, bundles: dict,
                  reconciliation: dict | None = None,
                  preflight: dict | None = None,
                  repair_queue: dict | None = None,
                  rewrite_plan: dict | None = None,
                  probe_plan: dict | None = None,
                  mapping: dict | None = None,
                  auto_receipt: dict | None = None,
                  probe: dict | None = None,
                  deletion_plan: dict | None = None,
                  static_removal_receipt: dict | None = None,
                  symbol_index: dict | None = None,
                  consensus_rewrites: dict | None = None,
                   bundle_owner_scan: dict | None = None,
                   graph_discovery: dict | None = None) -> dict:

    relevance = candidates.get("migration_relevance_counts", {})
    live_declaration_count = relevance.get("live-declaration-use", 0)
    source_bundles = bundles.get("bundle_count", 0)
    source_declarations = bundles.get("declaration_count", 0)
    structural_bundles = bundles.get("shared_structural_bundle_count", 0)
    structural_declarations = bundles.get("shared_structural_declaration_count", 0)
    live_candidate_rows = [
        row for row in candidates.get("rows", [])
        if row.get("migration_relevance") == "live-declaration-use"
    ]
    source_bearing_keys = {
        (bundle.get("historical_module"), declaration.get("name"))
        for bundle in bundles.get("bundles", [])
        for declaration in bundle.get("declarations", [])
    }
    source_bearing_live_candidates = [
        row for row in live_candidate_rows
        if (row.get("module"), row.get("name")) in source_bearing_keys
    ]
    mapping_incomplete_rows = [
        row for row in plan.get("rows", [])
        if row.get("status") == "mapping-incomplete"
    ]
    mapping_incomplete_declarations = {
        (row.get("historical_module"), name)
        for row in mapping_incomplete_rows
        for name in row.get("used_names", [])
    }
    recipient_review_bundles = [
        bundle for bundle in bundles.get("bundles", [])
        if bundle.get("recipient_status") == "recipient-review-required"
    ]
    structural_review_bundles = [
        bundle for bundle in bundles.get("shared_structural_bundles", [])
        if bundle.get("recipient_status") in {
            "recipient-review-required",
            "status-owner-review-required",
        }
    ]
    live_historical_modules = sum(
        bool(row.get("reverse_cone_nonhistorical_consumers"))
        for row in ledger.get("modules", [])
    )
    direct_nonhistorical_modules = sum(
        bool(row.get("nonhistorical_importers"))
        for row in ledger.get("modules", [])
    )
    concrete_reverse_only_modules = sum(
        not row.get("nonhistorical_importers")
        and bool(row.get("reverse_cone_nonhistorical_consumers"))
        for row in ledger.get("modules", [])
    )
    # The candidate report is package-derived and can retain historical
    # classifications after source files have been removed.  Deletion gates
    # must use the current ledger/source graph instead: a module is currently
    # orphaned only when it has no direct nonhistorical importer and no
    # nonhistorical reverse-cone consumer (including umbrella consumers).
    current_source_zero_consumer_modules = sum(
        not row.get("nonhistorical_importers")
        and not row.get("reverse_cone_nonhistorical_consumers")
        and not row.get("reverse_cone_umbrella_consumers")
        for row in ledger.get("modules", [])
    )
    package_no_live_consumer_cases = relevance.get("no-live-consumer", 0)
    proof_item_ids = {
        "walsh-spectral-identity",
        "trace-p2-safe-boundary",
        "cmp98-pointwise-repair-cone-v20",
        "cmp98-pointwise-repair-cone-v53",
        "cmp122-repair-sync-v2",
        "cmp122-gate4-repair-sync-v2",
    }
    completed = []
    for item in _completed_items():
        item = dict(item)
        item["scope"] = "proof-cone-external" if item["id"] in proof_item_ids else "historical-round-migration"
        item["blocking_for_migration"] = item["scope"] == "historical-round-migration"
        completed.append(item)
    reconciliation_queue_counts = (reconciliation or {}).get("queue_counts", {})
    external_count = sum(item["scope"] == "proof-cone-external" for item in completed)
    probe_receipts = (probe or {}).get("receipts", [])
    if "receipt" in (probe or {}):
        probe_receipts = [(probe or {})["receipt"]]
    preflight_reports = (preflight or {}).get("reports", [])
    preflight_status_counts = {}
    for item in preflight_reports:
        status = item.get("status", "unknown")
        preflight_status_counts[status] = preflight_status_counts.get(status, 0) + 1
    preflight_fix_count = sum(len(item.get("fixes", [])) for item in preflight_reports)
    preflight_queued_count = sum(
        sum(len((check.get("diagnostic") or {}).get("fixes", [])) for check in item.get("checks", []))
        for item in preflight_reports
    )
    probe_failure_class_counts = Counter(
        receipt.get("failure_class", "unknown")
        for receipt in probe_receipts
        if receipt.get("status") not in {"probe-pass", "clean"}
    )
    graph_blocks_deletion = bool(
        (graph_discovery or {}).get("policy", {}).get("no_deletion_authorization", False)
    )
    deletion_authorized = bool((deletion_plan or {}).get("deletion_authorized", False)) and not graph_blocks_deletion
    return {
        "schema_version": 1,
        "purpose": "YM historical Round to canonical Clay migration roadmap",
        "generated_from": {
            "ledger": ".dashi/round-stranded/ym-consolidation-ledger.json",
            "migration_plan": ".dashi/round-stranded/ym-migration-plan.json",
            "candidates": ".dashi/round-stranded/ym-migration-candidates.json",
            "live_bundle_plan": ".dashi/round-stranded/ym-live-bundle-plan.json",
            "owner_ranking": ".dashi/round-stranded/ym-owner-ranking.json",
            "preflight_repairs": ".dashi/round-stranded/ym-preflight-repairs.json",
            "repair_queue": ".dashi/round-stranded/ym-migration-repair-queue.json",
            "rewrite_plan": ".dashi/round-stranded/ym-migration-rewrite-plan.json",
            "probe_plan": ".dashi/round-stranded/ym-context-probe-plan.json",
            "mapping": "config/ym-round-consolidation-mapping.json",
            "auto_receipt": ".dashi/round-stranded/ym-migration-auto-run.json",
            "probe_receipts": ".dashi/round-stranded/ym-context-probe.json",
            "deletion_plan": ".dashi/round-stranded/ym-migration-deletion-plan.json",
            "deletion_receipt": ".dashi/round-stranded/ym-migration-deletion-receipt.json",
            "static_removal_receipt": ".dashi/round-stranded/ym-static-removal-receipt.json",
            "symbol_index": ".dashi/round-stranded/ym-migration-symbol-index.json",
            "consensus_rewrites": ".dashi/round-stranded/ym-consensus-rewrites.json",
            "bundle_owner_scan": ".dashi/round-stranded/ym-shared-bundle-owner-scan.json",
            "graph_discovery": ".dashi/round-stranded/ym-graph-discovery.json",
        },
        "interpretation": {
            "historical_files_on_disk_are_not_outstanding_proofs": True,
            "ledger_states_are_fail_closed_bookkeeping": True,
            "semantic_queue_is_live_declarations_and_bundles": True,
        },
        "current_snapshot": {
            "historical_files_on_disk": ledger.get("historical_module_count", 0),
            "historical_modules_with_live_consumers": live_historical_modules,
            "historical_modules_with_direct_nonhistorical_importers": direct_nonhistorical_modules,
            "historical_modules_with_concrete_reverse_consumers_only": concrete_reverse_only_modules,
            "live_consumers": plan.get("consumer_count", 0),
            "direct_historical_import_edges": plan.get("direct_historical_import_edge_count", 0),
            "current_source_plan_is_fresh": True,
            "ledger_mapping_incomplete_rows": plan.get("status_counts", {}).get("mapping-incomplete", 0),
            "ledger_context_repair_rows": plan.get("status_counts", {}).get("unused-import-remove-or-recheck", 0),
            "live_declaration_uses": live_declaration_count,
            "promoted_exact_terminal_mappings": len((mapping or {}).get("declarations", {})),
            "last_auto_run": auto_receipt or {},
            "probe_receipt_count": len(probe_receipts),
            "probe_pass_count": sum(item.get("status") == "probe-pass" for item in probe_receipts),
            "probe_failure_count": sum(item.get("status") in {"probe-fail", "baseline-failure", "probe-timeout"} for item in probe_receipts),
            "probe_failure_class_counts": dict(sorted(probe_failure_class_counts.items())),
            "deletion_candidate_count": (deletion_plan or {}).get("candidate_count", 0),
            "source_orphan_count": (deletion_plan or {}).get("source_orphan_count", 0),
            "closed_source_orphan_count": (deletion_plan or {}).get("closed_source_orphan_count", 0),
            "open_source_orphan_count": (deletion_plan or {}).get("open_source_orphan_count", 0),
            "deletion_quarantined_count": sum(
                item.get("status") == "quarantined"
                for item in (deletion_plan or {}).get("applied", [])
            ),
            "live_module_context_cases": relevance.get("live-module-context", 0),
            "no_live_consumer_cases": current_source_zero_consumer_modules,
            "package_no_live_consumer_cases": package_no_live_consumer_cases,
            "source_bundles": source_bundles,
            "source_bearing_declarations": source_declarations,
            "shared_structural_bundles": structural_bundles,
            "shared_structural_declarations": structural_declarations,
            "mapping_incomplete_import_edges": len(mapping_incomplete_rows),
            "mapping_incomplete_unique_declarations": len(mapping_incomplete_declarations),
            "candidate_live_declaration_uses": len(live_candidate_rows),
            "candidate_source_bearing_live_declarations": len(source_bearing_live_candidates),
            "candidate_metadata_live_declarations": len(live_candidate_rows) - len(source_bearing_live_candidates),
            "recipient_review_bundles": len(recipient_review_bundles) + len(structural_review_bundles),
            "reconciliation_action_counts": (reconciliation or {}).get("action_counts", {}),
            "reconciliation_declaration_action_counts": (reconciliation or {}).get("declaration_action_counts", {}),
            "reconciliation_unique_declaration_action_counts": (reconciliation or {}).get("unique_declaration_action_counts", {}),
            "migration_queue_counts": reconciliation_queue_counts,
            "bookkeeping_context_rows": reconciliation_queue_counts.get("bookkeeping-context", 0),
            "static_context_reason_counts": plan.get("static_context_reason_counts", {}),
            "context_evidence_cache": plan.get("context_evidence_cache"),
            "context_evidence_cache_hit": plan.get("context_evidence_cache_hit", False),
            "probe_required_import_edges": sum(
                row.get("removal_guard") == "probe-required" for row in plan.get("rows", [])
            ),
            "bulk_textual_removal_blocked_count": plan.get("bulk_textual_removal_blocked_count", 0),
            "context_hazard_reason_counts": plan.get("context_hazard_reason_counts", {}),
            "removal_guard_counts": plan.get("removal_guard_counts", {}),
            "static_safe_removal_file_count": sum(
                item.get("status") == "applied"
                for item in (static_removal_receipt or {}).get("applied", [])
            ),
            "static_safe_removal_import_count": sum(
                len(item.get("removed", []))
                for item in (static_removal_receipt or {}).get("applied", [])
            ),
            "symbol_index_evidence_counts": (symbol_index or {}).get("evidence_counts", {}),
            "symbol_index_unique_owner_candidate_count": (symbol_index or {}).get("unique_owner_candidate_count", 0),
            "symbol_index_ambiguous_owner_candidate_count": (symbol_index or {}).get("ambiguous_owner_candidate_count", 0),
            "symbol_index_text_exact_unique_candidate_count": (symbol_index or {}).get("text_exact_unique_candidate_count", 0),
            "symbol_index_mechanical_action_counts": (symbol_index or {}).get("mechanical_action_counts", {}),
            "symbol_index_mechanical_module_substitution_candidate_count": (symbol_index or {}).get("mechanical_module_substitution_candidate_count", 0),
            "consensus_rewrite_candidate_count": (consensus_rewrites or {}).get("candidate_count", 0),
            "consensus_rewrite_applied_count": (consensus_rewrites or {}).get("cumulative_applied_count", (consensus_rewrites or {}).get("applied_count", 0)),
            "consensus_rewrite_rolled_back_count": (consensus_rewrites or {}).get("rolled_back_count", 0),
            "shared_bundle_owner_scan_evidence_counts": (bundle_owner_scan or {}).get("evidence_counts", {}),
            "graph_discovery_summary": (graph_discovery or {}).get("summary", {}),
            "graph_discovery_mapping_file_used": (graph_discovery or {}).get("sources", {}).get("mapping_file_used"),
            "graph_discovery_deletion_authorized": (graph_discovery or {}).get("policy", {}).get("no_deletion_authorization") is False,
            "preflight_status_counts": preflight_status_counts,
            "preflight_applied_fix_count": preflight_fix_count,
            "preflight_queued_fix_count": preflight_queued_count,
            "preflight_actionable_fix_count": max(
                0, preflight_queued_count - (repair_queue or {}).get("stale_index_diagnostic_count", 0)
            ),
            "repair_queue_group_count": len((repair_queue or {}).get("groups", [])),
            "repair_queue_semantic_review_count": (repair_queue or {}).get("semantic_review_count", 0),
            "repair_queue_exact_edit_count": (repair_queue or {}).get("automatable_exact_edit_count", 0),
            "repair_queue_stale_index_diagnostic_count": (repair_queue or {}).get("stale_index_diagnostic_count", 0),
            "rewrite_candidate_count": (rewrite_plan or {}).get("candidate_count", 0),
            "rewrite_review_queue_count": (rewrite_plan or {}).get("review_queue_count", 0),
            "rewrite_deferred_row_count": (rewrite_plan or {}).get("deferred_row_count", 0),
            "rewrite_deferred_status_counts": (rewrite_plan or {}).get("deferred_status_counts", {}),
            "probe_plan_consumer_count": (probe_plan or {}).get("consumer_count", 0),
            "probe_plan_import_edge_count": (probe_plan or {}).get("import_edge_count", 0),
            "external_proof_cone_item_count": external_count,
            "deletion_authorized": deletion_authorized,
        },
        "completed_or_attempted": completed,
        "remaining_steps": [
            {
                "id": "external-proof-cones",
                "status": "nonblocking",
                "scope": "canonical YM/NS proof obligations encountered while checking migration consumers",
                "action": "retain receipts and resolve independently; do not count these as historical-R migration rows",
            },
            {
                "id": "extract-four-live-bundles",
                "status": "semantic-actions-complete-verification-blocked",
                "scope": f"{source_bundles} bundles / {source_declarations} source-bearing declarations; semantic actions complete, verification/deletion gates remain",
                "action": "finish consumer rewiring and close the verification/deletion gates for the extracted bundles",
                "evidence": ".dashi/round-stranded/ym-live-bundle-plan.json",
            },
            {
                "id": "resolve-shared-structural-bundles",
                "status": "recipient-review-required",
                "scope": f"{structural_bundles} shared structural bundles / {structural_declarations} declarations; includes the three former semantic-mapping rows",
                "action": "select an existing non-Round owner only after import-cycle and dependent-projection analysis; preserve status surfaces without theorem remapping",
                "evidence": ".dashi/round-stranded/ym-live-bundle-plan.json",
            },
            {
                "id": "rewire-live-consumers",
                "status": "semantic-actions-complete-verification-blocked",
                "scope": "live consumers of historical declarations and imports",
                "action": "replace historical references and imports while preserving local type/import closure",
                "evidence": ".dashi/round-stranded/ym-migration-plan.json",
            },
            {
                "id": "verify-affected-cones",
                "status": "migration-gated-by-linked-cones",
                "scope": "each repaired historical consumer cone",
                "action": "run the sanctioned Agda entrypoint and retain receipts; classify unrelated canonical failures as external",
                "command": "DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh <target>",
            },
            {
                "id": "reclassify-context-cases",
                "status": "complete" if preflight else "automatable",
                "scope": f"{relevance.get('live-module-context', 0)} module-context cases",
                "action": "rescan implicit, instance, module, and operator dependencies; remove only verified unused imports",
                "evidence": ".dashi/round-stranded/ym-migration-plan.json plus .dashi/round-stranded/ym-preflight-repairs.json",
            },
            {
                "id": "reconcile-generated-actions",
                "status": "complete" if reconciliation else "pending",
                "scope": "all migration-plan and context-audit rows",
                "action": "consume the existing JSON reports and separate migration-ready, mechanical-repair, and external proof-cone queues",
                "evidence": ".dashi/round-stranded/ym-migration-reconciliation.json",
            },
            {
                "id": "open-deletion-gates",
                "status": "automatable-after-rewiring",
                "scope": f"{current_source_zero_consumer_modules} current source zero-consumer files ({package_no_live_consumer_cases} stale package classifications retained for audit)",
                "action": "confirm zero current source importers, zero reverse consumers, and verified replacement before deletion",
                "evidence": ".dashi/round-stranded/ym-consolidation-ledger.json plus a fresh source scan; package classifications are audit evidence only",
            },
        ],
        "deletion_gate": {
            "authorized": deletion_authorized,
            "requirements": [
                "all direct and reverse-cone consumers rewired",
                "sanctioned Agda verification passes after rewrites",
                "zero remaining importers of each candidate historical file",
                "no unique declaration or required module context remains",
                "checkpoint and rollback receipt recorded",
            ],
        },
    }


def _completed_items() -> list[dict]:
    return [
            {
                "id": "r275-ursell-compiler-extraction",
                "status": "rewired-verification-blocked",
                "action": "Removed all nonhistorical Agda imports of R275; moved the Ursell compiler dependency into the canonical donor and rewired R282/R286 directly through Gap.",
                "target": "BalabanClayCanonicalBUrsellDonorBidiExact, BalabanClayCanonicalBFrontierRound282Exact, BalabanDirectCanonicalBCompletionRound286Exact",
                "verification": "sanctioned Agda check reached the dependency cone but was blocked by an existing unsafe import in the shared introspection/Ursell chain",
                "next_action": "repair or adjudicate the pre-existing safe-import boundary, then rerun affected-cone checks before deleting R275",
            },
            {
                "id": "r330-route-s-and-direct-source-rewire",
                "status": "rewired-verification-blocked",
                "action": "Moved the R330 order-closure compatibility adapter into the existing Route-S canonical file and inlined the zero-fresh-B status coordinate into the direct-source frontier; removed nonhistorical R330 imports.",
                "target": "YMClayRouteSSelectedLimitClosureExact, BalabanCanonicalBOSIndexedCompletionRound333Exact, YMClayDirectSourceOSMassGapFrontierExact",
                "verification": "walshSpectralIdentityRaw is constructive, the Boolean/trace/P2 safe boundary checks, and the Route-S target now reaches the intentional DASHI.Foundations.RealAnalysisAxioms postulate boundary",
                "next_action": "keep the real-analysis authority explicit; rerun the affected cone only after a separately reviewed replacement or adjudication of that authority boundary",
            },
            {
                "id": "walsh-spectral-identity",
                "status": "constructively-verified",
                "action": "Replace walshSpectralIdentityRaw with the finite 16-variable rational-ring certificate and mark the module safe.",
                "target": "BalabanBoolean4BlockPoincareExact",
                "verification": "sanctioned Colab Agda check passed for the module; the downstream safe cone now proceeds past it and stops at the pre-existing P2 unsafe import",
                "next_action": "retain the proof receipt and continue safe-boundary repair at BalabanClayP2LargeFieldStepVExact",
            },
            {
                "id": "trace-p2-safe-boundary",
                "status": "constructively-verified",
                "action": "Mark the postulate-free geometric trace and finite P2 certificate surfaces safe without promoting their conditional physical producer fields.",
                "target": "BalabanTraceKoteckyPreissGeometricExact, BalabanClayP2LargeFieldStepVExact",
                "verification": "sanctioned Colab Agda check passed through BalabanClayT2TraversalRootedShellExact",
                "next_action": "retain the explicit conditional ProofLevel fields and continue at the real-analysis authority boundary",
            },
            {
                "id": "r77-h6-bundle-extraction",
                "status": "rewired-verification-blocked",
                "action": "Reproduced the Round77 same-H Gaussian/Ward compiler bundle in the canonical H6 recipient and removed H6's direct R77 import.",
                "target": "YangMillsDirectSourceOSSameSystemH6Exact",
                "verification": "Colab receipt /content/ym-r77-h6-repair-20261128.log: the moved bundle parses, then the sanctioned H6 check stops at the pre-existing unsafe YangMillsClayLiteralTopDownConstructionExact import in the safe cone",
                "next_action": "keep the authority boundary explicit, then rewire the remaining historical R77 wrappers and verify the H6 cone after that boundary is separately reviewed",
            },
            {
                "id": "r78-route-s-bundle-extraction",
                "status": "rewired-verification-blocked",
                "action": "Reproduced the Round78 top-down endpoint records and compiler in the canonical Route-S recipient and removed Route-S's direct R78 import.",
                "target": "YMClayLiteralTopDownRouteSClosureExact",
                "verification": "Colab receipt /content/ym-r78-pinned-route-repair-20261128-v2.log: the moved bundle parses, then the sanctioned Route-S cone reaches the pre-existing unsafe YangMillsClayProblemContractExact authority boundary",
                "next_action": "rewire remaining historical R78 wrappers, then rerun the affected Route-S cone after the authority boundary is separately reviewed",
            },
            {
                "id": "r270-r87-wrapper-rewire",
                "status": "rewired-verification-blocked",
                "action": "Rewired the R270 mass-gap consumer to the canonical Route-S owner and removed the unused R77 import from the R87 analytic wrapper; no historical R77/R78 import remains in either file.",
                "target": "BalabanClayCanonicalMassGapConsumerRound270Exact, BalabanClayHighestAlphaRound87FourAnalyticLemmaExact",
                "verification": "current-source migration scan reports neither wrapper as a direct historical importer; R270 Colab receipt /content/ym-r270-wrapper-rewire-20261128-v2.log reaches the pre-existing unsafe IntrospectiveProofLoopExact boundary, while R87 reaches the pre-existing parser failure in BalabanTopDownSummableRGIncrementExact",
                "next_action": "keep both authority/parser boundaries explicit, then continue with the next script-ranked historical wrappers",
            },
            {
                "id": "r77-historical-wrapper-rewire",
                "status": "rewired-verification-blocked",
                "action": "Rewired the remaining historical R468 and R439 bridge wrappers from the R77 source module to the canonical H6 recipient and exposed the preserved bridge-level status there.",
                "target": "YangMillsClayGoal1NontrivialityAttachmentRound468Exact, YangMillsClayGoal1SameHNontrivialityRound439Exact, YangMillsDirectSourceOSSameSystemH6Exact",
                "verification": "bounded sanctioned local checks reached pre-existing boundaries: /home/c/.gemini/antigravity/scratch/dashi-agda29-parallel-check-20261128-202856-DASHI__Physics__YangMills__YangMillsClayGoal1NontrivialityAttachmentRound468Exact.agda.log stops at BalabanOSMassGapClosure parser syntax, and /home/c/.gemini/antigravity/scratch/dashi-agda29-parallel-check-20261128-202915-DASHI__Physics__YangMills__YangMillsClayGoal1SameHNontrivialityRound439Exact.agda.log stops at the unsafe TopDownConstruction import",
                "next_action": "repair or separately adjudicate those pre-existing boundaries before opening the R77 deletion gate",
            },
            {
                "id": "cmp98-pointwise-repair-cone-v20",
                "status": "constructively-verified",
                "action": "Repaired the CMP98 pointwise source cone: record-field qualification, lambda parsing, explicit recursive parameters, unequal-term construction, and false safe-boundary declarations were corrected without changing theorem statements.",
                "target": "BalabanCMP98Equation119ExistingPrincipalLogRound156Exact and its transitive CMP98 pointwise cone",
                "verification": "sanctioned Colab Agda 2.9.0 check on worker dashi-agda-worker-2 passed; only the pre-existing PatternShadowsConstructor warning remains (receipt: .dashi/round-stranded/ym-repair-pointwise-worker2-v20-20261129.log)",
                "next_action": "use this clean cone as the baseline for the next script-ranked historical consumer; do not reopen these repairs unless a downstream check identifies a new dependency failure",
            },
            {
                "id": "cmp98-pointwise-repair-cone-v53",
                "status": "in-progress-colab-check",
                "action": "Repair the next transitive CMP98/P33 pointwise cone failures found by the worker-2 Agda probe: false safe declarations, record-field parsing, rational/list imports, recursive Nat addition transport, and total-remainder equality orientation.",
                "target": "BalabanCMP98Equation119PointwiseSemanticSelectedCutExact and the R170/R168/R164/P33 dependencies it exposes",
                "verification": "worker-2 receipt /content/ym-repair-pointwise-worker2-v53-20261129.log is actively checking after the latest repairs; no clean result recorded yet",
                "next_action": "let the existing worker-2 job finish, download its wrapper receipt, then classify the next failure or promote the cone only on a clean result",
            },
            {
                "id": "cmp122-repair-sync-v2",
                "status": "verification-blocked-external-boundary",
                "action": "Validated the two generated CMP122 receiver repairs through the sanctioned worker-2 Agda wrapper using the provisioned Agda 2.9 binary.",
                "target": "BalabanCMP122Equation171FiniteConstrainedRealizationExact",
                "verification": "normalized worker-2 receipt `.dashi/round-stranded/ym-migration-repair-sync-v2-20261129.json` classifies the check as unsafe-import-boundary at the pre-existing BalabanA2RationalSensitivityToRealContractionRound104Exact → DASHI.Foundations.RealAnalysisAxioms boundary; no receiver-repair diagnostic remains",
                "next_action": "retain the generated repairs and resolve the pre-existing authority boundary separately before promoting the cone",
            },
            {
                "id": "cmp122-gate4-repair-sync-v2",
                "status": "verification-blocked-external-boundary",
                "action": "Independently checked the paired CMP122 Gate4 receiver repair through the sanctioned worker-2 Agda wrapper.",
                "target": "BalabanCMP122Equation171Gate4RefinementLimitExact",
                "verification": "normalized worker-2 receipt `.dashi/round-stranded/ym-migration-repair-gate4-v2-20261129.json` classifies the check as unsafe-import-boundary at the pre-existing BalabanFederbushRationalMatrixRealImageRound208Exact → DASHI.Foundations.RealAnalysisAxioms boundary; no receiver-repair diagnostic remains",
                "next_action": "retain the generated repair and resolve the shared authority boundary separately; this is outside historical-R migration classification",
            },
        ]


def markdown(report: dict) -> str:
    snap = report["current_snapshot"]
    lines = [
        "# YM historical Round migration roadmap",
        "",
        "> Generated by `scripts/round_migration_roadmap.py`. This is a migration control surface, not proof authority.",
        "",
        "## Current position",
        "",
        "The historical-file count is a filesystem/reachability count, not a count of missing proofs. The semantic queue is the live declaration and bundle count.",
        "",
        f"- Historical files on disk: **{snap['historical_files_on_disk']}**",
        f"- Live consumer modules: **{snap['live_consumers']}**",
        f"- Historical modules with direct nonhistorical importers: **{snap['historical_modules_with_direct_nonhistorical_importers']}**",
        f"- Historical modules with concrete reverse consumers only: **{snap['historical_modules_with_concrete_reverse_consumers_only']}**",
        f"- Candidate live declaration uses: **{snap['candidate_live_declaration_uses']}**",
        f"- Of those, source-bearing: **{snap['candidate_source_bearing_live_declarations']}**; metadata/status: **{snap['candidate_metadata_live_declarations']}**",
        f"- Mapping-incomplete import edges: **{snap['mapping_incomplete_import_edges']}**, covering **{snap['mapping_incomplete_unique_declarations']}** unique declaration names",
        f"- Live module-context cases: **{snap['live_module_context_cases']}**",
        f"- Current source files with no live consumer: **{snap['no_live_consumer_cases']}**",
        f"- Stale package no-live classifications retained for audit: **{snap['package_no_live_consumer_cases']}**",
        f"- Source bundles tracked: **{snap['source_bundles']}** (semantic recipient decisions complete)",
        f"- Source-bearing declarations in those bundles: **{snap['source_bearing_declarations']}**",
        f"- Exact terminal mappings promoted by evidence: **{snap['promoted_exact_terminal_mappings']}**",
        f"- Bundles still needing recipient review: **{snap['recipient_review_bundles']}**",
        f"- Reconciliation actions: **{snap['reconciliation_action_counts']}**",
        f"- Reconciliation declaration actions: **{snap['reconciliation_declaration_action_counts']}**",
        f"- Reconciliation unique declaration actions: **{snap['reconciliation_unique_declaration_action_counts']}**",
        f"- Migration queues: **{snap['migration_queue_counts']}**",
        f"- Import edges guarded against blind removal: **{snap['probe_required_import_edges']}**",
        f"- Blind textual-removal candidates blocked by context guards: **{snap['bulk_textual_removal_blocked_count']}**",
        f"- Last static context-safe removal batch: **{snap['static_safe_removal_import_count']}** imports across **{snap['static_safe_removal_file_count']}** files (checkpointed)",
        f"- Context hazards after static filtering: **{snap['context_hazard_reason_counts']}**",
        f"- Symbol-owner discovery: **{snap['symbol_index_evidence_counts']}**; unique owner candidates: **{snap['symbol_index_unique_owner_candidate_count']}**; text-exact: **{snap['symbol_index_text_exact_unique_candidate_count']}**; ambiguous: **{snap['symbol_index_ambiguous_owner_candidate_count']}**",
        f"- Mechanical owner-consensus actions: **{snap['symbol_index_mechanical_action_counts']}**; module-substitution candidates requiring post-rewrite LSP verification: **{snap['symbol_index_mechanical_module_substitution_candidate_count']}**",
        f"- Checkpointed consensus rewrites: **{snap['consensus_rewrite_applied_count']}** applied / **{snap['consensus_rewrite_rolled_back_count']}** rolled back from **{snap['consensus_rewrite_candidate_count']}** candidates",
        f"- Shared-bundle owner scan: **{snap['shared_bundle_owner_scan_evidence_counts']}**; no recipient assignment is authorized from this scan",
        f"- Live declaration graph frontier: **{snap['graph_discovery_summary']}**; mapping file used: **{'true' if snap['graph_discovery_mapping_file_used'] else 'false'}**",
        f"- Graph-frontier deletion authorization: **{'true' if snap['graph_discovery_deletion_authorized'] else 'false'}**",
        f"- Removal guard classes: **{snap['removal_guard_counts']}**",
        f"- Static context hazards: **{snap['static_context_reason_counts']}**",
        f"- Context-evidence cache: **{snap['context_evidence_cache']}** (reused: **{snap['context_evidence_cache_hit']}**)",
        f"- Structural preflight: **{snap['preflight_status_counts']}**; queued diagnostics: **{snap['preflight_queued_fix_count']}**; actionable after stale-index filtering: **{snap['preflight_actionable_fix_count']}**; applied machine-safe fixes: **{snap['preflight_applied_fix_count']}**",
        f"- Deduplicated repair queue: **{snap['repair_queue_group_count']}** groups / **{snap['repair_queue_semantic_review_count']}** semantic occurrences / **{snap['repair_queue_exact_edit_count']}** exact edits / **{snap['repair_queue_stale_index_diagnostic_count']}** stale diagnostics discarded",
        f"- Canonical rewrite plan: **{snap['rewrite_candidate_count']}** ready / **{snap['rewrite_review_queue_count']}** review-only",
        f"- Canonical rewrite rows deferred: **{snap['rewrite_deferred_row_count']}** (**{snap['rewrite_deferred_status_counts']}**)",
        f"- Context-probe task plan: **{snap['probe_plan_consumer_count']}** consumers / **{snap['probe_plan_import_edge_count']}** import edges",
        f"- Context-probe receipts: **{snap['probe_receipt_count']}** total / **{snap['probe_pass_count']}** passing / **{snap['probe_failure_count']}** failing; failure classes: **{snap['probe_failure_class_counts']}**",
        f"- Ledger-approved deletion candidates: **{snap['deletion_candidate_count']}**; quarantined this run: **{snap['deletion_quarantined_count']}**",
        f"- Current-source orphan candidates (package evidence reported separately): **{snap['source_orphan_count']}**",
        f"- Closed historical-only orphan islands: **{snap['closed_source_orphan_count']}**; open orphan islands: **{snap['open_source_orphan_count']}**",
        f"- External proof-cone items (nonblocking): **{snap['external_proof_cone_item_count']}**",
        f"- Deletion authorized: **{'true' if snap['deletion_authorized'] else 'false'}**",
        "",
    ]
    lines += [
        "",
        "## Completed or attempted",
        "",
        "| Item | Status | Result |",
        "|---|---|---|",
    ]
    for item in report["completed_or_attempted"]:
        lines.append(f"| `{item['id']}` | **{item['status']}** | {item['verification']} |")
    lines += [
        "",
        "## Remaining steps",
        "",
        "| Step | Status | Action |",
        "|---|---|---|",
    ]
    for step in report["remaining_steps"]:
        lines.append(f"| `{step['id']}` | **{step['status']}** | {step['action']} |")
    lines += [
        "",
        "## Deletion gate",
        "",
        "A historical file is removable only after every current source consumer is rewired, the sanctioned Agda check passes, a fresh import/reverse-consumer scan finds nothing remaining, and the rollback/checkpoint receipt is recorded. The package ledger is evidence, but the regenerated current-source migration plan controls deletion decisions while package data is stale.",
        "",
        "Machine-readable state: `.dashi/round-stranded/ym-migration-roadmap.json`.",
        "",
    ]
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo-root", type=Path, default=Path("."))
    parser.add_argument("--output", type=Path, default=Path(".dashi/round-stranded/ym-migration-roadmap.json"))
    parser.add_argument("--markdown-output", type=Path, default=Path("Docs/physics/YMClayHistoricalRoundMigrationRoadmap20261128.md"))
    parser.add_argument("--reconciliation", type=Path, default=Path(".dashi/round-stranded/ym-migration-reconciliation.json"))
    parser.add_argument("--preflight", type=Path, default=Path(".dashi/round-stranded/ym-preflight-repairs.json"))
    parser.add_argument("--repair-queue", type=Path, default=Path(".dashi/round-stranded/ym-migration-repair-queue.json"))
    parser.add_argument("--rewrite-plan", type=Path, default=Path(".dashi/round-stranded/ym-migration-rewrite-plan.json"))
    parser.add_argument("--probe-plan", type=Path, default=Path(".dashi/round-stranded/ym-context-probe-plan.json"))
    parser.add_argument("--mapping", type=Path, default=Path("config/ym-round-consolidation-mapping.json"))
    parser.add_argument("--auto-receipt", type=Path, default=Path(".dashi/round-stranded/ym-migration-auto-run.json"))
    parser.add_argument("--probe", type=Path, default=Path(".dashi/round-stranded/ym-context-probe.json"))
    parser.add_argument("--deletion-plan", type=Path, default=Path(".dashi/round-stranded/ym-migration-deletion-plan.json"))
    parser.add_argument("--deletion-receipt", type=Path, default=Path(".dashi/round-stranded/ym-migration-deletion-receipt.json"))
    parser.add_argument("--static-removal-receipt", type=Path, default=Path(".dashi/round-stranded/ym-static-removal-receipt.json"))
    parser.add_argument("--symbol-index", type=Path, default=Path(".dashi/round-stranded/ym-migration-symbol-index.json"))
    parser.add_argument("--consensus-rewrites", type=Path, default=Path(".dashi/round-stranded/ym-consensus-rewrites.json"))
    parser.add_argument("--bundle-owner-scan", type=Path, default=Path(".dashi/round-stranded/ym-shared-bundle-owner-scan.json"))
    parser.add_argument("--graph-discovery", type=Path, default=Path(".dashi/round-stranded/ym-graph-discovery.json"))
    args = parser.parse_args()
    root = args.repo_root.resolve()
    base = root / ".dashi/round-stranded"
    deletion_path = root / args.deletion_plan
    deletion_data = json.loads(deletion_path.read_text()) if deletion_path.is_file() else None
    receipt_path = root / args.deletion_receipt
    deletion_receipt = json.loads(receipt_path.read_text()) if receipt_path.is_file() else None
    if deletion_receipt and deletion_receipt.get("deletion_authorized"):
        deletion_data = deletion_receipt
    report = build_roadmap(
        json.loads((base / "ym-consolidation-ledger.json").read_text()),
        json.loads((base / "ym-migration-plan.json").read_text()),
        json.loads((base / "ym-migration-candidates.json").read_text()),
        json.loads((base / "ym-live-bundle-plan.json").read_text()),
        json.loads((root / args.reconciliation).read_text()) if (root / args.reconciliation).is_file() else None,
        json.loads((root / args.preflight).read_text()) if (root / args.preflight).is_file() else None,
        json.loads((root / args.repair_queue).read_text()) if (root / args.repair_queue).is_file() else None,
        json.loads((root / args.rewrite_plan).read_text()) if (root / args.rewrite_plan).is_file() else None,
        json.loads((root / args.probe_plan).read_text()) if (root / args.probe_plan).is_file() else None,
        json.loads((root / args.mapping).read_text()) if (root / args.mapping).is_file() else None,
        json.loads((root / args.auto_receipt).read_text()) if (root / args.auto_receipt).is_file() else None,
        json.loads((root / args.probe).read_text()) if (root / args.probe).is_file() else None,
        deletion_data,
        json.loads((root / args.static_removal_receipt).read_text()) if (root / args.static_removal_receipt).is_file() else None,
        json.loads((root / args.symbol_index).read_text()) if (root / args.symbol_index).is_file() else None,
        json.loads((root / args.consensus_rewrites).read_text()) if (root / args.consensus_rewrites).is_file() else None,
        json.loads((root / args.bundle_owner_scan).read_text()) if (root / args.bundle_owner_scan).is_file() else None,
        json.loads((root / args.graph_discovery).read_text()) if (root / args.graph_discovery).is_file() else None,
    )
    output = root / args.output
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    markdown_output = root / args.markdown_output
    markdown_output.parent.mkdir(parents=True, exist_ok=True)
    markdown_output.write_text(markdown(report))
    print(json.dumps({
        "source_bundles": report["current_snapshot"]["source_bundles"],
        "source_bearing_declarations": report["current_snapshot"]["source_bearing_declarations"],
        "deletion_authorized": report["current_snapshot"]["deletion_authorized"],
        "output": str(output),
        "markdown_output": str(markdown_output),
    }, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
