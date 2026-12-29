import hashlib
import json
from pathlib import Path

from scripts.round_consolidation_ledger import build_ledger, is_historical_round_module, validate_mapping, _build_scoped_index
from scripts.round_migration_worklist import build_worklist
from scripts.round_migration_lifecycle import _probe_summary
from scripts.round_context_probe import apply_probed_batches, build_probe_plan, SPLITTABLE_FAILURE_CLASSES, _text
from scripts.round_migration_candidates import build_report
from scripts.round_migration_bundle_plan import build_plan
from scripts.round_migration_roadmap import build_roadmap
from scripts.round_migration_reconcile import build_reconciliation
from scripts.round_migration_repair import build_repair_plan, suggest_repairs
from scripts.round_migration_plan import (
    apply_unused_import_removals,
    agda_source_manifest,
    context_hazard_reasons,
    apply_static_safe_removals,
    imported_context_evidence,
    exported_names,
    static_context_reasons,
)
from scripts.round_migration_repair_queue import apply_generated_candidates, build_queue
from scripts.round_migration_rewrite import apply_rewrites, build_rewrite_plan
from scripts.round_migration_log_receipt import build_receipt
from scripts.round_migration_mapping import promote, terminal_exact_candidates
from scripts.round_migration_delete import apply_deletions, build_deletion_plan
from scripts.round_migration_preflight import _run
from scripts.round_migration_symbol_index import build_symbol_report, declaration_block_hash
from scripts.round_migration_consensus import apply_candidates
from scripts.round_migration_merge_probe_receipts import merge
from scripts.round_migration_reconcile import _external_probe_failure
from scripts.round_migration_bundle_owner_scan import build_report as build_bundle_owner_report
from scripts.round_migration_bundle_discovery import build_discovery
from scripts.round_migration_lifecycle import _probe_summary
from pathlib import Path

from scripts.round_consolidation_ledger import build_ledger, is_historical_round_module, validate_mapping, _build_scoped_index


ROOT = Path(__file__).resolve().parents[1]


def test_bundle_discovery_keeps_live_source_chain_out_of_bookkeeping(tmp_path):
    source = tmp_path / "DASHI" / "Physics" / "YangMills"
    source.mkdir(parents=True)
    (source / "Round1Exact.agda").write_text(
        "module DASHI.Physics.YangMills.Round1Exact where\n"
        "import DASHI.Physics.YangMills.Round2Exact\n"
        "thing : Set\nthing = Set\n",
        encoding="utf-8",
    )
    (source / "Round2Exact.agda").write_text(
        "module DASHI.Physics.YangMills.Round2Exact where\n"
        "thing2 : Set\nthing2 = Set\n",
        encoding="utf-8",
    )
    (source / "Canonical.agda").write_text(
        "module DASHI.Physics.YangMills.Canonical where\n"
        "import DASHI.Physics.YangMills.Round1Exact using (thing)\n",
        encoding="utf-8",
    )
    ledger = {
        "terminal_recipients": [
            "DASHI.Physics.YangMills.Canonical"
        ],
        "modules": [
            {"module": "DASHI.Physics.YangMills.Round1Exact"},
            {"module": "DASHI.Physics.YangMills.Round2Exact"},
        ],
    }
    report = build_discovery(tmp_path, ledger)
    assert report["bundle_count"] == 1
    bundle = report["bundles"][0]
    assert bundle["kind"] == "live-source-bundle"
    assert bundle["recipient_status"] == "single-terminal-route"
    assert bundle["terminal_route_candidates"] == [
        "DASHI.Physics.YangMills.Canonical"
    ]
    assert bundle["historical_module_count"] == 2


def test_context_probe_splits_only_elaboration_failures():
    assert "unequal-terms" in SPLITTABLE_FAILURE_CLASSES
    assert "checker-infrastructure-or-unclassified" not in SPLITTABLE_FAILURE_CLASSES


def test_context_probe_timeout_output_normalizes_bytes():
    assert _text(b"timeout output") == "timeout output"
    assert _text(None) == ""
    assert _text("plain text") == "plain text"


def test_external_probe_receipts_merge_fail_closed_and_deduplicated():
    receipt = {
        "batch_key": "k1",
        "command": "DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh X.agda",
        "consumer": "DASHI.Live",
        "status": "probe-fail",
    }
    merged, added = merge({"schema_version": 2, "receipts": [receipt]},
                          [{"receipt": receipt}])
    assert added == []
    assert merged["receipt_count"] == 1
    assert merged["deletion_authorized"] is False


def test_probe_summary_separates_external_proof_cone_failures():
    result = _probe_summary({"receipts": [{
        "consumer": "DASHI.Live",
        "status": "probe-fail",
        "failure_class": "unsafe-import-boundary",
    }]})
    assert result["DASHI.Live"] == "external-proof-cone"


def test_reconciliation_recognizes_external_probe_failure():
    assert _external_probe_failure([{
        "status": "probe-fail",
        "failure_class": "parse-error",
    }])
    assert not _external_probe_failure([{"status": "probe-pass"}])


def test_shared_bundle_owner_scan_is_fail_closed(tmp_path):
    source = tmp_path / "DASHI" / "Canonical.agda"
    source.parent.mkdir(parents=True)
    source.write_text("module DASHI.Canonical where\nOther : Set\nOther = Set\n", encoding="utf-8")
    report = build_bundle_owner_report(tmp_path, {"shared_structural_bundles": [{
        "historical_module": "DASHI.Round1",
        "recipient_status": "recipient-review-required",
        "declarations": [{"name": "Missing"}],
    }]})
    assert report["evidence_counts"] == {"no-current-owner": 1}
    assert report["policy"]["no_recipient_assignment"] is True


def test_lsp_preflight_timeout_is_recorded_not_propagated(tmp_path):
    fake = tmp_path / "slow-checker"
    fake.write_text("#!/bin/sh\nsleep 1\n", encoding="utf-8")
    fake.chmod(0o755)
    result = _run(fake, tmp_path, "Target.agda", 0.01)
    assert result["status"] == "preflight-timeout"
    assert result["timeout_seconds"] == 0.01


def test_symbol_index_separates_unique_and_ambiguous_same_name_candidates(tmp_path):
    (tmp_path / "DASHI" / "Canonical.agda").parent.mkdir(parents=True)
    (tmp_path / "DASHI" / "Canonical.agda").write_text(
        "module DASHI.Canonical where\nanswer : Set\nanswer = Set\n",
        encoding="utf-8",
    )
    report = build_symbol_report(
        tmp_path,
        {"rows": [{
            "status": "mapping-incomplete",
            "consumer": "DASHI.Live",
            "consumer_path": "DASHI/Live.agda",
            "line": 3,
            "historical_module": "DASHI.Round1",
            "used_names": ["answer", "missing"],
        }]},
        {"rows": []},
        {"declarations": {}},
    )
    assert report["evidence_counts"]["same-name-unique"] == 1
    assert report["evidence_counts"]["no-symbol-match"] == 1


def test_symbol_owner_index_ignores_generated_cache_trees(tmp_path):
    source = tmp_path / "DASHI" / "Canonical.agda"
    source.parent.mkdir(parents=True)
    source.write_text(
        "module DASHI.Canonical where\nanswer : Set\nanswer = Set\n",
        encoding="utf-8",
    )
    shadow = tmp_path / ".cache" / "shadow" / "DASHI" / "Wrong.agda"
    shadow.parent.mkdir(parents=True)
    shadow.write_text(
        "module DASHI.Wrong where\nanswer : Set\nanswer = Set\n",
        encoding="utf-8",
    )
    from scripts.round_migration_symbol_index import build_symbol_declarations
    owners = build_symbol_declarations(tmp_path, {"answer"})
    assert owners["answer"] == ("DASHI.Canonical",)


def test_symbol_index_marks_complete_unique_owner_as_mechanical_candidate(tmp_path):
    source = tmp_path / "DASHI" / "Canonical.agda"
    source.parent.mkdir(parents=True)
    source.write_text(
        "module DASHI.Canonical where\nanswer : Set\nanswer = Set\n",
        encoding="utf-8",
    )
    report = build_symbol_report(
        tmp_path,
        {"rows": [{
            "status": "mapping-incomplete",
            "consumer": "DASHI.Live",
            "consumer_path": "DASHI/Live.agda",
            "line": 3,
            "historical_module": "DASHI.Round1",
            "import_alias": "R1",
            "open_import": False,
            "context_hazard_reasons": ["module-alias-scope"],
            "used_names": ["answer"],
        }]},
        {"rows": []},
        {"declarations": {}},
        {"answer": ("DASHI.Canonical",)},
    )
    assert report["mechanical_module_substitution_candidate_count"] == 1
    assert report["rows"][0]["mechanical_rewrite"]["preserve_alias"] is True
    assert report["mechanical_module_substitution_candidates"][0]["requires_lsp_recheck"] is True


def test_consensus_rewrite_applies_only_after_clean_post_check(tmp_path):
    source = tmp_path / "DASHI" / "Live.agda"
    source.parent.mkdir(parents=True)
    source.write_text(
        "module DASHI.Live where\nimport DASHI.Round1 as R1\n",
        encoding="utf-8",
    )
    checker = tmp_path / "checker"
    checker.write_text("#!/bin/sh\nprintf '{\"status\":\"clean\"}'\n", encoding="utf-8")
    checker.chmod(0o755)
    candidate = {
        "consumer": "DASHI.Live",
        "consumer_path": "DASHI/Live.agda",
        "line": 2,
        "historical_module": "DASHI.Round1",
        "canonical_module": "DASHI.Canonical",
        "import_alias": "R1",
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    }
    result = apply_candidates(
        tmp_path,
        {"mechanical_module_substitution_candidates": [candidate]},
        {"reports": [{"target": "DASHI/Live.agda", "status": "clean"}]},
        tmp_path / "checkpoints", checker, 1.0, True,
    )
    assert result["applied_count"] == 1
    assert "DASHI.Canonical" in source.read_text(encoding="utf-8")


def test_declaration_block_hash_requires_identical_normalized_text(tmp_path):
    for module in ("DASHI.Round1", "DASHI.Canonical"):
        path = tmp_path / Path(*module.split(".")).with_suffix(".agda")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(
            f"module {module} where\nanswer : Set\nanswer = Set\n",
            encoding="utf-8",
        )
    assert declaration_block_hash(tmp_path, "DASHI.Round1", "answer") == \
        declaration_block_hash(tmp_path, "DASHI.Canonical", "answer")


def test_deletion_gate_requires_ledger_approval_and_quarantines_by_hash(tmp_path):
    source = tmp_path / "DASHI" / "Round7.agda"
    source.parent.mkdir()
    source.write_text("module DASHI.Round7 where\n", encoding="utf-8")
    ledger = {"modules": [{
        "module": "DASHI.Round7",
        "path": "DASHI/Round7.agda",
        "safe_to_delete": True,
        "nonhistorical_importers": [],
        "reverse_cone_nonhistorical_consumers": [],
        "migration_action": "delete-orphan-after-import-scan",
    }]}
    report = build_deletion_plan(tmp_path, ledger, {"DASHI.Round7"})
    assert report["candidate_count"] == 1
    applied = apply_deletions(tmp_path, report, tmp_path / "quarantine")
    assert applied[0]["status"] == "quarantined"
    assert not source.exists()
    assert (tmp_path / "quarantine" / "DASHI" / "Round7.agda").exists()


def test_deletion_plan_reports_source_orphans_separately_from_package_gate(tmp_path):
    source = tmp_path / "DASHI" / "Round8.agda"
    source.parent.mkdir()
    source.write_text("module DASHI.Round8 where\n", encoding="utf-8")
    ledger = {"modules": [{
        "module": "DASHI.Round8",
        "path": "DASHI/Round8.agda",
        "safe_to_delete": False,
        "nonhistorical_importers": [],
        "reverse_cone_nonhistorical_consumers": [],
        "reverse_cone_umbrella_consumers": [],
        "package_ids": ["stale-package"],
    }]}
    report = build_deletion_plan(tmp_path, ledger, set(), include_source_orphans=True)
    assert report["source_orphan_count"] == 1
    assert report["candidate_count"] == 0
    assert report["blocked"][0]["reason"] == "missing-clean-verification-receipt"


def test_deletion_plan_separates_closed_historical_orphan_islands(tmp_path):
    for name in ("Round8", "Round9"):
        path = tmp_path / "DASHI" / f"{name}.agda"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"module DASHI.{name} where\n", encoding="utf-8")
    ledger = {"modules": [
        {"module": "DASHI.Round8", "path": "DASHI/Round8.agda",
         "safe_to_delete": False, "nonhistorical_importers": [],
         "reverse_cone_nonhistorical_consumers": [],
         "reverse_cone_umbrella_consumers": [], "importers": ["DASHI.Round9"]},
        {"module": "DASHI.Round9", "path": "DASHI/Round9.agda",
         "safe_to_delete": False, "nonhistorical_importers": [],
         "reverse_cone_nonhistorical_consumers": [],
         "reverse_cone_umbrella_consumers": [], "importers": []},
    ]}
    report = build_deletion_plan(tmp_path, ledger, set(), include_source_orphans=True)
    assert report["closed_source_orphan_count"] == 2
    assert report["open_source_orphan_count"] == 0
    authorized = build_deletion_plan(
        tmp_path, ledger, set(), include_source_orphans=True,
        authorize_closed_orphans=True,
    )
    assert authorized["candidate_count"] == 2
    assert all(
        item["authorization_basis"] == "closed-source-orphan-island"
        for item in authorized["candidates"]
    )


def test_deletion_plan_blocks_orphan_with_external_reverse_importer(tmp_path):
    target = tmp_path / "DASHI" / "Round10.agda"
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text("module DASHI.Round10 where\n", encoding="utf-8")
    ledger = {"modules": [
        {"module": "DASHI.Round10", "path": "DASHI/Round10.agda",
         "safe_to_delete": False, "nonhistorical_importers": [],
         "reverse_cone_nonhistorical_consumers": [],
         "reverse_cone_umbrella_consumers": [], "importers": ["DASHI.LiveConsumer"]},
    ]}
    report = build_deletion_plan(
        tmp_path, ledger, set(), include_source_orphans=True,
        authorize_closed_orphans=True,
    )
    assert report["candidate_count"] == 0
    assert report["closed_source_orphan_count"] == 0
    assert report["open_source_orphan_count"] == 1


def test_terminal_exact_mapping_promotion_is_fail_closed():
    report = {
        "mapping_candidates": [
            {"source": "DASHI.Round1.x", "target": "DASHI.Round2.x",
             "evidence": "exact-unique", "target_is_terminal_recipient": True},
            {"source": "DASHI.Round1.y", "target": "DASHI.Canonical.y",
             "evidence": "signature-only", "target_is_terminal_recipient": True},
            {"source": "DASHI.Round1.z", "target": "DASHI.Canonical.z",
             "evidence": "exact-unique", "target_is_terminal_recipient": False},
            {"source": "DASHI.Round1.w", "target": "DASHI.Canonical.w",
             "evidence": "exact-unique", "target_is_terminal_recipient": True},
        ]
    }
    candidates = terminal_exact_candidates(report)
    assert [row["source"] for row in candidates] == ["DASHI.Round1.w"]
    mapping, promoted = promote({"declarations": {}}, candidates)
    assert mapping["declarations"] == {"DASHI.Round1.w": "DASHI.Canonical.w"}
    assert len(promoted) == 1


def test_import_context_evidence_detects_hidden_agda_surfaces(tmp_path):
    source = tmp_path / "Source.agda"
    source.write_text(
        "module Source where\n"
        "open import Other public\n"
        "instance\n"
        "  inst : Set\n"
        "  inst = Set\n"
        "_◇_ : Set → Set → Set\n"
        "_◇_ = λ A B → A\n"
        "module Nested where\n"
        "  x : Set\n"
        "  x = Set\n"
    )
    evidence = imported_context_evidence(source)
    assert evidence["exported_instance_evidence"] is True
    assert evidence["exported_operator_evidence"] is True
    assert evidence["module_surface_evidence"] is True
    assert "public-reexports" in evidence["reasons"]


def test_explicit_using_import_without_hidden_surface_can_be_static_only():
    item = {"open": False, "alias": None, "rest": " using (foo)"}
    assert "using-scope" in static_context_reasons(Path("Consumer.agda"), item, ("foo",), {})
    assert "no-using-clause" in static_context_reasons(
        Path("Consumer.agda"), {"open": False, "alias": None, "rest": ""}, None, {}
    )


def test_legacy_removal_refuses_context_sensitive_rows(tmp_path):
    consumer = tmp_path / "Consumer.agda"
    consumer.write_text(
        "module Consumer where\n"
        "open import Historical\n"
        "open import Explicit using (unused)\n"
    )
    plan = {
        "rows": [
            {
                "consumer_path": "Consumer.agda",
                "line": 2,
                "historical_module": "Historical",
                "status": "unused-import-remove-or-recheck",
                "textual_removal_class": "context-sensitive",
                "removal_guard": "probe-required",
            },
            {
                "consumer_path": "Consumer.agda",
                "line": 3,
                "historical_module": "Explicit",
                "status": "unused-import-remove-or-recheck",
                "textual_removal_class": "static-explicit-using",
                "removal_guard": "static-explicit-using-only",
            },
        ]
    }
    assert apply_unused_import_removals(tmp_path, plan) == 1
    remaining = consumer.read_text()
    assert "open import Historical" in remaining
    assert "open import Explicit" not in remaining


def test_rewrite_plan_only_switches_complete_explicit_mapping(tmp_path):
    source = tmp_path / "Consumer.agda"
    source.write_text(
        "module Consumer where\n"
        "open import Historical using (thing)\n"
        "use : Set\n"
        "use = thing\n"
    )
    plan = build_rewrite_plan(tmp_path, {"rows": [{
        "consumer_path": "Consumer.agda",
        "line": 2,
        "historical_module": "Historical",
        "status": "rewrite-ready",
        "imported_names": ["thing"],
        "mapped_declarations": {"thing": "Canonical::thing"},
    }]})
    assert plan["candidate_count"] == 1
    result = apply_rewrites(tmp_path, plan, tmp_path / "checkpoints")
    assert result[0]["status"] == "applied"
    assert "open import Canonical using (thing)" in source.read_text()


def test_rewrite_plan_queues_open_import_for_review(tmp_path):
    source = tmp_path / "Consumer.agda"
    source.write_text("module Consumer where\nopen import Historical\n")
    plan = build_rewrite_plan(tmp_path, {"rows": [{
        "consumer_path": "Consumer.agda",
        "line": 2,
        "historical_module": "Historical",
        "status": "rewrite-ready",
        "imported_names": None,
        "mapped_declarations": {"thing": "Canonical::thing"},
    }]})
    assert plan["candidate_count"] == 0
    assert plan["review_queue"][0]["reason"] == "open-or-unrestricted-import"


def test_import_context_evidence_follows_local_import_closure(tmp_path):
    (tmp_path / "Other.agda").write_text(
        "module Other where\ninstance\n  i : Set\n  i = Set\n"
    )
    source = tmp_path / "Source.agda"
    source.write_text("module Source where\nimport Other public\nvalue : Set\nvalue = Set\n")
    evidence = imported_context_evidence(source, tmp_path)
    assert "transitive-exported-instances" in evidence["reasons"]
    assert evidence["exported_instance_evidence"] is True


def test_non_public_import_does_not_export_child_context(tmp_path):
    (tmp_path / "Other.agda").write_text(
        "module Other where\ninstance\n  i : Set\n  i = Set\n"
    )
    source = tmp_path / "Source.agda"
    source.write_text("module Source where\nimport Other\nvalue : Set\nvalue = Set\n")
    evidence = imported_context_evidence(source, tmp_path)
    assert evidence["reasons"] == []


def test_exported_name_closure_follows_public_wrapper(tmp_path):
    (tmp_path / "Leaf.agda").write_text(
        "module Leaf where\nleafValue : Set\nleafValue = Set\n"
    )
    wrapper = tmp_path / "Wrapper.agda"
    wrapper.write_text("module Wrapper where\nimport Leaf public\n")
    assert exported_names(wrapper, tmp_path) == ("leafValue",)


def test_unrestricted_import_without_hidden_surface_is_static_safe():
    reasons = static_context_reasons(
        Path("Consumer.agda"),
        {"open": False, "alias": None, "rest": ""},
        None,
        {},
    )
    assert "no-using-clause" in reasons
    assert context_hazard_reasons(reasons) == []


def test_direct_instance_surface_still_requires_probe():
    reasons = static_context_reasons(
        Path("Consumer.agda"),
        {"open": False, "alias": None, "rest": ""},
        None,
        {"reasons": ["exported-instances"]},
    )
    assert context_hazard_reasons(reasons) == ["exported-instances"]


def test_consumer_shape_hint_is_not_a_hidden_context_hazard():
    reasons = static_context_reasons(
        Path("EverythingValidation.agda"),
        {"open": False, "alias": None, "rest": ""},
        None,
        {},
    )
    assert "aggregation-or-validation-surface" in reasons
    assert context_hazard_reasons(reasons) == []


def test_static_safe_removal_is_hash_checkpointed(tmp_path):
    source = tmp_path / "Consumer.agda"
    source.write_text(
        "module Consumer where\n"
        "import Historical\n"
        "value : Set\n"
        "value = Set\n"
    )
    plan = {"rows": [{
        "consumer_path": "Consumer.agda",
        "line": 2,
        "historical_module": "Historical",
        "status": "unused-import-remove-or-recheck",
        "removal_guard": "static-context-safe",
    }]}
    result = apply_static_safe_removals(tmp_path, plan, tmp_path / "checkpoints")
    assert result[0]["status"] == "applied"
    assert "import Historical" not in source.read_text()
    assert (tmp_path / "checkpoints" / "Consumer.agda").exists()


def test_agda_context_manifest_invalidates_on_source_change(tmp_path):
    source = tmp_path / "Source.agda"
    source.write_text("module Source where\nvalue : Set\nvalue = Set\n")
    first = agda_source_manifest(tmp_path)
    assert first == {"Source.agda": first["Source.agda"]}
    source.write_text("module Source where\nvalue : Set₁\nvalue = Set\n")
    second = agda_source_manifest(tmp_path)
    assert second["Source.agda"] != first["Source.agda"]


def test_repair_queue_deduplicates_likely_projection_repairs():
    diagnostic = {
        "id": "one",
        "root_cause": "unapplied-dependent-projection",
        "found": "Carrier",
        "expected": "Carrier <AlternativeCarrier receiver>",
        "hint": "Apply Carrier to its model.",
        "line": 10,
        "column": 3,
        "fixes": [{"applicability": "likely", "edits": [], "title": "apply receiver"}],
    }
    report = build_queue({
        "target_count": 2,
        "reports": [
            {"target": "A.agda", "status": "fix-queued", "checks": [{"diagnostic": diagnostic}]},
            {"target": "B.agda", "status": "fix-queued", "checks": [{"diagnostic": {**diagnostic, "id": "two", "line": 20}}]},
        ],
    })
    assert report["semantic_review_count"] == 2
    assert report["automatable_exact_edit_count"] == 0
    assert len(report["groups"]) == 1
    assert len(report["groups"][0]["occurrences"]) == 2


def test_repair_queue_applies_generated_receiver_with_checkpoint(tmp_path):
    source = tmp_path / "A.agda"
    source.write_text(
        "module A where\n"
        "proof : Set\n"
        "proof = Eq171.equation171DefinesTOperationMass _ cutoff slow\n"
    )
    diagnostic = {
        "id": "exact",
        "root_cause": "implicit-projection-receiver",
        "message": "Eq171.equation171DefinesTOperationMass uses '_' for its receiver, although source is a matching binder in scope",
        "line": 3,
        "column": 10,
        "found": "_",
        "fixes": [{"applicability": "likely", "edits": []}],
    }
    report = build_queue(
        {"target_count": 1, "reports": [{"target": "A.agda", "checks": [{"diagnostic": diagnostic}]}]},
        tmp_path,
    )
    assert report["generated_candidate_count"] == 1
    result = apply_generated_candidates(tmp_path, report, tmp_path / "checkpoints")
    assert result[0]["status"] == "applied"
    assert "DefinesTOperationMass source" in source.read_text()
    assert result[0]["checkpoint"]


def test_probe_applier_rejects_unattributed_pass_receipt(tmp_path):
    consumer = tmp_path / "Consumer.agda"
    consumer.write_text(
        "module Consumer where\n"
        "open import Historical\n"
    )
    source_hash = hashlib.sha256(consumer.read_bytes()).hexdigest()
    probe = {
        "receipts": [{
            "status": "probe-pass",
            "consumer_path": "Consumer.agda",
            "source_sha256": source_hash,
            "removed_imports": [{"historical_module": "Historical", "line": 2}],
        }]
    }
    result = apply_probed_batches(tmp_path, probe, tmp_path / "checkpoints")
    assert result == []
    assert "open import Historical" in consumer.read_text()


def test_context_probe_plan_is_deterministic_and_nonmutating():
    audit = {"rows": [
        {"consumer": "DASHI.Live", "consumer_path": "DASHI/Live.agda",
         "historical_module": "DASHI.RoundB", "line": 12},
        {"consumer": "DASHI.Live", "consumer_path": "DASHI/Live.agda",
         "historical_module": "DASHI.RoundA", "line": 4},
    ]}
    first = build_probe_plan(audit)
    second = build_probe_plan(audit)
    assert first == second
    assert first["consumer_count"] == 1
    assert first["import_edge_count"] == 2
    assert [item["line"] for item in first["tasks"][0]["imports"]] == [4, 12]
    assert first["agda_invoked"] is False


def test_log_receipt_classifies_unsafe_boundary_as_external(tmp_path):
    log = tmp_path / "check.log"
    log.write_text("error: [CoInfectiveImport] unsafe import boundary\n")
    receipt = build_receipt(log, "Target.agda", "worker-2")
    assert receipt["failure_class"] == "unsafe-import-boundary"
    assert receipt["classification"] == "external-proof-cone"
    assert receipt["deletion_authorized"] is False


def test_round_detection_is_conservative():
    assert is_historical_round_module("DASHI.Physics.YangMills.FooRound123Exact", Path("FooRound123Exact.agda"))
    assert is_historical_round_module("DASHI.Physics.YangMills.R578", Path("R578.agda"))
    assert not is_historical_round_module("DASHI.Physics.YangMills.CanonicalClay", Path("CanonicalClay.agda"))


def test_real_ledger_fails_closed_for_current_historical_modules():
    ledger = build_ledger(
        ROOT,
        ROOT / ".dashi/round-stranded/ym-packages.jsonl",
        ROOT / "Docs/physics/YMClayEndpointPhaseLemmaManifest20261108.json",
    )
    assert ledger["historical_module_count"] > 0
    assert ledger["blocked_module_count"] > 0
    assert ledger["safe_to_delete_count"] < ledger["historical_module_count"]
    assert "deletion_policy" in ledger
    assert ledger["migration_goal"].startswith("remove every historical")
    assert sum(ledger["migration_action_counts"].values()) == ledger["historical_module_count"]
    assert ledger["migration_action_counts"]["rewire-nonhistorical-consumers"] > 0
    assert ledger["migration_action_counts"]["delete-orphan-after-import-scan"] >= 0
    assert ledger["migration_action_counts"]["rewire-umbrella-consumers"] >= 0
    assert ledger["migration_action_counts"]["delete-historical-island-after-import-scan"] >= 0
    assert ledger["migration_action_counts"]["delete-orphan-after-import-scan"] > 0
    assert ledger["migration_action_counts"]["rewire-umbrella-consumers"] > 0
    assert ledger["migration_action_counts"]["delete-historical-island-after-import-scan"] > 0
    assert all(
        "DASHI.Physics.YangMills.Everything" not in row["canonical_consumer_modules"]
        for row in ledger["modules"]
    )


def test_mapping_rejects_round_to_round_consolidation():
    index = _build_scoped_index(ROOT, ROOT / "DASHI/Physics/YangMills")
    errors = validate_mapping(
        {
            "DASHI.Physics.YangMills.BalabanCMP116LiteralMarkedChargingRound416Exact::x":
            "DASHI.Physics.YangMills.BalabanCMP116CanonicalR406MixedLogRound420Exact::x"
            "DASHI.Physics.YangMills.YangMillsClayCriticalPathRound578Exact::criticalPathCompilerMachineChecked":
            "DASHI.Physics.YangMills.YangMillsClayCriticalPathRound572Exact::round572CriticalPathCompilerLevel"
        },
        index,
    )
    assert any("target must be non-Round" in error for error in errors)


def test_migration_worklist_groups_reverse_cone_consumers_without_mapping_them():
    ledger = {
        "repo_root": "/repo",
        "terminal_recipients": ["DASHI.CanonicalClay"],
        "modules": [
            {
                "module": "DASHI.Round7Exact",
                "terminal_recipient_candidates": ["DASHI.CanonicalClay"],
                "preferred_canonical_targets": [],
                "reverse_cone_nonhistorical_consumers": ["DASHI.LiveConsumer"],
                "nonhistorical_importers": ["DASHI.LiveConsumer"],
            },
            {
                "module": "DASHI.Round8Exact",
                "terminal_recipient_candidates": ["DASHI.CanonicalClay"],
                "preferred_canonical_targets": [],
                "reverse_cone_nonhistorical_consumers": ["DASHI.LiveConsumer"],
                "nonhistorical_importers": [],
            },
        ],
    }
    worklist = build_worklist(ledger)
    assert worklist["live_consumer_count"] == 1
    row = worklist["rows"][0]
    assert row["historical_module_count"] == 2
    assert row["direct_historical_imports"] == ["DASHI.Round7Exact"]
    assert row["reverse_cone_only"] == ["DASHI.Round8Exact"]
    assert row["review_status"] == "needs-semantic-review"
    assert row["ranked_canonical_candidates"][0]["module"] == "DASHI.CanonicalClay"


def test_probe_summary_keeps_batch_pass_distinct_from_authorization():
    summary = _probe_summary({
        "schema_version": 2,
        "receipts": [{"consumer": "DASHI.Live", "status": "probe-pass"}],
        "deletion_authorized": False,
    })
    assert summary == {"DASHI.Live": "batch-probe-pass"}
    assert _probe_summary({
        "receipts": [
            {"consumer": "DASHI.Live", "status": "probe-pass"},
            {"consumer": "DASHI.Live", "status": "probe-fail"},
        ]
    })["DASHI.Live"] == "probe-failed-or-incomplete"


def test_lifecycle_consumes_probe_receipts_for_removable_batches():
    from scripts.round_migration_lifecycle import build_lifecycle
    plan = {"rows": [{
        "consumer": "DASHI.Live",
        "consumer_path": "DASHI/Live.agda",
        "historical_module": "DASHI.Round7Exact",
        "line": 2,
        "used_names": [],
        "status": "unused-import-remove-or-recheck",
    }]}
    reconciliation = {"rows": [{
        "consumer": "DASHI.Live",
        "historical_module": "DASHI.Round7Exact",
        "line": 2,
        "action": "probe-removable-batch",
        "declaration_actions": [],
    }]}
    lifecycle = build_lifecycle(
        {"historical_module_count": 1}, plan,
        {"receipts": [{"consumer": "DASHI.Live", "status": "probe-pass"}]},
        reconciliation=reconciliation,
    )
    assert lifecycle["rows"][0]["lifecycle_state"] == "context-probed-batch-pass"


def test_candidate_generator_rejects_generic_and_empty_hash_evidence(tmp_path):
    source = tmp_path / "packages.jsonl"
    packages = [
        {
            "package_id": "exact",
            "archive_status": "SUPERSEDED_EXACT",
            "selected_canonical_owner": "DASHI.CanonicalClay",
            "nonround_matches": [{
                "module": "DASHI.CanonicalClay", "name": "canonicalThing",
                "signature_sha256": "sig", "body_sha256": "body",
                "symbol_id": "DASHI.CanonicalClay.canonicalThing",
            }],
            "declarations": [{
                "module": "DASHI.Round1Exact", "name": "oldThing",
                "signature_sha256": "sig", "body_sha256": "body",
                "symbol_id": "DASHI.Round1Exact.oldThing",
            }],
        },
        {
            "package_id": "generic",
            "nonround_matches": [{
                "module": "DASHI.Other", "name": "proofLevel",
                "signature_sha256": "same", "body_sha256": "a",
            }, {
                "module": "DASHI.Other2", "name": "proofLevel2",
                "signature_sha256": "same", "body_sha256": "b",
            }],
            "declarations": [{
                "module": "DASHI.Round2Exact", "name": "generic",
                "signature_sha256": "same", "body_sha256": "",
            }],
        },
    ]
    source.write_text("\n".join(json.dumps(row) for row in packages) + "\n")
    report = build_report(source)
    assert report["status_counts"] == {"exact-selected-owner": 1, "signature-only": 1}
    assert report["mapping_candidate_count"] == 1
    assert report["mapping_candidates"][0]["target"] == "DASHI.CanonicalClay.canonicalThing"


def test_candidate_generator_groups_repeated_ambiguous_evidence(tmp_path):
    source = tmp_path / "packages.jsonl"
    match = {
        "module": "DASHI.CanonicalA", "name": "proofA",
        "signature_sha256": "sig", "body_sha256": "body",
    }
    rows = []
    for number in (1, 2):
        rows.append({
            "package_id": str(number),
            "nonround_matches": [match, {
                "module": "DASHI.CanonicalB", "name": "proofB",
                "signature_sha256": "sig", "body_sha256": "body",
            }],
            "declarations": [{
                "module": f"DASHI.Round{number}Exact", "name": "old",
                "signature_sha256": "sig", "body_sha256": "body",
            }],
        })
    source.write_text("\n".join(json.dumps(row) for row in rows) + "\n")
    report = build_report(source)
    assert report["status_counts"] == {"exact-ambiguous": 2}
    assert report["review_group_count"] == 1
    assert report["review_groups"][0]["declaration_count"] == 2


def test_live_bundle_plan_records_semantic_actions():
    report = build_plan(
        ROOT,
        json.loads((ROOT / ".dashi/round-stranded/ym-migration-candidates.json").read_text()),
        json.loads((ROOT / ".dashi/round-stranded/ym-consolidation-ledger.json").read_text()),
        json.loads((ROOT / ".dashi/round-stranded/ym-migration-plan.json").read_text()),
    )
    assert report["schema_version"] == 3
    assert report["declaration_count"] == 6
    assert all(bundle["semantic_actions_complete"] for bundle in report["bundles"])
    assert report["shared_structural_bundle_count"] == 3
    assert report["shared_structural_declaration_count"] == 4
    structural = {
        bundle["historical_module"]: bundle
        for bundle in report["shared_structural_bundles"]
    }
    assert structural[
        "DASHI.Physics.YangMills.BalabanUnifiedPresentCutSchwingerRecoveryRound140Exact"
    ]["recipient_status"] == "status-owner-review-required"
    assert structural[
        "DASHI.Physics.YangMills.BalabanBetaDrivenCMP119ResidualFamilyRound219Exact"
    ]["recipient_status"] == "recipient-review-required"
    assert structural[
        "DASHI.Physics.YangMills.BalabanFiniteVolumeReopeningPresentationRound283Exact"
    ]["recipient_status"] == "recipient-review-required"
    actions = {
        declaration["name"]: declaration["migration_action"]
        for bundle in report["bundles"]
        for declaration in bundle["declarations"]
    }
    assert actions["continuumYM"].startswith("retain-as-field")
    assert actions["literalClaySolutionFromTopDownThree"].startswith("inline-into-route-s")


def test_migration_roadmap_separates_filesystem_count_from_semantic_queue():
    base = ROOT / ".dashi/round-stranded"
    roadmap = build_roadmap(
        json.loads((base / "ym-consolidation-ledger.json").read_text()),
        json.loads((base / "ym-migration-plan.json").read_text()),
        json.loads((base / "ym-migration-candidates.json").read_text()),
        json.loads((base / "ym-live-bundle-plan.json").read_text()),
    )
    snapshot = roadmap["current_snapshot"]
    assert snapshot["historical_files_on_disk"] == json.loads(
        (base / "ym-consolidation-ledger.json").read_text()
    )["historical_module_count"]
    assert snapshot["historical_files_on_disk"] > snapshot["source_bundles"]
    ledger = json.loads((base / "ym-consolidation-ledger.json").read_text())
    assert snapshot["historical_modules_with_direct_nonhistorical_importers"] == sum(
        bool(row.get("nonhistorical_importers")) for row in ledger["modules"]
    )
    assert snapshot["historical_modules_with_concrete_reverse_consumers_only"] == sum(
        not row.get("nonhistorical_importers")
        and bool(row.get("reverse_cone_nonhistorical_consumers"))
        for row in ledger["modules"]
    )
    assert snapshot["live_declaration_uses"] == 12
    assert snapshot["source_bundles"] == 4
    assert snapshot["source_bearing_declarations"] == 6
    assert snapshot["no_live_consumer_cases"] == sum(
        not row.get("nonhistorical_importers")
        and not row.get("reverse_cone_nonhistorical_consumers")
        and not row.get("reverse_cone_umbrella_consumers")
        for row in ledger["modules"]
    )
    assert snapshot["package_no_live_consumer_cases"] == 646
    assert roadmap["deletion_gate"]["authorized"] is False


def test_reconciliation_consumes_bundle_and_metadata_actions_without_mapping_them():
    plan = {
        "status_counts": {"mapping-incomplete": 2, "unused-import-remove-or-recheck": 1},
        "rows": [
            {
                "consumer": "DASHI.Live",
                "consumer_path": "DASHI/Live.agda",
                "line": 7,
                "historical_module": "DASHI.RoundSource",
                "status": "mapping-incomplete",
                "used_names": ["bundleThing"],
            },
            {
                "consumer": "DASHI.Live",
                "consumer_path": "DASHI/Live.agda",
                "line": 8,
                "historical_module": "DASHI.RoundMeta",
                "status": "mapping-incomplete",
                "used_names": ["statusThing"],
            },
            {
                "consumer": "DASHI.Live",
                "consumer_path": "DASHI/Live.agda",
                "line": 9,
                "historical_module": "DASHI.RoundContext",
                "status": "unused-import-remove-or-recheck",
                "used_names": [],
            },
        ],
    }
    candidates = {
        "rows": [{
            "module": "DASHI.RoundMeta",
            "name": "statusThing",
            "migration_relevance": "live-declaration-use",
            "status": "exact-ambiguous",
        }],
    }
    bundles = {"bundles": [{
        "historical_module": "DASHI.RoundSource",
        "proposed_recipient": "DASHI.Canonical",
        "declarations": [{
            "name": "bundleThing",
            "migration_action": "inline",
        }],
    }]}
    report = build_reconciliation(
        ROOT, {}, plan, candidates, bundles,
        {"rows": []}, None,
    )
    assert report["declaration_action_counts"] == {
        "confirmed-bundle-migration": 1,
        "metadata-status-use": 1,
    }
    actions = {(row["historical_module"], row["action"]) for row in report["rows"]}
    assert ("DASHI.RoundSource", "semantic-action-confirmed") in actions
    assert ("DASHI.RoundMeta", "metadata-status-use") in actions
    assert ("DASHI.RoundContext", "context-probe-required") in actions


def test_reconciliation_keeps_unknown_used_names_as_semantic_gaps():
    report = build_reconciliation(
        ROOT, {}, {
            "rows": [{
                "consumer": "DASHI.Live",
                "consumer_path": "DASHI/Live.agda",
                "line": 7,
                "historical_module": "DASHI.RoundUnknown",
                "status": "mapping-incomplete",
                "used_names": ["unknownThing"],
            }],
        },
        {"rows": []}, {"bundles": []}, {"rows": []}, None,
    )
    assert report["action_counts"] == {"unresolved-semantic-mapping": 1}
    assert report["declaration_action_counts"] == {"unresolved-semantic-mapping": 1}


def test_reconciliation_marks_historical_rows_as_migration_or_mechanical_repair():
    report = build_reconciliation(
        ROOT, {}, {
            "rows": [{
                "consumer": "DASHI.Live",
                "consumer_path": "DASHI/Live.agda",
                "line": 7,
                "historical_module": "DASHI.RoundContext",
                "status": "unused-import-remove-or-recheck",
                "used_names": [],
            }],
        },
        {"rows": []}, {"bundles": []}, {"rows": []}, None,
    )
    row = report["rows"][0]
    assert row["scope"] == "historical-round-migration"
    assert row["queue"] == "mechanical-repair"
    assert row["blocking_for_migration"] is True
    assert report["queue_counts"] == {
        "mechanical-repair": 1,
        "migration-ready": 0,
        "proof-cone-external": 0,
    }


def test_repair_plan_is_dry_run_and_hash_bound(tmp_path):
    source = tmp_path / "Round170.agda"
    source.write_text("module Round170 where\n\npostulate\n  x : Set\n", encoding="utf-8")
    diagnostic = "[CoInfectiveImport] imported module is not safe"
    candidates = suggest_repairs(source, diagnostic)
    assert candidates == []

    source.write_text("{-# OPTIONS --safe #-}\nmodule Round170 where\n", encoding="utf-8")
    plan = build_repair_plan(tmp_path, "Round170.agda", diagnostic)
    assert plan["diagnostic_class"] == "unsafe-import-boundary"
    assert plan["queue"] == "mechanical-repair"
    assert plan["blocking_for_migration"] is True
    assert plan["requires_agda_receipt"] is True
    assert plan["proof_search_authorized"] is False
    assert plan["candidates"][0]["rule"] == "unsafe-boundary-remove-false-safe"


def test_repair_plan_routes_semantic_failures_outside_migration(tmp_path):
    source = tmp_path / "Canonical.agda"
    source.write_text("module Canonical where\n", encoding="utf-8")
    plan = build_repair_plan(tmp_path, "Canonical.agda", "Unequal terms")
    assert plan["queue"] == "proof-cone-external"
    assert plan["blocking_for_migration"] is False


def test_real_shared_round_interfaces_are_not_unresolved_theorem_mappings():
    report = json.loads(
        (ROOT / ".dashi/round-stranded/ym-migration-reconciliation.json").read_text()
    )
    rows = {
        (row["historical_module"], row["consumer"]): row
        for row in report["rows"]
        if row["historical_module"] in {
            "DASHI.Physics.YangMills.BalabanUnifiedPresentCutSchwingerRecoveryRound140Exact",
            "DASHI.Physics.YangMills.BalabanBetaDrivenCMP119ResidualFamilyRound219Exact",
            "DASHI.Physics.YangMills.BalabanFiniteVolumeReopeningPresentationRound283Exact",
        }
    }
    assert any(row["action"] == "metadata-status-use" for row in rows.values())
    assert any(row["action"] == "shared-bundle-migration" for row in rows.values())


def test_live_source_edges_are_not_classified_as_bookkeeping():
    report = json.loads(
        (ROOT / ".dashi/round-stranded/ym-migration-reconciliation.json").read_text()
    )
    plan = json.loads(
        (ROOT / ".dashi/round-stranded/ym-migration-plan.json").read_text()
    )
    assert (
        report["queue_counts"]["mechanical-repair"]
        + report["queue_counts"]["proof-cone-external"]
        >= plan["status_counts"]["unused-import-remove-or-recheck"]
    )
    assert report["queue_counts"].get("bookkeeping-context", 0) == 0
    assert report["action_counts"]["source-bundle-migration"] > 0
    assert report["action_counts"]["shared-bundle-migration"] == 154
    assert not any(row["action"] == "bookkeeping-context" for row in report["rows"])


def test_lifecycle_keeps_shared_bundle_review_distinct_from_mapping_gap():
    from scripts.round_migration_lifecycle import build_lifecycle
    lifecycle = build_lifecycle(
        {"historical_module_count": 3},
        {"rows": [{
            "consumer": "DASHI.Live",
            "consumer_path": "DASHI/Live.agda",
            "historical_module": "DASHI.RoundRecord",
            "used_names": ["SharedRecord"],
            "status": "mapping-incomplete",
        }]},
        reconciliation={"rows": [{
            "consumer": "DASHI.Live",
            "consumer_path": "DASHI/Live.agda",
            "historical_module": "DASHI.RoundRecord",
            "line": None,
            "action": "shared-bundle-migration",
            "declaration_actions": [],
        }]},
    )
    assert lifecycle["rows"][0]["lifecycle_state"] == "shared-bundle-recipient-review"


def test_probe_batch_apply_requires_matching_source_hash(tmp_path):
    target = tmp_path / "Live.agda"
    target.write_text("module Live where\nimport DASHI.RoundA\nimport DASHI.RoundB\n", encoding="utf-8")
    source_hash = hashlib.sha256(target.read_bytes()).hexdigest()
    probe = {
        "receipts": [{
            "status": "probe-pass",
            "authorization": "batch-evidence-only",
            "consumer_path": "Live.agda",
            "source_sha256": source_hash,
            "command": "DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh Live.agda",
            "removed_imports": [{"historical_module": "DASHI.RoundA", "line": 2}],
        }],
    }
    applied = apply_probed_batches(tmp_path, probe, tmp_path / "checkpoints")
    assert applied[0]["status"] == "applied"
    assert "DASHI.RoundA" not in target.read_text(encoding="utf-8")
    assert "DASHI.RoundB" in target.read_text(encoding="utf-8")
    assert list((tmp_path / "checkpoints").iterdir())


def test_scoped_round_discovery_preserves_cross_programme_consumers(tmp_path):
    ym = tmp_path / "DASHI" / "Physics" / "YangMills"
    core = tmp_path / "DASHI" / "Core"
    ym.mkdir(parents=True)
    core.mkdir(parents=True)
    mod = "DASHI.Physics.YangMills.Round9Exact"
    (ym / "Round9Exact.agda").write_text(f"module {mod} where\n", encoding="utf-8")
    (core / "Live.agda").write_text(f"module DASHI.Core.Live where\nimport {mod}\n", encoding="utf-8")
    index = _build_scoped_index(tmp_path, ym)
    assert "DASHI.Core.Live" in index.reverse_imports[mod]
    report = build_discovery(tmp_path, {"modules": []}, ym)
    assert report["bundles"][0]["direct_nonhistorical_consumers"] == ["DASHI.Core.Live"]
    assert not report["bundles"][0]["deletion_eligible"]


def test_quarantine_rechecks_cross_programme_import_added_after_plan(tmp_path):
    source = tmp_path / "Round9Exact.agda"
    source.write_text("module Round9Exact where\n", encoding="utf-8")
    plan = {"candidates": [{"module": "Round9Exact", "path": source.name,
                            "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}]}
    (tmp_path / "Live.agda").write_text("module Live where\nimport Round9Exact\n", encoding="utf-8")
    receipt = apply_deletions(tmp_path, plan, tmp_path / ".dashi" / "quarantine")
    assert receipt[0]["status"] != "quarantined"
    assert source.is_file()
