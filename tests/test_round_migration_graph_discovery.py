from pathlib import Path

from scripts.round_migration_graph_discovery import build_report, markdown
from scripts.round_migration_roadmap import build_roadmap, markdown as roadmap_markdown


def _write_module(root: Path, module: str, body: str) -> None:
    path = root.joinpath(*module.split(".")).with_suffix(".agda")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(f"module {module} where\n{body}", encoding="utf-8")


def test_discovery_without_mapping_assigns_exact_terminal_owner(tmp_path):
    block = "sourceTheorem : Set\nsourceTheorem = Set\n"
    _write_module(tmp_path, "Legacy.R1Exact", block)
    _write_module(tmp_path, "Canonical.Owner", block)
    _write_module(
        tmp_path,
        "Live.Terminal",
        "open import Legacy.R1Exact as L\nuse : Set\nuse = L.sourceTheorem\n",
    )
    report = build_report(tmp_path)
    assert report["sources"]["mapping_file_used"] is False
    assert report["summary"]["connected_bundles"] == 1
    bundle = report["bundles"][0]
    assert bundle["recipient_decision"] == "reuse-existing-terminal-owner"
    assert bundle["owner_consensus"] == "Canonical.Owner"
    assert bundle["deletion_authorized"] is False


def test_shared_owner_migrates_as_one_connected_bundle(tmp_path):
    block = "a : Set\na = b\nb : Set\nb = a\n"
    _write_module(tmp_path, "Legacy.R2Exact", block)
    _write_module(tmp_path, "Canonical.Shared", block)
    _write_module(
        tmp_path,
        "Live.SharedConsumer",
        "open import Legacy.R2Exact as L\nuse : Set\nuse = L.a\nuse2 : Set\nuse2 = L.b\n",
    )
    report = build_report(tmp_path)
    assert report["summary"]["connected_bundles"] == 1
    bundle = report["bundles"][0]
    assert bundle["declaration_count"] == 2
    assert bundle["owner_consensus"] == "Canonical.Shared"
    assert all(item["status"] == "exact-terminal-owner" for item in bundle["declarations"])


def test_transitive_public_import_skips_facade_owner(tmp_path):
    block = "sourceTheorem : Set\nsourceTheorem = Set\n"
    _write_module(tmp_path, "Legacy.R3Exact", block)
    _write_module(tmp_path, "Canonical.Terminal", block)
    _write_module(
        tmp_path,
        "Bridge.Facade",
        "open import Canonical.Terminal public\n"
        "sourceTheorem : Set\n"
        "sourceTheorem = Canonical.Terminal.sourceTheorem\n",
    )
    _write_module(
        tmp_path,
        "Live.Terminal",
        "open import Legacy.R3Exact as L\nuse : Set\nuse = L.sourceTheorem\n",
    )
    report = build_report(tmp_path)
    bundle = report["bundles"][0]
    assert bundle["owner_consensus"] == "Canonical.Terminal"
    assert "Bridge.Facade" not in bundle["terminal_owner_modules"]


def test_aggregate_import_is_not_a_recipient(tmp_path):
    _write_module(tmp_path, "Legacy.R4Exact", "sourceTheorem : Set\nsourceTheorem = Set\n")
    _write_module(
        tmp_path,
        "Live.Aggregate",
        "open import Legacy.R4Exact as L\nuse : Set\nuse = Set\n",
    )
    report = build_report(tmp_path)
    assert report["bundles"] == []
    assert report["summary"]["aggregate_edges"] == 1
    assert report["false_recipient_pairs"] == [
        {"consumer": "Live.Aggregate", "historical_module": "Legacy.R4Exact"}
    ]


def test_stronger_or_different_owner_remains_review_required(tmp_path):
    _write_module(tmp_path, "Legacy.R5Exact", "theorem : Set\ntheorem = Set\n")
    _write_module(
        tmp_path,
        "Canonical.Stronger",
        "theorem : Set → Set\ntheorem = λ _ → Set\n",
    )
    _write_module(
        tmp_path,
        "Live.Terminal",
        "open import Legacy.R5Exact as L\nuse : Set\nuse = L.theorem Set\n",
    )
    report = build_report(tmp_path)
    declaration = report["bundles"][0]["declarations"][0]
    assert declaration["candidates"][0]["evidence"] == "same-name-terminal-candidate"
    assert declaration["strength_preserved"] is False
    assert report["bundles"][0]["recipient_decision"] == "inline-bundle-into-terminal-recipient"
    assert report["bundles"][0]["deletion_authorized"] is False


def test_multi_file_bundle_follows_external_declaration_references(tmp_path):
    a_block = "a : Set\na = B.b\n"
    b_block = "b : Set\nb = Set\n"
    _write_module(
        tmp_path,
        "Legacy.R6AExact",
        "open import Legacy.R6BExact as B\n" + a_block,
    )
    _write_module(tmp_path, "Legacy.R6BExact", b_block)
    _write_module(tmp_path, "Canonical.Pair", "open import Legacy.R6BExact as B\n" + a_block + b_block)
    _write_module(
        tmp_path,
        "Live.Terminal",
        "open import Legacy.R6AExact as A\nopen import Legacy.R6BExact as B\n"
        "use : Set\nuse = A.a\nuse2 : Set\nuse2 = B.b\n",
    )
    report = build_report(tmp_path)
    assert report["summary"]["connected_bundles"] == 1
    bundle = report["bundles"][0]
    assert bundle["declaration_count"] == 2
    assert bundle["owner_consensus"] == "Canonical.Pair"


def test_diamond_import_graph_has_one_recipient_and_deduplicated_owners(tmp_path):
    p_block = "p : Set\np = Set\n"
    q_block = "q : Set\nq = Set\n"
    _write_module(tmp_path, "Legacy.R7AExact", p_block)
    _write_module(tmp_path, "Legacy.R7BExact", q_block)
    _write_module(tmp_path, "Canonical.Diamond", p_block + q_block)
    _write_module(
        tmp_path,
        "Live.Diamond",
        "open import Legacy.R7AExact as A\nopen import Legacy.R7BExact as B\n"
        "use : Set\nuse = A.p\nuse2 : Set\nuse2 = B.q\n",
    )
    report = build_report(tmp_path)
    assert report["summary"]["connected_bundles"] == 2
    recipient = report["recipient_frontier"][0]
    assert recipient["module"] == "Live.Diamond"
    assert recipient["historical_modules"] == ["Legacy.R7AExact", "Legacy.R7BExact"]
    assert recipient["terminal_owner_modules"] == ["Canonical.Diamond"]


def test_open_import_is_not_a_mechanical_rewrite_candidate(tmp_path):
    block = "sourceTheorem : Set\nsourceTheorem = Set\n"
    _write_module(tmp_path, "Legacy.R8Exact", block)
    _write_module(tmp_path, "Canonical.OpenOwner", block)
    _write_module(
        tmp_path,
        "Live.OpenConsumer",
        "open import Legacy.R8Exact\nuse : Set\nuse = sourceTheorem\n",
    )
    report = build_report(tmp_path)
    edge = report["bundles"][0]["consumers"][0]
    assert edge["role"] == "terminal"
    assert edge["mechanical_candidate"] is False
    assert "opened-namespace" in edge["context_hazard_reasons"]


def test_declaration_strength_and_dependency_evidence_is_preserved(tmp_path):
    block = "a : Set\na = b\nb : Set\nb = Set\n"
    _write_module(tmp_path, "Legacy.R9Exact", block)
    _write_module(tmp_path, "Canonical.DependencyOwner", block)
    _write_module(
        tmp_path,
        "Live.DependencyConsumer",
        "open import Legacy.R9Exact as L\nuse : Set\nuse = L.a\n",
    )
    report = build_report(tmp_path)
    declaration = next(
        item for item in report["bundles"][0]["declarations"] if item["name"] == "a"
    )
    assert declaration["source_references"] == ["b"]
    assert declaration["candidates"][0]["references"] == ["b"]
    assert declaration["candidates"][0]["block_match"] is True


def test_missing_owner_is_fail_closed_without_deletion_authorization(tmp_path):
    _write_module(tmp_path, "Legacy.R10Exact", "sourceTheorem : Set\nsourceTheorem = Set\n")
    _write_module(
        tmp_path,
        "Live.Unresolved",
        "open import Legacy.R10Exact as L\nuse : Set\nuse = L.sourceTheorem\n",
    )
    report = build_report(tmp_path)
    bundle = report["bundles"][0]
    assert bundle["recipient_decision"] == "recipient-review-required"
    assert bundle["deletion_authorized"] is False
    assert report["summary"]["deletion_authorized"] is False
    assert report["policy"]["no_deletion_authorization"] is True
    assert "Deletion authorized: **false**" in markdown(report)


def test_focus_recipients_are_reported_without_changing_discovery(tmp_path):
    block = "sourceTheorem : Set\nsourceTheorem = Set\n"
    _write_module(tmp_path, "Legacy.R11Exact", block)
    _write_module(tmp_path, "Canonical.FocusOwner", block)
    _write_module(
        tmp_path,
        "Live.Focus",
        "open import Legacy.R11Exact as L\nuse : Set\nuse = L.sourceTheorem\n",
    )
    report = build_report(tmp_path, focus=["Live.Focus", "Live.Missing"])
    assert [item["status"] for item in report["focus_recipients"]] == [
        "terminal-recipient-candidate",
        "missing-or-not-terminal",
    ]
    assert report["summary"]["terminal_recipients"] == 1


def test_roadmap_reports_live_graph_frontier_without_authorizing_deletion(tmp_path):
    graph = build_report(tmp_path)
    roadmap = build_roadmap({}, {}, {}, {}, graph_discovery=graph)
    snapshot = roadmap["current_snapshot"]
    assert snapshot["graph_discovery_mapping_file_used"] is False
    assert snapshot["graph_discovery_deletion_authorized"] is False
    assert snapshot["deletion_authorized"] is False
    assert "Live declaration graph frontier" in roadmap_markdown(roadmap)
    assert "Graph-frontier deletion authorization: **false**" in roadmap_markdown(roadmap)
