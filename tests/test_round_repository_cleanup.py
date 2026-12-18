from pathlib import Path

from scripts.round_migration_repository_cleanup import (
    apply_quarantine, build_inventory, restore_quarantine,
)
from scripts.round_search_filter import build_report, update_rgignore


def repo(tmp_path: Path) -> Path:
    source = tmp_path / "DASHI"
    source.mkdir()
    (source / "Round1Exact.agda").write_text("module DASHI.Round1Exact where\npostulate\n  unique : Set\n", encoding="utf-8")
from scripts.round_migration_repository_cleanup import build_inventory
from scripts.round_search_filter import build_report, update_rgignore


def _repo(tmp_path: Path) -> Path:
    source = tmp_path / "DASHI"
    source.mkdir()
    (source / "Round1Exact.agda").write_text(
        "module DASHI.Round1Exact where\n\npostulate\n  unique : Set\n",
        encoding="utf-8",
    )
    (source / "Canonical.agda").write_text(
        "module DASHI.Canonical where\nimport DASHI.Round1Exact\n",
        encoding="utf-8",
    )
    (tmp_path / ".dashi").mkdir()
    (tmp_path / ".dashi" / "receipt.json").write_text("{}\n", encoding="utf-8")
    (tmp_path / "build").mkdir()
    (tmp_path / "build" / "generated.txt").write_text("generated\n", encoding="utf-8")
    return tmp_path


def test_closed_move_and_restore(tmp_path):
    root = repo(tmp_path)
    inventory = build_inventory(root)
    quarantine = root / ".dashi" / "q"
    applied, gate = apply_quarantine(root, inventory, quarantine)
    assert gate["eligible_modules"] == 1
    assert applied[0]["status"] == "quarantined"
    assert not (root / "DASHI" / "Round1Exact.agda").exists()
    assert restore_quarantine(root, applied)[0]["status"] == "restored"
    assert (root / "DASHI" / "Round1Exact.agda").exists()


def test_fresh_import_blocks_move_and_stale_hash_blocks(tmp_path):
    root = repo(tmp_path)
    inventory = build_inventory(root)
    (root / "DASHI" / "Live.agda").write_text("module DASHI.Live where\nimport DASHI.Round1Exact\n", encoding="utf-8")
    applied, gate = apply_quarantine(root, inventory, root / ".dashi" / "q")
    assert gate["eligible_modules"] == 0
    assert applied[0]["status"] == "fresh-graph-or-source-gate-skipped"
    assert (root / "DASHI" / "Round1Exact.agda").exists()


def test_collision_is_non_destructive(tmp_path):
    root = repo(tmp_path)
    inventory = build_inventory(root)
    quarantine = root / ".dashi" / "q"
    destination = quarantine / "DASHI" / "Round1Exact.agda"
    destination.parent.mkdir(parents=True)
    destination.write_text("existing\n", encoding="utf-8")
    applied, _ = apply_quarantine(root, inventory, quarantine)
    assert applied[0]["status"] == "quarantine-collision-skipped"
    assert (root / "DASHI" / "Round1Exact.agda").exists()


def test_legacy_filename_filter_is_removed(tmp_path):
    root = repo(tmp_path)
    (root / ".rgignore").write_text("# BEGIN historical round search filter\nDASHI/**/*Round[0-9]*.agda\n# END historical round search filter\n", encoding="utf-8")
    update_rgignore(root, build_report(root), Path(".rgignore"))
    text = (root / ".rgignore").read_text(encoding="utf-8")
    assert "historical round search filter" not in text
    assert "Round1Exact.agda" not in text

def test_blocked_candidate_retains_its_dependencies(tmp_path):
    root = repo(tmp_path)
    dependent = root / "DASHI" / "Round2Exact.agda"
    dependent.write_text("module DASHI.Round2Exact where\nimport DASHI.Round1Exact\n", encoding="utf-8")
    inventory = build_inventory(root)
    quarantine = root / ".dashi" / "q"
    collision = quarantine / "DASHI" / "Round2Exact.agda"
    collision.parent.mkdir(parents=True)
    collision.write_text("existing", encoding="utf-8")
    applied, gate = apply_quarantine(root, inventory, quarantine)
    assert gate["eligible_modules"] == 0
    assert dependent.exists()
    assert (root / "DASHI" / "Round1Exact.agda").exists()


def test_acceptance_detects_missing_live_source_outside_archive(tmp_path):
    from scripts.agda_import_cone import build_dependency_index
    from scripts.round_cleanup_acceptance import removed_live_imports

    root = repo(tmp_path)
    lost = "DASHI/Round1Exact.agda"
    live = "DASHI/Live.agda"
    (root / live).write_text("module DASHI.Live where\nimport DASHI.Round1Exact\n",
                             encoding="utf-8")
    (root / lost).unlink()
    head = {live: "live"}
    master = {lost: "original", live: "live"}
    broken = removed_live_imports(build_dependency_index(root), head, {}, master)
    assert broken == [{"source": lost, "module": "DASHI.Round1Exact",
                       "importers": ["DASHI.Live"]}]
    # Restored source remains valid; no archive entry was ever necessary.
    (root / lost).write_text("module DASHI.Round1Exact where\n", encoding="utf-8")
    assert removed_live_imports(build_dependency_index(root),
                                {**head, lost: "original"}, {}, master) == []
def test_live_historical_source_is_not_a_quarantine_candidate(tmp_path):
    report = build_inventory(_repo(tmp_path))
    row = next(item for item in report["modules"] if item["module"] == "DASHI.Round1Exact")
    assert not row["closed_historical_island"]
    assert report["inventory"]["closed_historical_modules"] == 0


def test_filter_retains_agda_and_emits_only_root_generated_surface(tmp_path):
    root = _repo(tmp_path)
    report = build_report(root)
    assert report["policy"]["retain_historical_agda"]
    assert ".dashi/" in report["eligible_patterns"]
    assert "build/" in report["eligible_patterns"]
    assert not any(item.endswith("Round1Exact.agda/") for item in report["eligible_patterns"])


def test_filter_update_is_checkpointable(tmp_path):
    root = _repo(tmp_path)
    report = build_report(root)
    update_rgignore(root, report, Path(".rgignore"))
    text = (root / ".rgignore").read_text(encoding="utf-8")
    assert "BEGIN generated round-search-filter" in text
    assert ".dashi/" in text
