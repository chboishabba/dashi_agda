from pathlib import Path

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
