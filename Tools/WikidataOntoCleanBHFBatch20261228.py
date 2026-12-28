#!/usr/bin/env python3
"""Deterministic B/H/F review fold for a QLever CSV export.

This is a read-only proposal generator. It never edits Wikidata and never
promotes a slot classification to ontology truth.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from collections import defaultdict
from pathlib import Path

ROOT_SLOTS = {
    "Q41176": "constitution",
    "Q811979": "constitution",
    "Q43229": "agencyHistory",
    "Q1530022": "agencyHistory",
    "Q105889895": "roleFrame",
    "Q12910132": "roleFrame",
    "Q2514663": "roleFrame",
}

def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def classify(qid: str) -> str:
    return ROOT_SLOTS.get(qid, "unresolved")

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("--review-output", type=Path, default=Path("wikidata-bhf-review.csv"))
    parser.add_argument("--summary-output", type=Path, default=Path("wikidata-bhf-summary.json"))
    parser.add_argument("--expected-sha256")
    parser.add_argument("--expected-rows", type=int)
    args = parser.parse_args()

    if args.expected_sha256 and sha256(args.input) != args.expected_sha256:
        raise SystemExit("input CSV digest differs from the pinned receipt")

    with args.input.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))

    if args.expected_rows is not None and len(rows) != args.expected_rows:
        raise SystemExit(f"expected {args.expected_rows} rows, got {len(rows)}")

    by_item: dict[str, list[dict[str, str]]] = defaultdict(list)
    p279_rows = []
    for row in rows:
        if row.get("prop") == "http://www.wikidata.org/prop/direct/P279":
            p279_rows.append(row)
            by_item[row.get("item", "")].append(row)

    review = []
    collision_items = set()
    core_edges = 0
    residual_edges = 0

    for item, item_rows in sorted(by_item.items()):
        slots = {classify(row.get("val", "").rsplit("/", 1)[-1]) for row in item_rows}
        known_slots = slots - {"unresolved"}
        if any(classify(row.get("val", "").rsplit("/", 1)[-1]) == "constitution"
               for row in item_rows):
            core_edges += sum(
                classify(row.get("val", "").rsplit("/", 1)[-1]) == "constitution"
                for row in item_rows
            )
        residual_edges += sum(
            classify(row.get("val", "").rsplit("/", 1)[-1]) != "constitution"
            for row in item_rows
        )

        collision = len(known_slots) > 1
        unresolved = "unresolved" in slots
        if collision or unresolved:
            if collision:
                collision_items.add(item)
            for row in item_rows:
                qid = row.get("val", "").rsplit("/", 1)[-1]
                slot = classify(qid)
                review.append({
                    "item": item,
                    "itemLabel": row.get("itemLabel", ""),
                    "parent": qid,
                    "parentLabel": row.get("valLabel", ""),
                    "slot": slot,
                    "collision": "orthogonal" if collision else "unresolved",
                    "action": (
                        "proposeSplitCollapsedEntity" if collision
                        else "holdForHumanReview"
                    ),
                })

    fieldnames = ["item", "itemLabel", "parent", "parentLabel",
                  "slot", "collision", "action"]
    with args.review_output.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(review)

    summary = {
        "inputSha256": sha256(args.input),
        "inputRows": len(rows),
        "beforeP279Edges": len(p279_rows),
        "afterCoreConstitutionEdges": core_edges,
        "residualEdges": residual_edges,
        "collisionItems": len(collision_items),
        "reviewRows": len(review),
        "proposalOnly": True,
        "editsPermitted": False,
        "lookupRoots": ROOT_SLOTS,
    }
    args.summary_output.write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(summary, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
