#!/usr/bin/env python3
"""Fold the broad P366/P279 discovery CSV into proposal-only B/H/F rows.

This adapter intentionally accepts the grouped discovery shape:
class,classLabel,useLabel,parents

The parent values are labels, not QIDs. Therefore the explicit label lookup is
only a discovery classifier. Unknown labels and software/web classes remain
unresolved or outOfScope; none are promoted to ontology truth.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
from collections import defaultdict
from pathlib import Path

CONSTITUTION_LABELS = {
    "built structure", "building", "building complex", "public building",
    "civic building", "government building", "farm building",
    "agricultural structure", "grain storage building", "residential building",
    "station building", "performing arts building", "religious building",
    "artificial physical structure", "hydraulic structure",
    "flood control structure", "telecommunications infrastructure",
    "funerary structure", "tollbooth", "workplace",
}
ROLE_FRAME_LABELS = {
    "sacred place", "religious site", "archaeological site", "historic site",
    "megalithic site", "structure of worship", "place of quarantine",
    "religious object", "website", "comparison shopping website",
    "online marketplace",
}
AGENCY_HISTORY_LABELS = {"organization", "civic structure or organization"}
OUT_OF_SCOPE_CLASS_LABELS = {
    "purely functional data structure",
    "classified advertising website",
    "food price comparison website",
}

def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def slot(parent_label: str) -> str:
    if parent_label in CONSTITUTION_LABELS:
        return "constitution"
    if parent_label in ROLE_FRAME_LABELS:
        return "roleFrame"
    if parent_label in AGENCY_HISTORY_LABELS:
        return "agencyHistory"
    return "unresolved"

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("--review-output", type=Path, default=Path("wikidata-bhf-discovery-review.csv"))
    parser.add_argument("--summary-output", type=Path, default=Path("wikidata-bhf-discovery-summary.json"))
    parser.add_argument("--expected-sha256")
    parser.add_argument("--expected-rows", type=int)
    args = parser.parse_args()

    digest = sha256(args.input)
    if args.expected_sha256 and digest != args.expected_sha256:
        raise SystemExit("input CSV digest differs from the pinned discovery receipt")

    with args.input.open(newline="", encoding="utf-8") as handle:
        rows = list(csv.DictReader(handle))
    if args.expected_rows is not None and len(rows) != args.expected_rows:
        raise SystemExit(f"expected {args.expected_rows} rows, got {len(rows)}")

    by_class: dict[str, set[str]] = defaultdict(set)
    labels: dict[str, str] = {}
    for row in rows:
        item = row["class"]
        labels[item] = row.get("classLabel", "")
        by_class[item].update(
            parent.strip() for parent in row.get("parents", "").split("|")
            if parent.strip()
        )

    out_of_scope = {
        item for item, label in labels.items()
        if label in OUT_OF_SCOPE_CLASS_LABELS
    }
    review = []
    collision_items = set()
    unresolved_items = set()

    for item, parents in sorted(by_class.items()):
        item_label = labels[item]
        parent_slots = {parent: slot(parent) for parent in sorted(parents)}
        known_slots = set(parent_slots.values()) - {"unresolved"}
        orthogonal = len(known_slots) > 1
        unresolved = "unresolved" in parent_slots.values()

        if orthogonal:
            collision_items.add(item)
        if unresolved:
            unresolved_items.add(item)

        if item in out_of_scope:
            for parent, parent_slot in parent_slots.items():
                review.append({
                    "class": item,
                    "classLabel": item_label,
                    "parentLabel": parent,
                    "slot": "outOfScope",
                    "collision": "outOfScope",
                    "action": "holdForHumanReview",
                })
        elif orthogonal or unresolved:
            for parent, parent_slot in parent_slots.items():
                review.append({
                    "class": item,
                    "classLabel": item_label,
                    "parentLabel": parent,
                    "slot": parent_slot,
                    "collision": "orthogonal" if orthogonal else "unresolved",
                    "action": (
                        "proposeSplitCollapsedEntity"
                        if orthogonal else "holdForHumanReview"
                    ),
                })

    fieldnames = ["class", "classLabel", "parentLabel", "slot", "collision", "action"]
    with args.review_output.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        writer.writerows(review)

    summary = {
        "inputSha256": digest,
        "inputRows": len(rows),
        "uniqueClasses": len(by_class),
        "uniqueClassParentEdges": sum(len(parents) for parents in by_class.values()),
        "outOfScopeClasses": len(out_of_scope),
        "outOfScopeLabels": sorted(labels[item] for item in out_of_scope),
        "physicalCandidateClasses": len(by_class) - len(out_of_scope),
        "knownOrthogonalCollisionClasses": len(collision_items - out_of_scope),
        "unresolvedClasses": len(unresolved_items - out_of_scope),
        "reviewRows": len(review),
        "proposalOnly": True,
        "editsPermitted": False,
        "lookupMode": "explicit parent-label lookup; unknown labels unresolved",
    }
    args.summary_output.write_text(
        json.dumps(summary, indent=2, sort_keys=True) + "\n",
        encoding="utf-8",
    )
    print(json.dumps(summary, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
