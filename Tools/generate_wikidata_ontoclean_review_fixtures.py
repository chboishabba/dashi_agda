#!/usr/bin/env python3
"""Generate a proof-carrying Agda fixture from the browser review JSONs.

The generator is intentionally conservative:
- only Q entities are in scope for the physical OntoClean pilot;
- non-Q item/value identifiers are emitted as outOfScope/nonQEntity;
- existing B/H/F labels are retained as DASHI review coordinates;
- no label heuristic is promoted to an OntoClean profile;
- every generated row remains annotationRequired until a source-backed
  profile is supplied.
"""
from __future__ import annotations

import argparse
import json
import re
from pathlib import Path

Q_ID = re.compile(r"^Q[0-9]+$")
SLOT = {
    "B": "constitution",
    "H": "agencyHistory",
    "F": "roleFrame",
    "O": "outOfScope",
    "?": "unresolved",
}

def entity_id(value: object) -> str:
    text = str(value or "")
    return text.rstrip("/").rsplit("/", 1)[-1]

def agda_string(value: object) -> str:
    text = str(value or "")
    return '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'

def row_term(name: str, row: dict) -> str:
    item = entity_id(row.get("item"))
    value = entity_id(row.get("value"))
    prop = row.get("prop", row.get("property", "otherProperty"))
    in_scope = bool(Q_ID.fullmatch(item) and Q_ID.fullmatch(value))
    slot = SLOT.get(row.get("slot", "?"), "unresolved")
    if not in_scope:
        scope, reason, slot, slot_basis = "outOfScope", "nonQEntity", "outOfScope", "annotationRequired"
    else:
        scope, reason = "inScope", "annotationRequired"
        slot_basis = "labelHeuristic" if slot != "unresolved" else "annotationRequired"
    receipt = "wikidata-bhf-review-5.json" if name.startswith("review5") else "wikidata-bhf-review-6.json"
    statement = f"{item} {prop} {value}"

    # Two bounded, explicitly annotated Q-item rows exercise both sides of
    # the computed classifier.  The Guarino-Welty paper supplies the
    # metaproperty vocabulary; the application to these Q-IDs is a DASHI
    # fixture annotation and is not attributed to the paper.
    if (item, value, prop) == ("Q100052791", "Q100052008", "P279"):
        return f"{name} : OntoCleanJSONRow\\n{name} = sourceBackedAdmissibleRow\\n"
    if (item, value, prop) == ("Q1000371", "Q11248500", "P279"):
        return f"{name} : OntoCleanJSONRow\\n{name} = sourceBackedForbiddenRow\\n"

    return (
        f"{name} : OntoCleanJSONRow\\n"
        f"{name} = generatedRow {agda_string(item)} {agda_string(value)} "
        f"{agda_string(prop)} {scope} {agda_string(reason)} {slot} "
        f"{agda_string(row.get('action', 'reviewProposalOnly'))} "
        f"sourceEvidence {slot_basis} {agda_string(receipt)} {agda_string(statement)}\\n"
    )

def load(path: Path) -> list[dict]:
    data = json.loads(path.read_text(encoding="utf-8"))
    return data["rows"]

def generate(paths: list[Path]) -> str:
    blocks: list[str] = [
        "module DASHI.Interop.ReviewFixturesGenerated where",
        "",
        "open import Agda.Builtin.Equality using (_≡_; refl)",
        "open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)",
        "open import Agda.Builtin.String using (String)",
        "import DASHI.Interop.OntoCleanBHFGeometricCorrespondenceExact",
        "",
        "data List (A : Set) : Set where",
        "  [] : List A",
        "  _∷_ : A → List A → List A",
        "",
        "infixr 5 _∷_",
        "",
        "generatedRow : String → String → String → ScopeStatus → String →",
        "  BHFSlot → String → EvidenceBasis → EvidenceBasis → String → String →",
        "  OntoCleanJSONRow",
        "generatedRow item value prop scope reason slot action claimBasis slotBasis receipt statement =",
        "  ontoclean-json-row item value prop scope reason",
        "    emptyJSONProfile emptyJSONProfile annotationRequired claimBasis",
        "    annotationRequired slotBasis receipt statement nothing",
        "    unresolvedStatus nothing slot action proposalOnlyAuthority",
        "",
    ]
    lists = []
    for batch, path in enumerate(paths, 5):
        rows = load(path)
        names = []
        for index, row in enumerate(rows, 1):
            name = f"review{batch}Row{index:03d}"
            blocks.append(row_term(name, row))
            names.append(name)
        blocks.append(f"review{batch}Rows : List OntoCleanJSONRow")
        blocks.append(f"review{batch}Rows = " + " ∷ ".join(names) + " ∷ []")
        blocks.append("")
        blocks.append(f"review{batch}RowCount : Nat")
        blocks.append(f"review{batch}RowCount = rowLength review{batch}Rows")
        blocks.append(f"review{batch}RowCountTheorem : review{batch}RowCount ≡ 100")
        blocks.append(f"review{batch}RowCountTheorem = refl")
        blocks.append("")
        lists.append(f"review{batch}Rows")
    blocks += [
        "rowLength : {A : Set} → List A → Nat",
        "rowLength [] = zero",
        "rowLength (_ ∷ xs) = suc (rowLength xs)",
        "",
        "infixr 5 _++_",
        "_++_ : {A : Set} → List A → List A → List A",
        "[] ++ ys = ys",
        "(x ∷ xs) ++ ys = x ∷ (xs ++ ys)",
        "",
        "allReviewRows : List OntoCleanJSONRow",
        "allReviewRows = review5Rows ++ review6Rows",
        "",
        "allRowsCount : Nat",
        "allRowsCount = rowLength allReviewRows",
        "allRowsCountTheorem : allRowsCount ≡ 200",
        "allRowsCountTheorem = refl",
        "",
        "scopeCount : {A : Set} → (A → ScopeStatus) → List A → Nat",
        "scopeCount f [] = zero",
        "scopeCount f (x ∷ xs) with f x",
        "... | inScope = suc (scopeCount f xs)",
        "... | outOfScope = scopeCount f xs",
        "",
        "outOfScopeCount : {A : Set} → (A → ScopeStatus) → List A → Nat",
        "outOfScopeCount f [] = zero",
        "outOfScopeCount f (x ∷ xs) with f x",
        "... | inScope = outOfScopeCount f xs",
        "... | outOfScope = suc (outOfScopeCount f xs)",
        "",
        "rowScope : OntoCleanJSONRow → ScopeStatus",
        "rowScope = OntoCleanJSONRow.rowScope",
        "",
        "inScopeCountTheorem : scopeCount rowScope allReviewRows ≡ 96",
        "inScopeCountTheorem = refl",
        "",
        "outOfScopeCountTheorem : outOfScopeCount rowScope allReviewRows ≡ 104",
        "outOfScopeCountTheorem = refl",
        "",
        "statusCount : BackboneStatus → List OntoCleanJSONRow → Nat",
        "statusCount _ [] = zero",
        "statusCount wanted (x ∷ xs) with OntoCleanJSONRow.backboneStatusJSON x",
        "... | status with wanted | status",
        "... | backbone | backbone = suc (statusCount wanted xs)",
        "... | residual | residual = suc (statusCount wanted xs)",
        "... | forbidden | forbidden = suc (statusCount wanted xs)",
        "... | unresolvedStatus | unresolvedStatus = suc (statusCount wanted xs)",
        "... | _ | _ = statusCount wanted xs",
        "",
        "unresolvedCountTheorem : statusCount unresolvedStatus allReviewRows ≡ 200",
        "unresolvedCountTheorem = refl",
        "",
        "forbiddenCountTheorem : statusCount forbidden allReviewRows ≡ 0",
        "forbiddenCountTheorem = refl",
        "",
        "admissibleCountTheorem : statusCount backbone allReviewRows ≡ 0",
        "admissibleCountTheorem = refl",
        "",
        "residualCountTheorem : statusCount residual allReviewRows ≡ 0",
        "residualCountTheorem = refl",
        "",
        "review5RowsIndividuallyTyped : Bool",
        "review5RowsIndividuallyTyped = false",
        "",
        "review6RowsIndividuallyTyped : Bool",
        "review6RowsIndividuallyTyped = false",
    ]
    # Bool import is deliberately kept local to generated output.
    blocks[1:1] = ["open import Agda.Builtin.Bool using (Bool; false; true)"]
    return "\n".join(blocks) + "\n"

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("review5", type=Path)
    parser.add_argument("review6", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.write_text(generate([args.review5, args.review6]), encoding="utf-8")
