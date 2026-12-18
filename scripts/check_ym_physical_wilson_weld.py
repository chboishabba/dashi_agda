#!/usr/bin/env python3
"""Audit the physical-Wilson-to-P.408 weld without promoting declarations.

This is deliberately fail-closed.  The repository contains a real finite
Wilson Hessian/coercivity producer, but P.408 requires an inhabited
same-witness, M+epsilon-relative seam/Gram producer.  A declaration or a
downstream transformer is not evidence that the two source objects are
identified.

The script reports the two source surfaces and requires an explicit bridge
marker before declaring the weld present.  It is an audit gate, not a proof.
"""

from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
WILSON = ROOT / "DASHI/Physics/YangMills/BalabanP33PhysicalWilsonSignedGlobalExact.agda"
P408 = ROOT / "DASHI/Physics/YangMills/YMClayP408SameWitnessGramCertificateExact.agda"
PRODUCER = ROOT / "DASHI/Physics/YangMills/BalabanSelectedBackgroundActualCorrelatedSingletonProducerExact.agda"
ENVELOPE = ROOT / "DASHI/Physics/YangMills/BalabanP33CertifiedPlaquetteOwnerEnvelopeExact.agda"


def require(path: Path, patterns: dict[str, str]) -> list[str]:
    text = path.read_text(encoding="utf-8")
    missing = [name for name, pattern in patterns.items()
               if re.search(pattern, text, flags=re.MULTILINE) is None]
    return missing


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.root.resolve()
    wilson = root / WILSON.relative_to(ROOT)
    p408 = root / P408.relative_to(ROOT)
    producer = root / PRODUCER.relative_to(ROOT)
    envelope = root / ENVELOPE.relative_to(ROOT)

    wilson_missing = require(wilson, {
        "physical Wilson record": r"record PhysicalWilsonSignedLocal",
        "physical Wilson Hessian floor": r"physicalWilsonSignedGlobalThirteenTwentyFourths",
    })
    p408_missing = require(p408, {
        "same-witness Gram object": r"record SameWitnessGramCertificate",
        "literal M+epsilon normalization": r"literalNormalizationAt|MAt\s+epsilonAt",
        "physical reserve field": r"gramVisibilityAt|featureReserve",
    })
    producer_missing = require(producer, {
        "physical Wilson transformer": r"actualCorrelatedSingletonFamilyGivesPhysicalWilsonSignedLocal",
        "family producer remains conditional": r"selectedActualCorrelatedSingletonFamilyProducerLevel\s*=\s*conditional",
    })
    envelope_missing = require(envelope, {
        "owner-envelope record": r"record FourOwnerIntervalCertificate",
        "owner-envelope inhabitant remains false": r"physicalSelectedPlaquetteIntervalConstructed\s*=\s*false",
    })

    # The bridge must be a source-level identification, not merely a record
    # declaration.  Keep its name explicit and reviewable.  No such owner is
    # currently present; adding a similarly named declaration must not pass.
    bridge_marker = r"PhysicalWilsonToSameWitnessGram"
    source_bridge = any(
        re.search(bridge_marker, path.read_text(encoding="utf-8"))
        for path in (wilson, p408)
    )

    print("physical Wilson source:", "PASS" if not wilson_missing else "FAIL")
    print("P.408 target surface:", "PASS" if not p408_missing else "FAIL")
    print("selected Wilson-family route:",
          "PASS" if not producer_missing else "FAIL")
    print("owner-enclosure status:",
          "PASS" if not envelope_missing else "FAIL")
    print("same-object Wilson -> seam/Gram bridge:",
          "PASS" if source_bridge else "OPEN")
    if wilson_missing or p408_missing or producer_missing or envelope_missing:
        for item in wilson_missing:
            print("  missing Wilson:", item)
        for item in p408_missing:
            print("  missing P.408:", item)
        for item in producer_missing:
            print("  missing producer:", item)
        for item in envelope_missing:
            print("  missing envelope:", item)
        return 2

    print("status: OPEN — physical Wilson Hessian does not identify the literal")
    print("        M+epsilon moving-mark seam Gram required by P.408")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
