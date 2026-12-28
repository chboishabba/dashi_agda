#!/usr/bin/env python3
"""Reproduce the pinned OntoClean Wikidata/QLever CSV receipt.

The query is the exact deterministic triple export recorded in
Docs/WikidataOntoCleanQLeverReceipt20261228.md. Network access is required
for retrieval; SHA-256 verification itself is local.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import urllib.parse
import urllib.request
from pathlib import Path

ENDPOINT = "https://query-next.wikidata.org/sparql"
QUERY = """SELECT ?item ?itemLabel ?prop ?propLabel ?val ?valLabel
WHERE {
  VALUES ?item { wd:Q1370598 wd:Q111286333 wd:Q24398318 }
  VALUES ?prop { wdt:P279 wdt:P31 wdt:P361 wdt:P366 wdt:P1889 }
  ?item ?prop ?val .
  ?propObj wikibase:directClaim ?prop .
  SERVICE wikibase:label { bd:serviceParam wikibase:language "en". }
}
ORDER BY ?itemLabel ?propLabel ?valLabel"""

RECORDED_QUERY_SHA256 = (
    "1b3d4e9b33bc07f5871e471ad497b8096c61998e0f5c4900aa0bb6f44b92df39"
)
RECORDED_EXPORT_SHA256 = (
    "1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07"
)
RECORDED_ROW_COUNT = 17


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def fetch_csv() -> bytes:
    params = urllib.parse.urlencode({"query": QUERY, "format": "csv"})
    request = urllib.request.Request(
        f"{ENDPOINT}?{params}",
        headers={"Accept": "text/csv", "User-Agent": "DASHI-OntoClean-receipt/1"},
    )
    with urllib.request.urlopen(request) as response:
        return response.read()


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, help="write the retrieved CSV")
    parser.add_argument(
        "--require-recorded-hash",
        action="store_true",
        help="fail unless the live export matches the pinned receipt",
    )
    args = parser.parse_args()

    query_bytes = QUERY.encode("utf-8")
    payload = fetch_csv()
    rows = list(csv.DictReader(io.StringIO(payload.decode("utf-8"))))
    query_digest = sha256(query_bytes)
    export_digest = sha256(payload)

    print(f"endpoint: {ENDPOINT}")
    print(f"query_sha256: {query_digest}")
    print(f"export_sha256: {export_digest}")
    print(f"rows: {len(rows)}")
    print(f"recorded_query_sha256: {RECORDED_QUERY_SHA256}")
    print(f"recorded_export_sha256: {RECORDED_EXPORT_SHA256}")
    print(f"recorded_rows: {RECORDED_ROW_COUNT}")

    if args.output:
        args.output.write_bytes(payload)
    if args.require_recorded_hash and (
        export_digest != RECORDED_EXPORT_SHA256 or len(rows) != RECORDED_ROW_COUNT
    ):
        raise SystemExit("live export differs from the pinned receipt")


if __name__ == "__main__":
    main()
