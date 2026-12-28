# QLever Receipt for OntoClean P7

Date: 2026-12-28

## Source query

Supplied short link:

- https://w.wiki/3M9Tt
- short-link `Last-Modified`: `2026-12-28T10:30:51Z`

The short link resolves to the QLever role-smuggled-into-P279 query from the Gemini conversation:

```sparql
SELECT ?class ?classLabel ?useLabel (GROUP_CONCAT(DISTINCT ?parentLabel; separator=" | ") AS ?parents)
WHERE {
  ?class wdt:P366 ?use ;
         wdt:P279 ?parent .
  ?parent rdfs:label ?parentLabel .
  FILTER(LANG(?parentLabel) = "en")
  FILTER(
    CONTAINS(LCASE(?parentLabel), "structure") ||
    CONTAINS(LCASE(?parentLabel), "building") ||
    CONTAINS(LCASE(?parentLabel), "site") ||
    CONTAINS(LCASE(?parentLabel), "place")
  )
  SERVICE wikibase:label { bd:serviceParam wikibase:language "en". }
}
GROUP BY ?class ?classLabel ?useLabel
HAVING (COUNT(DISTINCT ?parent) > 1)
LIMIT 100
```

## Reproducible export

The committed P7 receipt uses the exact-triple query from the same Gemini/QLever set:

```sparql
SELECT ?item ?itemLabel ?prop ?propLabel ?val ?valLabel
WHERE {
  VALUES ?item { wd:Q1370598 wd:Q111286333 wd:Q24398318 }
  VALUES ?prop { wdt:P279 wdt:P31 wdt:P361 wdt:P366 wdt:P1889 }
  ?item ?prop ?val .
  ?propObj wikibase:directClaim ?prop .
  SERVICE wikibase:label { bd:serviceParam wikibase:language "en". }
}
ORDER BY ?itemLabel ?propLabel ?valLabel
```

Receipt:

| Field | Value |
|---|---|
| Endpoint | https://query-next.wikidata.org/sparql |
| Format | CSV |
| Retrieved | 2026-12-28T10:33:57Z |
| Query SHA-256 | `ac0bf56a58942ed138835cf9e6a5c5cd6ae2abda4f91b21bedb9a48b94da0fbd` |
| Export SHA-256 | `1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07` |
| Rows | 17 |

## Entity revision pins

| Entity | Last revision | Modified |
|---|---:|---|
| Q1370598 | 2583083788 | 2026-12-15T15:58:58Z |
| Q111286333 | 2586261897 | 2026-12-23T15:44:01Z |
| Q24398318 | 2578519020 | 2026-12-06T09:16:19Z |

The Agda representation is `QLeverReceipt` in
`DASHI/Ontology/WikidataOntoCleanFullClosureExact.agda`.

The short-link query and the export query are recorded separately: the former is the supplied discovery query, while the latter is the deterministic triple snapshot hashed into P7.


## Reproduction script

The repository now includes:

`Tools/WikidataOntoCleanQLeverReceipt20261228.py`

Run:

```sh
python3 Tools/WikidataOntoCleanQLeverReceipt20261228.py \
  --output /tmp/wikidata-ontoclean-qlever.csv \
  --require-recorded-hash
sha256sum /tmp/wikidata-ontoclean-qlever.csv
```

The script contains the exact Query 4 text, endpoint, recorded query digest,
recorded export digest, and expected 17-row count. It fails closed if the live
result no longer matches the pinned receipt.


## Batch pilot runner

For a pinned CSV export, run:

    python3 Tools/WikidataOntoCleanBHFBatch20261228.py \
      export.csv \
      --expected-sha256 1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07 \
      --expected-rows 17 \
      --review-output review.csv \
      --summary-output summary.json

The summary reports the exact input row count, P279 edge count, retained
constitution edges, residual edges, collision items, and review rows. Unknown
QIDs are classified as unresolved and become human-review rows. The runner is
proposal-only: editsPermitted is always false.


### Receipt correction

The first draft recorded a digest for a different whitespace serialization of the
same SPARQL query. The committed script was executed against the endpoint and
returned the pinned export SHA and 17 rows; the query digest above is now the
digest of the exact query string embedded in the script. The export digest is
unchanged.


## Executed batch receipt

The committed batch runner was executed against the 17-row export whose SHA is
`1b4cf8506aae18f7327d4b4de42a53f3451dd157afadc893a729e2afd0e18e07`.

| Measure | Result |
| --- | ---: |
| Input rows | 17 |
| P279 edges before projection | 9 |
| Constitution edges retained by the explicit lookup | 2 |
| Residual edges | 7 |
| Collision items | 2 |
| Review rows | 9 |
| Wikidata edits permitted | false |

The generated summary and proposal-only review queue are committed at
`Docs/receipts/WikidataOntoCleanBHFBatchReceipt20261228.json` and
`Docs/receipts/WikidataOntoCleanBHFReviewQueue20261228.csv`.
These are finite pilot outputs, not global Wikidata claims.


## Broad P366/P279 discovery sweep

The attached broad discovery CSV is a different, grouped schema from Query 4:
`class,classLabel,useLabel,parents`. It contains 117 data rows, 81 unique
classes, and 174 unique class-parent label edges. It does not contain parent
QIDs, so it is processed by the explicit label-lookup adapter
`Tools/WikidataOntoCleanBHFDiscoveryBatch20261228.py`, not silently passed
through the QID-resolved pilot runner.

Pinned input SHA-256:

`7fa3208fabda608805811899974c93cfc90b1405b57eb4b96f870d409d033102`

The adapter result is:

| Measure | Result |
| --- | ---: |
| Input rows | 117 |
| Unique classes | 81 |
| Unique class-parent edges | 174 |
| Physical candidate classes | 78 |
| Known orthogonal collision classes | 7 |
| Unresolved classes | 46 |
| Out-of-scope classes | 3 |
| Review rows | 119 |
| Wikidata edits permitted | false |

The three out-of-scope classes are classified advertising website,
food price comparison website, and purely functional data structure. They are
retained as `outOfScope` human-review rows; they are not classified as
physical ontology collisions.

The summary and proposal-only queue are committed at
`Docs/receipts/WikidataOntoCleanBHFDiscoveryBatchReceipt20261228.json` and
`Docs/receipts/WikidataOntoCleanBHFDiscoveryReviewQueue20261228.csv`.
