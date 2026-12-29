# Alice Brown tranche audit — PR #1604

**Branch:** `codex/alice-brown-tranche1-ten-formalisation-20261229`  
**Audit status:** attached to the existing Alice Brown loom; source-local formalisation is not silently promoted to canonical corpus admission.

## Findings

The PR description says “ten source-local records”, but the branch actually adds 30 source-local rows:

- tranche 1: 10 rows;
- tranche 2: 10 rows;
- tranche 3: 10 rows;
- 30 explicit per-source wrapper modules plus three aggregate modules.

The new `AliceBrownTranche123AuditExact.agda` is now imported by `AliceBrownCorpusLoom.agda`, so the branch's actual count is attached to the existing import graph.

## Count separation

| Quantity | Count | Meaning |
|---|---:|---|
| Existing canonical Alice loom | 9 | Source-bound fibres in `EducationCorpusSourceRegistry` |
| New branch source-local rows | 30 | Formal records, not automatic admissions |
| Current working intake inventory | 70 provisional / 69 expected distinct | Profile/CV intake before identity and manifestation reconciliation |
| SLR Digital-ESD metadata universe | 43,996 | ERIC eligibility/screening surface, not parsed full text |
| Certified SLR parsed-study checkpoint | 1 | One retrieved, digest-verified, parsed study at the cited checkpoint |

## Formalisation review

The source-local schema correctly preserves:

- stable source key;
- title, authors, venue, year and DOI;
- source contribution and boundary;
- prior-art anchor;
- source-paper claim register;
- explicit rejection of cross-paper promotion.

It does **not** yet prove:

- source-family distinctness across the 30 rows;
- manifestation-to-family lineage;
- canonical admission into the nine-fibre registry;
- reviewed source-span admission into Digital-ESD;
- empirical ESD effect or causal transport.

Those remain correctly open. The audit makes that limitation explicit rather than treating `refl` count proofs as evidence admission.

## Concrete correction

The tranche-2 humour record had corrupted author names. It now uses the canonical names:

- Anja Pabel;
- Josephine Pryce.

This matches the existing publication/version registry and avoids creating a false author identity.

## Duplicate/manifestation review queue

At minimum, the following rows require lineage reconciliation before canonical admission:

- the tranche-2 humour row versus the existing humour framework fibre and its 2025 conference / 2026 journal manifestations;
- tranche-2 parental allyship versus the existing canonical parental-allyship fibre;
- tranche-2 advocacy/allyship versus the existing canonical advocacy/allyship fibre;
- any row whose CV year differs from the publication year or online-first year.

A DOI match must create a manifestation receipt or same-family link, not a second independent fibre.

## Repository ownership

- DASHI/Agda owns the golden source-local and corpus formalisation.
- SLR owns the real ERIC retrieval, reviewed-screening, full-text materialisation and PostgreSQL world execution.
- ITIR owns generic document/PNF/fibre orchestration, not the Alice/ESD corpus.
- SensibLaw supplies parser/evidence substrates, not the Alice/ESD source registry.
- Earlier Digital-ESD print/hyperfabric PRs remain useful prior art, but closed-unmerged PRs are not current-master implementation.

## Review conclusion

PR #1604 is useful source-local formalisation, but its original description understated its scope and overstated completion if read as corpus ingestion. The branch now has an explicit 30-row audit and import-graph attachment. Canonical corpus expansion should follow only after DOI/version identity, duplicate-family and source-admission checks are paid.
