# Externality and statistical completion ledger — 29 December 2026

## Externality instantiation

All 93 identified source/review records now have a structural externality receipt:

[
smapsto
(
	ext{mechanism},
	ext{affected party},
	ext{beneficiary},
	ext{burden bearer},
	ext{authority/adapter},
	ext{evidence boundary}
).
]

The object is:

`DASHI/Biology/AliceBrownExternalitySourceInstantiationExact.agda`.

These are candidate non-promotion instantiations. They do not claim that each source measured the externality, caused it, or proposed the DASHI mechanism.

## Statistical completion

All 93 records now have an explicit statistical state:

[
mathsf{StatState}(s)in
{
	ext{known receipt},
	ext{source extraction pending},
	ext{not applicable/not reported},
	ext{review-stage unresolved}
}.
]

The object is:

`DASHI/Biology/AliceBrownCorpusStatisticalStateLedgerExact.agda`.

This is complete as a ledger:

[
orall sin S,quad
exists!,mathsf{StatState}(s).
]

It is not complete as numerical ingestion:

[
mathsf{StatisticalValuesFullyIngested}=mathrm{false}.
]

The repository contains four explicitly supported values:

[
n=584,quad n=24,quad n=10,quad n=538.
]

No other sample size, estimate, interval, (p)-value, denominator, model parameter or heterogeneity statistic is inferred.

## Why the distinction matters

[
	ext{complete state accounting}

eq
	ext{complete numerical evidence}.
]

Calling unavailable source statistics “complete” would itself create an epistemic externality by laundering missing evidence into apparent precision.

## Current boundary

The externality layer is structurally instantiated. The statistical layer is exhaustively status-labelled but requires primary-source extraction for the pending records. Promotion remains outside this tranche.


## Primary-paper inferential extraction — current tranche

The inferential surface now contains eleven primary-source extraction receipts, in addition to the earlier three source-specific procedural/model overrides:

- empirical nudge (2023): exact independent-samples t, df, p, and comparison n values, located at Results and Discussion section 4.1;
- satisfaction/enrolment/location (2024): Poisson beta coefficients, T, Wald chi-square, source star-coded p-bounds, N=165, and source-derived expected-enrolment transformations, located at pp.805-810, Tables 2, 4, 5 and 6;
- nudge effectiveness (2024): course/iteration denominators and descriptive access contrasts, located at p.86, Table 1 p.87, Tables 2-3 pp.90-91 and Figures 3, 5 and 8;
- online strategies instructors (2026): 172 total responses, 57 complete analytic responses and 115 partial responses, located at Abstract p.377 and Participants/Data Analysis pp.384-385;
- OEF redesign (2025): 24 offerings and reported pre/post descriptive outcomes, located at Methods pp.271-277 and Findings/Conclusion pp.282-293;
- student perceptions (2023): 611 survey participants, 17 interviews, question-specific denominators and descriptive category counts, located at pp.388-390 and 393-394.

Each receipt separates reportedValues from derivedValues and lists unreported coordinates. No absent CI, SE, exact p, df, standardized effect size or test statistic has been reconstructed.

The two unidentified CV-only under-review rows remain unresolved: the supplied CV confirms the aggregate count of eight and names six entries, but gives no title, author list, venue or DOI for the other two. This is now explicit in AliceBrownBibliographicReconciliationExact.agda.

## Remaining primary-source work

The 93-row state ledger is complete, but full numerical ingestion is not. The remaining task is to inspect the other source-specific primary papers and record, where present, the same coordinates and locators. Conceptual, framework, presentation, resource and qualitative sources will receive explicit non-applicable or descriptive receipts rather than fabricated inferential values. Promotion relations remain deferred.


## Exhaustive primary-ingestion coverage

The inferential module now maps all 93 ledger rows to an explicit primary-ingestion state:

- 11 rows have named source-located coordinate receipts;
- 35 rows are source-local numerical/statistical receipt rows, of which the six named receipts now carry exact primary-paper extraction;
- 21 rows are reviewed as non-inferential at the current source surface;
- 31 rows remain abstract-only;
- 6 rows remain review-stage unresolved.

This is exhaustive coverage of the corpus object, not a claim that every primary full text was available. The primaryFullTextInferentialValuesFullyIngested flag therefore remains false. The formal distinction is:

primary-ingestion-state coverage does not equal primary-full-text coordinate coverage.

No unavailable value is converted into zero, not applicable, or a promotion claim.
