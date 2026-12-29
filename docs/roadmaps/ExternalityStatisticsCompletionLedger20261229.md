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
