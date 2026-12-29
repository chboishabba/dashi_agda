# Alice Brown ontology/epistemic corpus crosswalk — 29 December 2026

This is the non-promotion layer. It prepares the corpus for later discussion without encoding promotion dimensions.

## What is now represented

[
mathcal C_{mathrm{nonpromo}}=
(mathsf{sources},mathsf{attribution},mathsf{domains},
mathsf{epistemic gates},mathsf{stats boundary}).
]

The domain registry covers:

[
{
	ext{abstract},
	ext{ontology},
	ext{epistemic},
	ext{philosophy},
	ext{trauma},
	ext{memory},
	ext{learning},
	ext{brain},
	ext{biology},
	ext{chemistry},
	ext{statistics},
	ext{experimental design}
}.
]

Each of the 93 identified source/review records now has a source-record module pointer and an attribution-owner pointer. This is an attribution index, not a new claim of authorship.

## Statistics status

No source-specific statistics have yet been ingested into the corpus object.

Not yet populated:

[
n, ar{x}, s, hat{	heta}, SE, CI, p, 
mathrm{OR}, mathrm{RR}, 	au^2, I^2, mathrm{ICC},
mathrm{design}, mathrm{estimand}.
]

The repository does contain general admissibility and experimental-design objects, but those are gates:

[
	ext{design admissibility}

eq
	ext{source result}.
]

The next statistical pass would extract, per quantitative source:

[
(	ext{sample},
	ext{population},
	ext{design},
	ext{estimand},
	ext{measure},
	ext{estimate},
	ext{uncertainty},
	ext{missingness},
	ext{limitations}).
]

For qualitative, conceptual, resource and presentation outputs, the correct value is not zero; it is:

[
mathrm{NotApplicableOrNotReported}.
]

## Attribution

Each source receipt has:

[
(	ext{source key},
	ext{source record module},
	ext{attribution owner},
	ext{attribution role},
	ext{statistics status},
	ext{boundary}).
]

The source record remains attributed to the listed authors. Johl Brown/DASHI is recorded only as the formalisation role.

## Deliberately deferred

No promotion dimension is included:

[
mathsf{PromotionDimension}
otin
mathcal C_{mathrm{nonpromo}}.
]

The promotion crosswalk remains a later local discussion layer.
