# Alice Brown source structural crosswalk — 29 December 2026

The corpus now has a source-level non-promotion mapping:

[
slongmapsto
(mathsf{fibre}(s),mathsf{path}(s),mathsf{gate}(s),mathsf{residual}(s)).
]

This is implemented in `AliceBrownSourceStructuralCrosswalkExact.agda` for the 93 identified source/review receipts.

The crosswalk deliberately excludes:

[
mathsf{PromotionDimension}.
]

It prepares the corpus for later interpretation without making a promotion claim.

## Structural coordinates

[
egin{aligned}
mathsf{Fibre}&in
{	ext{online engagement},	ext{student voice/agency},
	ext{family/child ecology},	ext{pedagogy/institution},
	ext{translation/capacity},	ext{presentation},	ext{review}}\
mathsf{Path}&in
{	ext{observation}	o	ext{interpretation},
	ext{observer}	o	ext{agency},
	ext{context}	o	ext{practice},
	ext{framework}	o	ext{practice},
	ext{research}	o	ext{resource},
	ext{research}	o	ext{presentation}}\
mathsf{Gate}&in
{	ext{attribution},	ext{observation},
	ext{participation/agency},	ext{context},
	ext{translation},	ext{review status}}\
mathsf{Residual}&in
{	ext{causal},	ext{agency},	ext{context},
	ext{transfer},	ext{uptake},	ext{audience},	ext{metadata}}.
end{aligned}
]

## Statistical status

The source statistics remain un-ingested:

[
mathsf{StatsIngested}=mathrm{false}.
]

The repository is ready for a later extraction pass with the source-level schema:

[
(	ext{sample},	ext{population},	ext{design},	ext{estimand},
	ext{measure},	ext{estimate},	ext{uncertainty},	ext{missingness},
	ext{limitations}).
]

No values are inferred from titles, abstracts, publication type or formalisation structure.

## Attribution

Every receipt retains:

[
(	ext{source key},	ext{source-record module},	ext{attribution owner}).
]

Source authorship remains source-bound. Johl Brown/DASHI appears only as the formalisation owner.

## In-repository mathematical layers now available

[
egin{aligned}
&	ext{interpretive coding and ontology};\
&	ext{epistemic agency and observer separation};\
&	ext{dialectic and cross-paper firewalls};\
&	ext{trauma relational perspective};\
&	ext{memory fibre and learning algebra};\
&	ext{developmental attunement / brain-language boundary};\
&	ext{biology and chemistry aggregates as unattached external lenses};\
&	ext{statistics and experimental-design admissibility};\
&	ext{diagnosis, recharting, selective invalidation and recursive maintenance}.
end{aligned}
]

The biology and chemistry objects are explicitly not treated as Alice-corpus findings. They remain external repository lenses until an independently attributed source bridge exists.
