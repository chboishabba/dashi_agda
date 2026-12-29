# Alice Brown corpus completion roadmap — 29 December 2026

## Purpose

The source-local formalisation now covers the identified publication and research-output sequence, plus
the remaining CV artefacts and invited presentation records. This roadmap records the two layers that
cannot be completed from the current CV alone.

## 1. Under-review/forthcoming papers

The CV summary reports eight papers under review. The detailed CV identifies six by title and leaves two unresolved. The repository
therefore records only:

[
N_{mathrm{underReview}}=8,qquad
N_{mathrm{identified}}=6,qquad
N_{mathrm{unresolved}}=2,qquad
operatorname{TitlesAvailable}=mathrm{false}.
]

The six named entries are formalised in `AliceBrownUnderReviewIdentifiedExact.agda`. Two unresolved entries remain without invented titles, authors, venues, DOIs, claims or impact statements. Two named entries also carry a possible version-overlap boundary and are not double-counted as new accepted publications.

## 2. Promotion evidence and metrics

The promotion documents and metrics spreadsheet form a distinct evidence corpus, not a bibliographic
corpus. They should not be added to a public repository as raw personal or evaluative evidence without
an explicit publication decision.

The safe formalisation boundary is:

[
mathcal E_{mathrm{promo}}=
(mathcal P,mathcal M,mathcal A,mathcal I,mathcal R)
]

where:

- (mathcal P) = promotion claims;
- (mathcal M) = metric observations;
- (mathcal A) = artefact/evidence links;
- (mathcal I) = interpretation and admissibility conditions;
- (mathcal R) = residual or missing-evidence register.

For each promotion claim (p):

[
operatorname{SupportedBy}(p)
iff
exists einmathcal E:
operatorname{Admissible}(e)
land
operatorname{ScopeMatch}(e,p)
land
operatorname{ProvenanceKnown}(e).
]

The crosswalk should be prepared privately first, with a public-safe summary only if Alice elects to publish it. Raw
metrics, internal promotion wording, CV working material and personal evidence should remain outside the public
repository unless explicitly approved.

## 3. Corpus-level loom — completed

The canonical corpus loom has now been integrated in `DASHI/Biology/AliceBrownCorpusLoom.agda`. It carries the tranche source lists and presentation records as source fibres, while retaining the existing nine-fibre structure and firewalls.

The loom is:


[
mathsf{Loom}(mathcal C)=
(	ext{fibres},	ext{paths},	ext{junctions},	ext{residuals},	ext{consumers}).
]

Then crosswalk each promotion claim to:

[
(	ext{source fibre},	ext{output kind},	ext{influence path},
	ext{evidence consumer},	ext{residual}).
]

The resulting promotion formalism should distinguish:

- research contribution;
- pedagogical leadership;
- sector translation;
- capacity building;
- invited esteem;
- evidenced impact;
- unresolved or unverified claims.

## 4. Promotion crosswalk — completed

The public-safe claim/evidence crosswalk is implemented in `DASHI/Biology/AliceBrownCorpusLoomPromotionCrosswalkExact.agda`. It separates contribution, leadership, translation, capacity building, invited esteem, evidenced impact and unresolved boundaries. Raw promotion metrics remain unpublished.

The remaining private task is to join the metrics spreadsheet and promotion draft to those crosswalk entries, with provenance and scope checks.

## Current public boundary

The public repository now contains source identity, output typing, contribution, boundary and prior-art anchoring.
It does not contain raw promotion metrics or private evaluative material.