# Alice Brown tranche 1 — ten-source formalisation report

**Branch:** `codex/alice-brown-tranche1-ten-formalisation-20261229`  
**Scope:** source-local formalisation only. No new cross-paper synthesis or ESD promotion is asserted.

## What was formalised

Each source is represented by the shared `TrancheSource` record in `DASHI/Biology/AliceBrownTranche1TenSourcesExact.agda`. Every row carries:

- stable source key;
- title, authors, venue, year and DOI;
- source kind;
- origin and metadata status;
- source-level contribution;
- source-level boundary;
- prior-art anchor;
- `sourcePaperClaim` claim register;
- explicit rejection of cross-paper promotion.

This means the ten papers are formalised in their own right without inventing ten unrelated ontologies.

## Ten records

| # | Source | Prior-art reuse | What the formalisation preserves |
|---:|---|---|---|
| 1 | Redmond et al. (2018), *An online engagement framework for higher education* | OEF framework anchor | Framework contribution; no universal causal model |
| 2 | Brown et al. (2022), *A conceptual framework to enhance student online learning and engagement* | OEF framework anchor | Conceptual account; no tested intervention effect |
| 3 | Brown et al. (2023), *The creation of a nudging protocol* | Nudge intervention anchor | Protocol as source contribution; no universal efficacy |
| 4 | Brown et al. (2024), *The effectiveness of nudging key learning resources* | Nudge intervention anchor | Study-local effect claims remain bounded by design and setting |
| 5 | Redmond et al. (2023), *Student perceptions of online engagement* | Engagement observation anchor | Perceptions as situated evidence; no complete student-state claim |
| 6 | Maloney et al. (2023), *Online engagement fatigue* | Engagement observation anchor | Fatigue as source-defined construct; no individual inference outside measurement |
| 7 | Brown et al. (2026), *Online strategies instructors employ...* | OEF framework anchor | Instructor strategies; no automatic student authority or causal effect |
| 8 | Dann et al. (2024), *Making sense of student feedback and engagement using AI* | Existing OEF/AI feedback formalisation | Bounded classifier feasibility; no student meaning or pedagogical authority |
| 9 | Brown & Kimber (2026), *Repositioning Student Voice and Agency* | Existing student-voice/agency bridge | Epistemic-participation argument; no automatic agency from consultation |
| 10 | Finn & Brown (2025), *Custodians of an ecology of data* | Existing ecology-of-data bridge | Person-place custodianship; no infallible context recovery or causal effect |

## Why these ten

This is a coherent first tranche because it contains:

- the OEF foundation;
- its conceptual refinement;
- nudge protocol and effectiveness;
- student perception and fatigue observations;
- instructor strategy evidence;
- AI feedback classification;
- student voice/agency correction;
- ecology-of-data/context correction.

The tranche therefore tests whether one shared source-local formalisation can accommodate framework, intervention, observation, AI proxy, epistemic agency and ecological-methodological sources.



## Explicit source-specific modules

The ten source formalisations are printed separately so that each document can be reviewed without reconstructing it from the aggregate:

1. `AliceBrownTranche1Source01AnOnlineEngagementFramework2018Exact.agda`
2. `AliceBrownTranche1Source02OnlineEngagementConceptualFramework2022Exact.agda`
3. `AliceBrownTranche1Source03NudgeProtocol2023Exact.agda`
4. `AliceBrownTranche1Source04NudgeEffectiveness2024Exact.agda`
5. `AliceBrownTranche1Source05StudentPerceptionsOnlineEngagement2023Exact.agda`
6. `AliceBrownTranche1Source06OnlineEngagementFatigue2023Exact.agda`
7. `AliceBrownTranche1Source07OnlineStrategiesInstructors2026Exact.agda`
8. `AliceBrownTranche1Source08AIFeedback2024Exact.agda`
9. `AliceBrownTranche1Source09StudentVoiceAgency2026Exact.agda`
10. `AliceBrownTranche1Source10EcologyOfDataCustodianship2025Exact.agda`

Each module exposes `sourceFormalisation`, `sourceFormalisationPriorArt`, `sourceFormalisationContribution`, `sourceFormalisationBoundary`, the source-claim register witness and an explicit cross-paper-promotion rejection witness.

## Attribution outcome

The formalisation retains the following separation:

[
	ext{source claim}

eq
	ext{DASHI cross-paper relation}

eq
	ext{formal representation}

eq
	ext{empirical ESD finding}.
]

The ten records all use the `sourcePaperClaim` register. Cross-paper relations and Digital-ESD comparisons remain deferred to the later phases.

## Metadata status

The three existing canonical sources—AI feedback, student voice and ecology of data—use the existing registry-origin status.

The seven additional sources carry `cvSuppliedPendingIndependentCheck` and `suppliedCvDoiPendingIndependentCheck`. This is intentional: the CV and supplied profile provide the source coordinates, but this tranche does not silently convert those coordinates into an independent bibliographic audit.

## Result

The prior-art reuse worked. We did not need ten new abstract concepts. The existing OEF/AI feedback, student voice, ecology-of-data and claim-register machinery was sufficient to formalise the ten source-local records. The next tranche can reuse the same `TrancheSource` schema and add only genuinely necessary source kinds or boundaries.
