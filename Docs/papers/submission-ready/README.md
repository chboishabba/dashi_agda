# DASHI submission-ready manuscript collection

This directory is the editorial collection for concise, journal-style
manuscripts. It is intentionally separate from the historical and working
material under `Docs/papers/`, `Docs/proofs/`, `Docs/roadmaps/`, and the formal
source trees.

## What belongs here

- `manuscripts/`: clean candidate research bodies, with no portfolio-pass
  chronology or worker diary embedded in the prose. A file here is not called
  submission-ready until the journal screen and roadmap gates are satisfied;
- `support/`: non-submission notes, historical antecedents, and architecture or
  diagnostic material that should not be advertised as journal papers;
- `support/dashiCFD-ns-integration-audit.md`: first actual sibling-repository
  audit, showing how dashiCFD feeds Paper 1 without becoming a duplicate paper;
- `support/sibling-dashi-research-audit.md`: content audits for dashiBRAIN,
  dashiCORE, dashiRTX, dashifine, dashiQ, dashiTRADE, and dashitest;
- `manuscript-inventory.md`: identity, title, disposition, and source owner;
- `final-paper-slate.md`: the completed editorial audit and definitive active
  paper list;
- `clay-coverage-matrix.md`: coverage and publication decisions for the active
  Clay lines;
- `369-variant-crosswalk.md`: mapping between base Clay papers and the
  repository's 369 variants;
- `pr-contribution-register.md`: initial oversight pass over important Agda and
  Lean PRs;
- `other-paper-candidates.md`: title-only triage of possible independent
  contributions not already covered by Papers 1–11;
- `journal-screen.md`: admission criteria preventing internal architecture or
  changelog material from being presented as a research paper;
- `roadmap.md`: editorial work plan, acceptance gates, and unresolved gaps.

Proof receipts, generated reports, historical drafts, source ledgers, and
long-form changelogs remain in their existing locations. They are evidence and
source material, not automatically manuscript prose.

## Claim boundary

These are working submission drafts. A formal receipt is not by itself a
published theorem, an external authority result, a physical realization, or a
Clay solution. Each manuscript must distinguish external source claims, DASHI
formal reconstructions, cross-source inferences, new DASHI mathematics, and
promotion or peer-review status. Recoverable source attribution is mandatory;
see [`Docs/SourceAttributionPolicy.md`](../../SourceAttributionPolicy.md).

## Current scope

The completed editorial disposition is in
[`final-paper-slate.md`](final-paper-slate.md). The historical numbered
corpus is not the paper count: the audit identifies eight active papers and
two conditional additions. Paper 0, Paper 2a, and Papers 4–8 are support,
historical, or conditional formal-methods material; Paper 7 is specifically
internal composition/governance, not a paper. RH, BSD, Hodge, and the 369
variants remain explicitly bounded dossiers or companions until their stated
gates are paid.

The collection is maintained from current `master` in this repository and the
current `main`/owner surfaces in `../dashi_lean4`; unchanged original files are
never replaced by this editorial copy.
