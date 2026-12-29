# PR/contribution oversight register

This is the first editorial pass over the current Agda and Lean PR histories.
It is deliberately a high-value register rather than a second copy of every
PR description. The full title inventory remains recoverable with `gh pr list`
for each repository; this file records where important contributions belong.

| PR | Repository | Contribution | Editorial classification | Destination |
|---|---|---|---|---|
| #1567 | Agda | reconcile Paper 0–10 drafts with current owners | already represented | manuscript inventory and Papers 0–10 |
| #1551 | Agda | RH/BSD/NS/Hodge four-endpoint rollup | prose extraction needed | Clay matrix and Paper 8 cross-paper section |
| #1548 | Agda | polynomial semantic coverage / SAT endpoint | already represented | Paper 11 |
| #1539 | Agda | NS W2 negative result and R752 boundary | prose extraction needed | Paper 1 negative-results section |
| #1538 | Agda | BSD level-32 same-curve route | prose extraction needed | BSD candidate/369 crosswalk |
| #1533 | Agda | RH/GRH source provenance and geometric transport | candidate standalone | RH roadmap and future manuscript |
| #1536/#1557/#1589 | Agda | YM Wilson source, F19 normalization, P.408 signed cell | already represented | Paper 3 source/results sections |
| #1546 | Agda | exact CM/π/GMP certificate line | already represented | Paper 9 |
| #1545 | Agda | Monster/Heisenberg cyclotomic and ATLAS route | already represented | Paper 10 |
| #1554/#1547 | Agda | C3/369 Hopfion and integrated GR geometry | already represented | Paper 2b and 369 crosswalk |
| #1590 | Agda | Pleccative trialectic division and 3-adic parity | separate candidate | non-numbered satellite |
| #1594/#1550/#1560 | Agda | X369 source masks, future quotient, hyperfabric | prose extraction needed | Paper 11/X369 companion |
| #1569 | Agda | unforced DSS/NS recurrent-profile search | support/negative control | Paper 1, not a new paper |
| #40/#39 | Lean | Hodge cycle and BSD cohomological/Sha routes | candidate standalone | Hodge/BSD roadmap |
| #50/#77 | Lean | RH analytic max-cut and zero-free donor | candidate standalone | RH roadmap |
| #11/#14 | Lean | NS analytic leaves and compactness interfaces | already represented | Paper 1 |
| #12/#15 | Lean | YM continuum measure/covariance routes | already represented | Paper 3 |
| #24/#25/#28/#41 | Lean | J369/Ogg/SSP and small-characteristic recognition | prose extraction needed | 369 crosswalk and RH companion |
| #51/#53/#66 | Lean | Millennium submission/adapters and acceptance surfaces | support/architecture | Paper 8 and roadmap |

Other PRs concern attribution, biology, economics, tooling, or external source
intake. They remain searchable and are not promoted to standalone mathematical
papers without a coherent contribution and source owner.

## Audit snapshot

On 2026-12-16, the GitHub REST pagination pass recovered 1,584 Agda PRs
(1,177 merged, 35 open, 372 closed) and 132 Lean PRs (108 merged, 17 open,
7 closed). The title scan was used for triage, not as proof that every PR
belongs in a manuscript. Full metadata remains recoverable with:

```text
gh api --paginate repos/chboishabba/dashi_agda/pulls?state=all\&per_page=100
gh api --paginate repos/chboishabba/dashi_lean4/pulls?state=all\&per_page=100
```

A title-only keyword pass found 866 topical Agda titles and 82 topical Lean
titles. It did not inspect PR bodies, diffs, or proof acceptance; those counts
are an oversight signal only. The rows above are the journal-contribution
shortlist, not a claim that every matching title deserves a paper. The separate
[`other-paper-candidates.md`](other-paper-candidates.md) file records the
possible independent contributions that emerged from that scan.

The next editorial pass should turn this inventory into a machine-readable
JSONL register and compare changed-file manifests, rather than copying all PR
titles into manuscript prose.

