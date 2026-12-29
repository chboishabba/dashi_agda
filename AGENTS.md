# Agent Notes

## Source attribution is mandatory repository style

For any source-derived module, theorem surface, empirical claim, calibration,
bridge, dataset use, standard, or external construction, attach **recoverable
source attribution whenever it is available**. Do not leave externally derived
claims source-free.

Prefer the strongest stable identifier available, roughly in this order:

1. DOI (and optionally its `https://doi.org/...` resolver URL);
2. another stable scholarly/standards/archive identifier (arXiv ID/DOI,
   PMID/PMCID, ISBN, RFC, Handle, dataset ID, etc.);
3. a canonical publisher, institutional, project, or repository URL;
4. author + title + venue/year;
5. any other accurate provenance that lets a reviewer recover the source.

A missing DOI is **not** permission to omit attribution. A link, author, title,
theorem/section locator, repository commit, dataset version, or other useful
provenance is preferable to silence. Never invent metadata that is not known.

For source-derived Agda, put provenance near the top of the module and, when
source identity is structurally important, expose it through a typed
source/registry/attribution surface rather than only a prose comment. Preserve
the distinction between:

```text
external source claim / datum
        !=
DASHI formal reconstruction
        !=
DASHI cross-source inference
        !=
new DASHI theorem / synthetic extension
        !=
promotion / external adjudication
```

If a source merely motivates a new DASHI witness or theorem, cite it as source
calibration and explicitly label the new mathematics as a DASHI extension; do
not attribute repository mathematics back to the source authors.

The normative detailed policy is [`Docs/SourceAttributionPolicy.md`](Docs/SourceAttributionPolicy.md).
A source-derived change should normally fail review when recoverable provenance
was available but omitted.

## Operational notes

The **only allowable Agda entrypoint** for this repository is:

```bash
scripts/run_agda29_parallel_check.sh
```

- **Never** invoke bare `agda`, system `/usr/bin/agda`, Nix-store ad-hoc binaries, or non-sanctioned wrappers directly.
- **Always** run Agda verification through:
  ```bash
  # For non-interactive / agent execution, pass DASHI_NO_TMUX=1 to avoid detached tmux sessions:
  DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh DASHI/Path/To/Target.agda
  ```
- If the binary needs pre-resolution for sandboxed or non-Nix environments:
  ```bash
  AGDA_BIN="$(nix build --no-link --print-out-paths /home/c/Documents/code/agda#debug.bin)/bin/agda"
  DASHI_NO_TMUX=1 AGDA_BIN="$AGDA_BIN" scripts/run_agda29_parallel_check.sh DASHI/Path/To/Target.agda
  ```
Any Agda invocation outside `scripts/run_agda29_parallel_check.sh` is prohibited by repository operational policy.

### Normative operational details

The pre-existing operational, Agda/Nix, proof-lane, audit, and promotion notes
remain normative and are preserved verbatim in
[`Docs/AgentOperationalNotes.md`](Docs/AgentOperationalNotes.md). **Agents must
read that file before making repository changes.** This root file is the
front-door style contract; the linked operational notes are part of the same
agent instructions.

## Navier–Stokes: canonical workset before Round files

For any NS task, run `python scripts/ns_canonical_focus.py --route <goal>`
(e.g. `R823`, `B`, `B4`), then read the primary owner first. The registry
lives in `config/ns-round-extraction-targets.json`, backed by the merged
Round extractor from PR #1232. It is routing evidence, not proof authority.

Do not grep or load the entire RNNN archive into context, infer thousands
of independent obligations from its package count, or mint a new
`RoundNNNExact.agda`/`RNNN` Lean implementation before checking the
canonical route and its existing theorem dependencies. Inspect one exact
historical declaration using `--historical-symbol` only if still needed.

For the auxiliary R823 reserve decision, reuse
`dashi_lean4/NSBControl/Rational345R823DecisionFreeze.lean` and its
literal R760/R830/Round71 sources. That source-written negative-reserve
route is NOT the unforced Clay B theorem, nor kernel-certified by metadata.
The positive B estimates and continuation have their own canonical owners.

Guard newly added numbered source files with
`python scripts/ns_canonical_focus.py --guard-new-rounds <base-ref>`;
a new numbered unit requires an explicit, independently justified
mathematical need and source attribution. Preserve old theorem-bearing
history; don't delete or mechanically alias it without same-object proof.

### 2026-10-24 NS A/B physical negative-control priority

Before proving a new B4 physical signed covariance estimate, inspect
`scripts/ns_b4_literal_padding_adversary.py` and its exact test.
The **strict** R63 dyadic classifier yields a globally smooth fixed
real shear with unbounded full-fibre signed defect under zero-mode
padding, while the literal Core-Core companion is fixed from N>=9.
If the proposed `localED` is bounded on that same physical state,
the current cutoff-uniform B4 conjecture is mathematically false.
Do not build another Round module to 'prove' it; identify the actual
ED semantics and derive a padding-invariant same-source R440 estimate.

For whole-space A, reuse the existing
`NSTriadKNEuclideanCanonicalProjectedInteractionExact` local
divergence-form/Leray constructor and
`NSWholeSpaceFiniteConvolutionSingleLimitExact` energy-square
quadrature. The unpaid theorem is the *actual* space-to-Fourier
transform on one continuum NS solution, with the low/high physical
envelope and continuation. Never use an arbitrary `Set`-typed
transform equality or a free-variable positive R9 Gram majorant
as proof.
### Source-fixed B4 no-go and A H¹ physical Fourier source (24 October 2026)

The prior ED-source ambiguity is now paid: the original R219/R109/R469
selected-pair local ED on the fixed smooth shear is at most 4 for every
cutoff (and the global pair bound is 32), while full-fibre signed R440
defect diverges and literal core companion freezes. **Do not attempt
to prove the impossible original full-fibre strict B4 estimate.**
Inspect `NSUnforcedAnalyticCuts.physicalR440_zero_padding_increment`,
the exact evaluator, and the source owner. Search for a padding-invariant
same-object R440 critical-production formulation instead; don't substitute
another diagnostic simply because its bound is easy.

On whole-space A, use the standard same-physical-u L² tensor Fourier
identity and the H¹ nonlinear-source estimate
`|F[P div(u⊗u)]| <= min(E*|xi|, sqrt(E*D))`.
This yields a globally L² direct heat-inverse Fourier envelope
`8*pi*E^(3/2)*sqrt(D)/nu²` for its squared norm. This is not global
regularity, is not already the signed centered-resolvent A2, and
still needs Agda Bishop Fourier/Plancherel transport. See the roadmap
and `scripts/ns_a_schwartz_fourier_same_object.py`.

### Canonical B4 next proof path and A Fourier density (24 October)

The padding-invariant alternative is NOT new: inspect
`NSTriadKNFixedOutputPhysicalOutputRateNormalFormExact`,
`NSTriadKNR650RateKernelCrossGradientNormalFormRound681Exact`,
`NSTriadKNR650RateKernelInputLaplacianCollapseRound684Exact`,
`NSTriadKNR650RateKernelCommutatorEndpointRound685Exact`, and
`NSTriadKNR650GlobalSignedRateLiftInputLaplacianRound690Exact`.
Those existing source proofs use physical output heat rate and
`sum(p·q)*coherent_work`, avoiding the false fibre-mean B4 payment.
Quantitative signed physical cross-gradient bound AND exact equivalence
to the original selected B4 critical-production consumer remain
independent obligations. Do not recreate this prior art as RNNN units.

For A, the strong H1 density inequality
`||Fourier[Stokes(u)-Stokes(v)]||²_L2xi <=8*pi*A(u,v)*B(u,v)/nu²`
with actual tensor/convection L1 differences is already derived
mathematically and checked by exact symbolic integration. It is NOT
a Bishop kernel receipt or A2 signed resolvent estimate.
Read `scripts/ns_a_schwartz_fourier_same_object.py` and roadmap first.

## Native proof-symbol snowball for active SAT/ETH max-cut

For the OpenAI SAT/ETH integration, **discover before writing a new proof**.
The authoritative [39 exact remaining lemma/certificate register](docs/superpowers/plans/2026-10-31-openai-math-exact-lemma-maxcut-ledger.md),
[175 prioritized symbol-search terms](docs/superpowers/plans/2026-10-31-local-symbol-snowball-terms.json),
and [workstation-agent workflow](docs/superpowers/plans/2026-10-31-local-symbol-snowball-agent.md)
are maintained on the existing Agda #1212 integration branch.
Run `scripts/run_openai_math_symbol_snowball.py` against the native
`dashi-repo` semantic index and, optionally, the sibling Lean repository.
Do **not** implement a competing symbol database, redefine the original
circuit evaluator or unique-gate proof, or treat a similar name/number/DA51
or QID as a kernel-verified same-object theorem.

The Agda Golden proofs and Lean downstream remain distinct authorities.
The original source-written P1/P2 and staged Lean P3/P4 require exact-head
compiler acceptance and a verified real executable source-to-machine
translation with time and **every-prefix** space costs.
No CI is required for this research workflow; executable Python checks
do not establish Lean or Agda kernel acceptance. Preserve the existing
attribution and operational policies above, including ESD import-only
and original Ibrahim Monster 3B proof ownership.
## Default proof search: historical iteration noise

Use `rg -g '*.agda' PATTERN DASHI` for active proof sources. Retained
Round/R-numbered proofs must stay visible; only generated receipts and
recoverable quarantine are excluded by default. Use `rg --hidden --no-ignore`
on the archive explicitly for historical recovery. Refresh both ignore files
with `python scripts/round_migration_driver.py --tidy-search`.
Run `python scripts/round_cleanup_acceptance.py` for final mechanical
acceptance. Do not solve open theorems during routine tidying.
