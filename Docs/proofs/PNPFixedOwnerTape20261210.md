# §155 — Fixed original acquisition tape, local frame banks and exhausted suffix cache

2026-12-10. Entry Agda #1548 6307d27c, Lean #119 5d84d811. Reuse §151 live incidence, §153 source points, §154 exact-one ingress and actual guarded event, §123 binary-sweep literal tape, §149 fixed occurrence projection, and CodedFiniteStandardMachineExact.compileFiniteStandard/compiledTransitionExact. Classical deterministic DFS, marked-cell single-tape transport and memoized backtracking; no priority claim for these standard algorithms. No subagents, CI, merge or default promotion.

## Fixed program, source-owned prepared wire

The terminal CodedRecovery SearchCode requires canonical original Cook bits and contiguous occurrence witness from final head. This is NOT yet that code. This round realizes the guarded acquisition loop on one fixed single tape per variant, with a prepared original incidence wire. No source-specific transition table, host stack, host mask arithmetic, or host memo during the literal run. Source preparation and output decode are still outside this literal clock.

[Executable compiler, runner and tests](../../scripts/check_pnp_fixed_owner_tape_20261210.js). prepare derives natural owner groups from original postings and exact remaining incidence. For each original group include skip and every original column ID exactly once. Row-local flag is two base-3 digits indexed by current Boolean coverage: 0 rejects, 1 writes 0, 2 writes 1. Guard is outside-before zero, original owner condition, no overlap and retirement paid. Successful next bit is union restricted to keep. This is the same §154 event, no change in semantics. auditWire independently enumerates unowned supports, derives before/keep/retire, checks all alternatives, row digits, original slots and full tape layout against caller source. No witness precomputed or supplied. Uncovered rows unsupported by this wire, no new negative authority; bounded setup refusal separate.

Global machine 49 active states + 3 quiescent states, 50 symbols, 2450 transitions. Tape H, global bank, delimiter, owner groups, original alternatives and row digits, E. A0 untried, A1 selected/in flight, A2 tried. G0 unentered, G1 current, G2 descended. Row marks transport exactly one bit per excursion; saved input in selected alternative's D record permits rollback. Successful terminal selected original IDs independently replay exact cover. Quiescent EMPTY is restricted prepared-wire exhaustion, not an original terminal negative certificate.

Local-frame machine 73 active + 3 quiescent states, 50 symbols, 3650 rules. Each group has own bank before choice records. Read-only guard fails early with no valuation change; on complete guard success commit with saved entry bits; copy committed mask only to next group bank on descent. Restore the parent's entry from selected option D records on backtrack. After child exhaustion reset tried markers and restore parent. Finite tape itself is continuation stack. No hidden array state in dispatch. Each simulated rule writes one symbol, moves at most one cell, increments literal counter exactly once. Passive counters not used for machine decisions. One less than actual quiescent clock refuses; exact cap succeeds. Timeout publishes no witness. These clocks are from prepared wire, not original Cook clock or native Blaze clock.

## Literal memo and original path

Memo variant has 77 active + 3 quiescent states, 56 symbols, 4312 rules. Each local frame carries a valid bit M0/M1 and a separate saved dead-entry coverage bit in each bank cell. When all alternatives exhausted and entry restored, store the entry, mark valid. On next entrance compare the entire live coverage bank (including zero outside scope) at that same original owner; only a match skips the entire suffix. Miss scans as before; overwrite only after complete exhaustion. Same-stage future incidence and coverage imply identical continuation languages by LiveFrontierRetirement151/frontierContinuation_iff. This is a one-entry cache per frame, not the full JS dead-key set. No eviction or hash hiding; comparisons and writes are literal transitions. Parallel original alternatives are retained, not identified. Memo benefit is workload-dependent: 316 matched controls,16 hits,14 improved, aggregate 792907 vs 780826 transitions (small overhead). Explicit four-row supports [1,1,6,10,12] empty family, 5197→3478 with one memo hit. No compulsory memo promotion. Witness-only consumer; §152 full archive retained separately, not reconstructed from this run.

## Matched literal clocks

Prepared original incidence (natural owner order), cap 90M:
| stages,channels | global | local no memo |
|---|---:|---:|
|3,1|14181|6353|
|6,1|377430|74642|
|9,1|2263443|283169|
|3,2|13787422|1396733|
|6,2|UNKNOWN|11316005|
|9,2|UNKNOWN|36010685|
|3,3|UNKNOWN|7220025|

Layout change alone is ~8x at 9,1, ~9.87x at 3,2 (early guard also changed; not pure layout isolated). Original compact CNF ingress sorts/deduplicates rows, so actual wire/clock differs slightly. Memo variant through actual pullExactOne, independently audited original wire, literal execution, independent K.valid on original signed CNF:
| stages,channels | ingress logical work | preparation logical work | independent audit work | literal transitions | tape cells |
|---|---:|---:|---:|---:|---:|
|3,1|855|882|662|6458|218|
|6,1|3197|4662|3806|75134|1202|
|9,1|5859|16437|12770|284336|2978|
|3,2|13770|14797|10355|1345482|2498|
|6,2|53448|113605|78068|11114358|14768|
|9,2|94829|352261|236633|35578506|37118|
|3,3|30836|41637|29621|6748967|7157|
|6,3|123529|492492|318746|59789366|43130|
|9,3|222160|1648365|1039295|UNKNOWN at90000000|108911|

No memo hits on those particular positive paths. Total literal steps of this final nine-source campaign 204942607 including refusal. Do not add logical ingress/setup/audit estimates to literal clock and call it an ordinary-machine bound. The dense wire uses one digit per row per alternative plus local banks, hence O(rows*(columns+groups)) cells, not compact sparse incidence physically. Scan costs can be high even on easy witness families. Every finite branch terminates under unbounded execution on admitted prepared sources by finite increasing depth and exhaustive finite alternatives; number of explored prefixes can be exponential. No polynomial guarantee. The dense k64t0 hard source not rerun. Need source-derived sparse event wire, costed original ingress and actual contiguous occurrence output next; no gratuitous new terminal theorem.

## Formal source and verification

[PNPFixedOwnerTape155](../../DASHI/Mathematics/Complexity/PNPFixedOwnerTape155.agda) generated from the tested memo table, Fin80 states/Fin56 symbols, three terminal rows have no rules, all 4312 active rules explicit. Reuse existing compileFiniteStandard and compiledTransitionExact to write transitionPreserved; no guessed dispatch proof. Numeric indices in range; total clip conversion saturates outside range but generated table uses only admitted indices. Not yet kernel-checked, no code-to-wire induction or native CodedRecovery execution receipt claimed. Lean PNPBooleanSeparatorExact.packedCellExact155 and deadSuffixReuse155 source-written f8f41a25; latter uses actual existing frontierContinuation_iff. Full machine refinement needs prepared-wire relation, guard/restore/copy/entry/exhaustion invariants, same-stage memo validity and exact step composition; canonical original input and occurrence output not implemented as tape operations.

Executed isolated V8 actual source: 400 first controls,331 admitted (275 positive/56 empty,75 child rollback cases),69 uncovered refusals,331 exact cap comparisons, global/local equivalence. Separate 240 controls (190 admitted,50 unsupported),29436 exhaustive original assignment comparisons,190 exact local cap refusals,570 wire tamper refusals; seven original-CNF local controls,55485517 total qualification steps. Memo316 admitted exact equivalence and one-step cap refusals,16 hits. Final nine-source memo integrated campaign as table above. Generator output compared exactly to stored generated source before adding transitionPreserved (a28994ff); final generator regenerates the new source. Reproducible command script default, --qualify, --memo, --emit-agda. No native kernel, CI or external runtime qualification. Reference JS finite-table lookup; not a hardware benchmark.

## Reconciled P0

C1: actual fixed witness acquisition loop for admitted prepared exact-one incidence, not uniform affordable paidQuery. C2: genuine fixed finite table, standard code source-written, but canonical Cook-to-wire and output lowering and source/clock refinement unpaid. H1: actual literal cost on particular solver only, no universal calibrated failure. H2: fixed local guarded execution, stack and cache are useful donor, but conditional complete recurrence, all native overhead and same ordinary-machine bound still open. S1: no arbitrary-degree universal miss from this implementation's refusals. D=1440 max(1,p)^2 unchanged. No promotion of any Clay terminal endpoint. Next weld: canonical compact ingress + sparse frame/address transport + actual occurrence output (separate projection from full archive), then original execution receipt, not another generic inverse.
