# Section80 — intrinsic residual census and quadratic finite-state realization
2026-12-01. Parent #1548 9fa04e41cdc17c8af497f099a98a2717d4b624ba; #1549 8c1091c45c3ffa8c1eb87f527fcce61d9137c07d; Lean #119 d484e907b32fa36ed84915dbcb3ebda76a61a3de. Section96 controlling; all thirteen universal contracts OPEN. No new endpoint claim.

## A. Correct measurement and owner reuse
The proposed universal residual O(log n) requirement is sufficient only for a producer explicitly enumerating all assignments to that residual with polynomial discovery/reopen. Not necessary for polynomial witness construction or structured residual processing. Distinguish affine rank, free dimension, active normal span rank, selected boundary width/occupied keys, branch rank, actual clock. Reuse Section79 mixed kernel, Section50 counted normal-space boundary owner fb711eb3b29b54c026dce57da681986179366f07, Section51 frontier scaling 5101e1b587a26ff705b25b193d7306454b17e, earlier adaptive/normal/Rado/FRACDASH crosswalk; no exhaustive master history audit. #1548/#1549/#1291 heads refreshed. Exact current mixed kernel extends original basis with sparse normal reduction and rank telemetry, no changed solve decisions intended. For a consistent extracted affine chart, reduce each forbidden clause's literal-falsification equations against echelon pivot rows, accumulating affine RHS. Free normal bits retained exactly; impossible flats disappear, whole chart forbidden certifies EMPTY_FLAT, remaining independent residual normals span an active observation space. Active rank is a sufficient linear observation dimension, not minimum nonlinear dimension or proof of irreducibility. Free directions in its annihilator cannot affect any remaining clause. All original CNF clauses retained by solver and verifier. Sparse reduction iterates highest remaining normal bit and removes a free bit or eliminates pivot; explicit discovery/work cap. Initial dense pivot scan refused on larger control; sparse scan passes chart budget. No free rank or oracle. Branch instrumentation rootRank, preSplitRank, firstSplitFree, maxBranchRank tracks actual selected path; max branch rank not global contraction. Inconsistent chart dimension undefined.

## B. Executed census
scripts/check_pnp_section80_residual_census_20261201.js blob dc31b41847ff50b7560ae89e87b64f594d9f56ca, exact updated kernel f587af48438b1f3f0219ea4e06254fbe4fc08621. Independent held-out JS seed 800369, not identical Python Section51 RNG. 48 random 3SAT (8 per n 12,20,32,48,72,96, four planted/four unplanted), plus 48 paired hidden-XOR sources; each extra row involves one distinct variable in second half and two distinct first-half variables; independent rank n/2, sparse triangular not uniformly random dense affine subspace. Plant-consistent RHS for planted, independent otherwise. 5 Section79 consistent controls, 6 small Tseitin ring+matching instances with exact finite edge expansion and separate three-variable nonlinear gadget (not asymptotic expander theorem), 7 original mixed kernel factoring-derived fixtures, 4 independent-triples controls. Total 118. Chart cap40M, solver cap2M, separate diagnostic and solve work recorded, no wall-clock comparison. Original witness check and independent original contradiction replay for every completed arm; UNKNOWN for cap. All chart diagnostics completed. Inconsistent Tseitin rows EMPTY_AFFINE; no hidden-XOR chart failure in final receipt. Census summary:
```json
{
  "random3_12": {
    "count": 8,
    "decided": 8,
    "active": [
      12,
      12,
      12,
      12,
      12,
      12,
      12,
      12
    ],
    "free": [
      12,
      12,
      12,
      12,
      12,
      12,
      12,
      12
    ],
    "chartUnknown": 0
  },
  "random3_plus_hidden_xor_12": {
    "count": 8,
    "decided": 8,
    "active": [
      6,
      6,
      6,
      6,
      6,
      6,
      6,
      6
    ],
    "free": [
      6,
      6,
      6,
      6,
      6,
      6,
      6,
      6
    ],
    "chartUnknown": 0
  },
  "random3_20": {
    "count": 8,
    "decided": 8,
    "active": [
      20,
      20,
      20,
      20,
      20,
      20,
      20,
      20
    ],
    "free": [
      20,
      20,
      20,
      20,
      20,
      20,
      20,
      20
    ],
    "chartUnknown": 0
  },
  "random3_plus_hidden_xor_20": {
    "count": 8,
    "decided": 8,
    "active": [
      10,
      10,
      10,
      10,
      10,
      10,
      10,
      10
    ],
    "free": [
      10,
      10,
      10,
      10,
      10,
      10,
      10,
      10
    ],
    "chartUnknown": 0
  },
  "random3_32": {
    "count": 8,
    "decided": 5,
    "active": [
      32,
      32,
      32,
      32,
      32,
      32,
      32,
      32
    ],
    "free": [
      32,
      32,
      32,
      32,
      32,
      32,
      32,
      32
    ],
    "chartUnknown": 0
  },
  "random3_plus_hidden_xor_32": {
    "count": 8,
    "decided": 7,
    "active": [
      16,
      16,
      16,
      16,
      16,
      16,
      16,
      16
    ],
    "free": [
      16,
      16,
      16,
      16,
      16,
      16,
      16,
      16
    ],
    "chartUnknown": 0
  },
  "random3_48": {
    "count": 8,
    "decided": 0,
    "active": [
      48,
      48,
      48,
      48,
      48,
      48,
      48,
      48
    ],
    "free": [
      48,
      48,
      48,
      48,
      48,
      48,
      48,
      48
    ],
    "chartUnknown": 0
  },
  "random3_plus_hidden_xor_48": {
    "count": 8,
    "decided": 0,
    "active": [
      24,
      24,
      24,
      24,
      24,
      24,
      24,
      24
    ],
    "free": [
      24,
      24,
      24,
      24,
      24,
      24,
      24,
      24
    ],
    "chartUnknown": 0
  },
  "random3_72": {
    "count": 8,
    "decided": 0,
    "active": [
      72,
      72,
      72,
      72,
      72,
      72,
      72,
      72
    ],
    "free": [
      72,
      72,
      72,
      72,
      72,
      72,
      72,
      72
    ],
    "chartUnknown": 0
  },
  "random3_plus_hidden_xor_72": {
    "count": 8,
    "decided": 0,
    "active": [
      36,
      36,
      36,
      36,
      36,
      36,
      36,
      36
    ],
    "free": [
      36,
      36,
      36,
      36,
      36,
      36,
      36,
      36
    ],
    "chartUnknown": 0
  },
  "random3_96": {
    "count": 8,
    "decided": 0,
    "active": [
      96,
      96,
      96,
      96,
      96,
      96,
      96,
      96
    ],
    "free": [
      96,
      96,
      96,
      96,
      96,
      96,
      96,
      96
    ],
    "chartUnknown": 0
  },
  "random3_plus_hidden_xor_96": {
    "count": 8,
    "decided": 0,
    "active": [
      48,
      48,
      48,
      48,
      48,
      48,
      48,
      48
    ],
    "free": [
      48,
      48,
      48,
      48,
      48,
      48,
      48,
      48
    ],
    "chartUnknown": 0
  },
  "section79_7": {
    "count": 1,
    "decided": 1,
    "active": [
      3
    ],
    "free": [
      3
    ],
    "chartUnknown": 0
  },
  "section79_11": {
    "count": 1,
    "decided": 1,
    "active": [
      3
    ],
    "free": [
      3
    ],
    "chartUnknown": 0
  },
  "section79_19": {
    "count": 1,
    "decided": 1,
    "active": [
      3
    ],
    "free": [
      3
    ],
    "chartUnknown": 0
  },
  "section79_35": {
    "count": 1,
    "decided": 1,
    "active": [
      3
    ],
    "free": [
      3
    ],
    "chartUnknown": 0
  },
  "section79_67": {
    "count": 1,
    "decided": 0,
    "active": [
      3
    ],
    "free": [
      3
    ],
    "chartUnknown": 0
  },
  "tseitin_gadget_15": {
    "count": 2,
    "decided": 2,
    "active": [
      3
    ],
    "free": [
      8
    ],
    "chartUnknown": 0
  },
  "tseitin_gadget_21": {
    "count": 2,
    "decided": 2,
    "active": [
      3
    ],
    "free": [
      10
    ],
    "chartUnknown": 0
  },
  "tseitin_gadget_27": {
    "count": 2,
    "decided": 2,
    "active": [
      3
    ],
    "free": [
      12
    ],
    "chartUnknown": 0
  },
  "factoring_106": {
    "count": 3,
    "decided": 0,
    "active": [
      60,
      60,
      60
    ],
    "free": [
      60,
      60,
      60
    ],
    "chartUnknown": 0
  },
  "factoring_185": {
    "count": 2,
    "decided": 0,
    "active": [
      108,
      108
    ],
    "free": [
      108,
      108
    ],
    "chartUnknown": 0
  },
  "factoring_286": {
    "count": 2,
    "decided": 0,
    "active": [
      170,
      170
    ],
    "free": [
      170,
      170
    ],
    "chartUnknown": 0
  },
  "independent_triples_12": {
    "count": 1,
    "decided": 1,
    "active": [
      12
    ],
    "free": [
      12
    ],
    "chartUnknown": 0
  },
  "independent_triples_30": {
    "count": 1,
    "decided": 1,
    "active": [
      30
    ],
    "free": [
      30
    ],
    "chartUnknown": 0
  },
  "independent_triples_96": {
    "count": 1,
    "decided": 1,
    "active": [
      96
    ],
    "free": [
      96
    ],
    "chartUnknown": 0
  },
  "independent_triples_192": {
    "count": 1,
    "decided": 1,
    "active": [
      192
    ],
    "free": [
      192
    ],
    "chartUnknown": 0
  }
}
```
The independent-triple family has active rank n yet actual mixed producer returns verified witness with zero splits, including n192 at155079 work. Large active rank alone not a lower bound on any solver. Tautology and unused-variable semantics retained. Factoring 7/7 UNKNOWN at cap; no factor witness supplied to producer. Section79 largest chart n67 active3, solver UNKNOWN at 2M cap (previous Section79 completed at80M). No assertion that these are final residuals after every possible portfolio contraction. All receipt rows retain individual source family, seed trial, chart work, solver work, status and stats. Receipt scripts/receipts/pnp_section80_residual_census_20261201.json blob 5bc90ce3ce05dd2707804cb4969ed6e57eb4b265.

## C. MCSP restricted realization: full finite graph proof
Let D be a deterministic two-letter graph on K states and a length N word connect start to target. For N<K store word. Otherwise among first K+1 vertices find repetition at i<j<=K, cycle v length l=j-i. Construct shortest prefix from start to repeated state with length congruent i modulo l in product graph Q x Z/l. Original prefix proves existence; shortest simple path has <=K*l-1 edges, no longer than original. Similarly shortest suffix to target with length congruent N-j modulo l, no longer than original. Remaining length N-|u|-|w| positive multiple of l (>=l); m repetitions of v fill exact length. Terminal replay immediate; stored words total <=2K*l+l<=2K^2+K. For N=2^n compile original address i to bit: equality lookup for nonperiodic prefix and suffix; middle interval test, one-hot remainder recurrence r->(2r+bit) mod l scanning MSB, select phase shifted by prefix length. Explicit AND/OR/NOT compiler with free inputs/constants, valid B2, O(n*(|u|+|v|+|w|+1)) gates. Repetition count encoded by interval endpoints. No claim uniform poly(log N) discovery: actual finite DP O(NK) predecessor entries and product BFS. Nonuniform existence is enough for hitting. A correct MCSP decider accepting all circuits <=s cannot reject any same-length input if its bounded-window rejecting terminal is realized by circuit <=s. With K<=N^(mu/2-delta) and n=log N, gate bound fits s=floor(N^mu) eventually. Stronger than exponential-in-K subset period bound in Section73, still very restricted; do not infer unrestricted magnification or generic PRG.

## D. Actual original one-way tape window
Reuse Section65 script check_pnp_actual_tape_hyperfabric_20261130.js blob e535b91b3ea969b25f48cfe150ac42138816199c. Finite control Q, window S work cells of alphabet3, head position and all cell symbols retained. Normalize nonreading transitions until input request or halt; repeated configuration in nonreading segment -> sink (no terminal); window exit -> sink. Read bit moves into next macro configuration; early accept/reject absorbing. At end of N bits, repeatedly supply marker 2 when requested and no-read steps as original model; closure to terminal or sink. K<=Q*S*3^S+3. Any original rejecting run wholly inside window induces macro path ending in rejection (even if early halt). A same-terminal representative reopens an original rejecting run inside window. This does not preserve time: sufficient condition ordinary global time cap on ALL inputs (as required for correct decider); otherwise no claim of same-clock replay. Each segment between consumed bits, plus initial and end, lasts at most O(Q*S*3^S) steps if it terminates; can separately bound representative time by O((N+1)Q*S*3^S), not general T=N^1.01. In normalized model endmarker stays at N, input p not additional factor in macro config. Explicit bound applies to finite Q and S window; one arbitrary rejecting run inside window suffices for a hit, not all paths bounded. Original tape JS interpreter uses 32-bit input bit operations; actual replay tested N<=8 only; larger graph word test uses explicit bit array. Source-written Lean receiver cycleWord_length/replay, periodicPath_length/replay in existing PNPTapeBlockSignedSpliceExact at d484e907b32fa36ed84915dbcb3ebda76a61a3de. Full finite graph existence/shortest path proof here, not native theorem. No axioms introduced.

## E. Executed finite graph and actual replay
scripts/check_pnp_section80_bounded_machine_20261201.js blob 3b36b7ad51d085d590be48a91b997785f2ad7edc, receipt scripts/receipts/pnp_section80_bounded_machine_20261201.json blob 56d3f1a532a3eff50e59eae0f7e445840edbe01b. 64 finite graphs including exhaustive two-state transitions, lengths 1..128 powers2, 22 finite-window machine fixtures including nonreading loop/exit/early halt/endmarker. 2064 target checks; 1389 compressed representatives; 40543 explicit address-gate evaluations; peak stored16 and gates210 on finite campaign; 6116 original tape runs, 2726 rejecting original runs, 1309 sinks; 76 same-terminal low-description rejecting representatives independently replayed original. Exact full fetched sources executed in connector JavaScript runtime, not local Node or full repository checkout. Logical work counts only, no physical timeout campaign or native kernel acceptance. No CI or external submission. No universal machine time claim.

## F. Next whole endpoint work
Direct lane: integrate exact chart active rank as a diagnostic (not mandatory threshold) with actual Rado deficient-core, adaptive masks, grouped quotient floors, conditional autarky, FRACDASH and shared budget; choose chart by actual paid resource and preserve alternative witness bypass. Use existing Section51 original cohort and new held-out pair, factoring and certified expander construction separately; full portfolio and CDCL matched wall-time acceptance not yet run. Need cheap universal certified continuation/alternate witness; negative local chart data no general lower bound. MCSP independent: bounded-window realization now constructive; extend to machines with few crossings/live configurations using original ownership, seek actual terminal-relevant compression beyond square-root label ceiling with clock preserved, or high accepted splice. Can't count bounded configuration alone as general advance. S1/R1 actual arbitrary resource charge and clocked same-object diagonal remain independent; no Anthropic arithmetic-to-Boolean promotion. Existing native gate already includes fixed source gain, conditional autarky; tape signed splice added if missing. All thirteen contracts OPEN. Classical graph pumping/residue product, Gaussian elimination, SAT and PEqualNP/CHMY prior art; preserve original DASHI and JMD distinct attribution. No ESD changes.
