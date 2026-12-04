# Paper 11 — Global Compatibility, Constructive Recovery and Computational Resource Bounds

**Subtitle:** A geometric investigation of P versus NP  
**Author:** Johl Brown (research direction; agent-assisted manuscript assembly, attribution below)  
**Date:** 4 December 2026 — first integrated working manuscript  
**Status:** Independent complexity-theory research draft, not a solution of P versus NP, not submitted or peer reviewed. Native source-writing, finite execution and kernel acceptance are separate.  
**Suggested classification:** cs.CC; secondary cs.LO, cs.SC.  
**Proof owners:** Agda [#1548](https://github.com/chboishabba/dashi_agda/pull/1548) at dc71b2203cf0413f2510e97f069182bfab37f82d; Lean [#119](https://github.com/chboishabba/dashi_lean4/pull/119) at d7852d78ad9dfa847310a0b4778855a03abd193d.  
**Controlling research ledger:** [Terminal C/H/S, sections 1–39](../../roadmaps/PNPTerminalThreeLeavesConsumerExact20261203.md).

## Abstract

We study the resource cost of obtaining globally compatible finite witnesses, distinguishing their representation, acquisition, verification and reconstruction. On original Boolean satisfiability sources, exact signed and affine fibres, finite constraint projection and reverse reconstruction yield constructive recovery procedures. A selector reduction and majority substitution show that arbitrary satisfiability persists even with a known single violated clause and a full-dimensional satisfying-set affine hull. For the complete minimum circuit size problem, an exact bounded-circuit prefix recurrence permits global synthesis by eliminating symbolic disagreement addresses; a small-circuit family exhibits a worst-case linear-in-table refinement sequence for unrestricted counterexample-guided candidate choice. Neither explicit projection growth nor candidate-specific refinement supplies an algorithm-independent time lower bound. We formulate competing uniform recovery and inhabited-miss statements and a sufficient near-linear one-work-tape MCSP hitting route to separation, calibrated to published hardness magnification. We connect existing path-indexed resource accounting and recoverable quotient constructions to actual coded execution. Exact finite reference campaigns and source-written native proofs are distinguished from universal resource claims. The decisive unresolved problem is affordable global acquisition or an unconditional obstruction to it. No P=NP or P≠NP result is asserted.

## 1. Original problem and the controlling statements

Let F be a finite ordered CNF, with explicit variable inventory of size n, and V(F,w) the original polynomial-time Boolean assignment verifier. Write Sat(F) iff there exists a witness w with V(F,w)=1. Use an ordinary deterministic finite program with a fixed binary input encoding. The standard classes P and NP are defined by polynomial-time deterministic decision and polynomially bounded certificates with polynomial-time verification, respectively. Cook–Levin gives the standard completeness of SAT; all results below use conventional finite-bit models, not a physical or quantum hypothesis.

The executable Agda source uses the canonical Cook binary formula codec; the Lean ordered-CNF reference uses the grade n+sum_c(1+|c|). These are not literally identical ABIs. Polynomial translation is valid for explicit inventories and conventional encodings, but the native source/encoding cost transport is an explicit obligation. In particular the grade must not treat a huge binary maximum variable ID as an explicitly listed inventory.

For a fixed code e, coefficient c and degree d, let T(F)=c(1+|F|)^d. Let B_e(F) be the bit obtained by independently checking the output of the actual run up to T(F). Timeout, invalid output and malformed output have B_e(F)=0, not a proof of unsatisfiability. Soundness is B_e(F)=1 implies Sat(F).

The controlling statements are:

* C (constructive recovery): there exist one fixed e,c,d such that for every inhabited F, B_e(F)=1.
* TailC: the same property restricted to all inputs of grade at least one fixed L.
* S (unrestricted separation): for every fixed e,c,d,L there exists an inhabited literal original F with |F|>=L and B_e(F)=0.
* H is defined on complete truth tables in §7.

Proposition 1. S refutes C. Classically S is equivalent to not TailC, by quantifier negation. If the actual code family admits finite patching, TailC implies C: the bounded-grade original words are finite, so append their exceptional verified outputs to a fixed code. This is a finite program and a constant overhead in the asymptotic polynomial bound, after proving its parsing and execution. Consequently C iff not S under that model closure.

Proof. Apply S to the particular code, polynomial and any cutoff supplied by C. The classical dual follows by expanding TailC. The finite patch construction is on original syntax, not a presumed canonical normal form. Conversely C trivially implies TailC. A finite patch exists mathematically in an ordinary programming model; its native same-code constructor and runtime are not yet accepted in the repository.

With an ordinary complete cost model, C implies SAT in P by bounded execution plus polynomial verification, and SAT in P implies C by standard self-reduction: successively test one polarity of each variable under the already chosen prefix, retain an inhabited branch, and output the completed assignment. This uses at most n+1 polynomial calls on polynomial-sized original restrictions. Compiling this strategy into the exact repository code ABI remains distinct from its textbook proof. Thus the competing C/S outcomes are intended to meet the ordinary P versus NP question, not redefine it.

Source: [Agda actual coded recovery](https://github.com/chboishabba/dashi_agda/blob/dc71b2203cf0413f2510e97f069182bfab37f82d/DASHI/Mathematics/Complexity/PNPTerminalCodedRecoveryExact.agda), [Lean terminal leaves](https://github.com/chboishabba/dashi_lean4/blob/d7852d78ad9dfa847310a0b4778855a03abd193d/Welds/PNPTerminalConsumerLeavesExact.lean).

## 2. Source-preserving reductions and actual cost

The Cook–Levin and Karp reduction network supplies classical completeness, not a separation. Our formal work uses original ordered words and witness maps, including repeated labels and invalid-input cases. Existing literal finite-tape execution, canonical source start, finite code syntax and exact quiescent-run receipts give the required starting model. A source-level macro transition is not a unit bit operation.

The Karp-21 N21 verifier serves as a concrete resource-audit example, not as a premise for SAT hardness. For a positive gamma payload length k the literal token length is l=2k+1 and the constructed positive parser costs 2k+2<=2l transitions. Summing token-stage work over a stream does not include work-tape resets, copying, graph history, ledger operations or threshold comparison. Its existing [F3/F4 physical compilation contract](../../roadmaps/Karp21N21PhysicalF3F4CompileWeld20261114.md) distinguishes physical parsing, same-original simulation and whole-heap/time bounds. The repository source does not yet establish all of those for the complete N21 machine. This is exactly the distinction required when counting C or H.

The [original source-attribution policy](../../SourceAttributionPolicy.md) governs the distinction between JMD source constructions, DASHI extensions, Brown's research direction and agent-assisted integration. Classical SAT and machine-theoretic results are attributed to the literature, not to this programme.

## 3. Signed carriers and consumer-relative recovery

A Boolean source can be viewed as a finite intersection of allowed local relations, or equivalently the complement of its forbidden clause flats. Signed ternary support charts distinguish absent, positive and negative components; a support projection alone loses orientation. For the balanced-trit carrier, the fibre over a support of size k has 2^k elements, giving 3^n=sum_k binom(n,k)2^k. This elementary identity describes a representation, not an algorithm. The original source and the witness pullback must remain fixed through any chart change.

An affine subsystem over F2 admits Gaussian elimination and constructive back-substitution. For an arbitrary nonempty local allowed relation A, its affine hull a+span(A-a) contains every allowed point; intersecting such affine consequences globally is sound. The residual nonlinear constraints must still be evaluated on the free coordinates. A full affine hull does not imply that every point is allowed.

Let q:X→Q be a retained view and t:X→Y an exact consumer. A factor t=g∘q exists set-theoretically on im(q) exactly when q(x)=q(y) implies t(x)=t(y). The proof defines g on each image fibre, using the equality condition for well-definedness; the reverse is immediate. No computable or polynomial g follows merely from this condition. For the verified success bit B_e itself, soundness and a fixed unsatisfiable anchor show that a satisfying miss collides with an unsatisfiable source at bit 0 while the true SAT bits differ. Completeness of B_e is therefore equivalent to consumer sufficiency for SAT on that particular oriented bit. It does not follow for arbitrary richer views and says nothing about the cost of obtaining a sufficient view.

Existing owners: [ConsumerDescentMinimalObserverExact](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Core/ConsumerDescentMinimalObserverExact.agda), [EfficientRecoverableQuotientExact](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Core/EfficientRecoverableQuotientExact.agda). The latter separates quotient, receipt-construction, receipt-length and reopening bounds. Its WitnessRecoverableQuotient record requires verified reopening for every input of its instance type; for SAT it cannot be instantiated on arbitrary unsatisfiable formulas with that requirement. An inhabited-domain version cannot obtain the hidden witness as a free input. Use the original bounded optional output and independent verifier instead.

## 4. One-defect full-hull reverse test

Proposition 2 (activation reduction). Given any CNF F(x), let G(x,z)=z AND all clauses (not z OR c(x)). For every x, the state (x,0) violates exactly one clause occurrence. Its violation count is

    E_G(x,z) = 1[z=0] + 1[z=1] E_F(x).

A strict decrease from this state has zero defects, hence gives a satisfying original x. Conversely any satisfying x extends with z=1. The construction has polynomial size. Thus an affordable strict-debt repair algorithm on every inhabited source of this form would already solve arbitrary SAT search. This is a reduction, not a time lower bound.

Proposition 3 (simultaneous full hull). For original 3-CNF, replace each variable by the majority of three fresh coordinates. Every signed majority literal is a conjunction of three two-literal clauses, so distribute each original width-three disjunction to at most 27 width-six clauses; repeat a short clause's last literal if needed. Empty clauses are directly unsatisfiable. The majority pullback is pointwise exact. For any satisfying original word, its uniform triple lift and every single-coordinate neighbour satisfy the lifted source. The differences span the full lifted F2 space.

Now replace the activation selector in Proposition 2 by another majority triple. Write its positive pairs as P={(a,b),(a,c),(b,c)}. Add the three positive pair clauses, and for every lifted payload clause d and pair p add (not p_1 OR not p_2 OR d). This is exactly Maj(a,b,c) AND (not Maj(a,b,c) OR lifted-F). Choose the payload all zero and a selector with exactly one bit equal to 1. Every guarded clause holds and precisely one positive pair fails. An original witness lifts with selector 111, whose entire one-coordinate neighbourhood remains satisfying. Thus the new source on 3n+3 variables, with at most 3+81m clauses of width at most eight, simultaneously has a known one-defect seed and, when inhabited, full satisfying-set affine hull.

Consequences: neither low integral residual, unrestricted-radius move existence, nor global affine rank alone pays the cost of acquiring a strictly improving move. A different costed potential or global solver is not ruled out. Source-written native activation reduction and executable majority extension: [terminal leaves Lean](https://github.com/chboishabba/dashi_lean4/blob/d7852d78ad9dfa847310a0b4778855a03abd193d/Welds/PNPTerminalConsumerLeavesExact.lean), [full-hull reference](../../../scripts/check_pnp_terminal_full_hull.js). Full-hull native proof still pending.

## 5. Exact global compatibility and constructive reopening

Proposition 4 (Davis–Putnam elimination). Partition non-tautological clauses at a pivot z as R(x), positive tails P_i(x) and negative tails Q_j(x). Then

    exists z [R AND all_i(z OR P_i) AND all_j(not z OR Q_j)]
      iff R AND all_(i,j)(P_i OR Q_j)
      iff R AND ((all_i P_i) OR (all_j Q_j)).

Proof. A satisfying z=0 forces every P_i, while z=1 forces every Q_j. Conversely if all P_i hold choose z=0; otherwise a failed P_i forces all Q_j under the pairwise condition, so choose z=1. The factorized identity follows from the same argument, including empty tail lists. This is classical existential elimination; its role here is an exact BIDI compatibility/reopening operator.

Repeated projection permits reverse reconstruction, retaining the pivot and its two tail inventories. A verified residual witness extends to the original formula. Exact projected emptiness excludes an original witness. Deleting tautologies and duplicates preserves truth but not original input identity or grade. A budget refusal is UNKNOWN.

The factorized form avoids materializing the p*q resolvents at a single pivot if a circuit consumer can retain it. It does NOT imply that repeated projection has polynomial-size factors: the next pivot can occur on both sides of nonlinear shared expressions, and each cofactor or existential substitution can grow the circuit. Any proposal to keep a succinct expression must charge its subsequent acquisition and reopening. A compact parity chain projected onto n visible bits already gives a CNF-format barrier: a non-tautological implied clause must fix all n bits, since a proper partial assignment extends to either parity. Thus 2^(n-1) full clauses are necessary to express that parity in CNF with no auxiliary variables, whereas one affine equation suffices. Representation switching is necessary for that example, not a universal solution.

The actual mixed source now has complete finite projection and a bounded projection/watched hybrid. Minimum positive-negative incidence product chooses the next pivot. The hybrid stops at a raw-pair ceiling and reserves a share for the remaining exact source; it can return UNKNOWN. The source is [mixed certificate owner](../../../scripts/check_pnp_mixed_source_certificate_20261129.js), and the native proof body is [pivotProjection_exact](https://github.com/chboishabba/dashi_lean4/blob/d7852d78ad9dfa847310a0b4778855a03abd193d/Welds/PNPFrontierResolutionExact.lean). Neither the new factorized observation nor native one-pivot proof has been separately kernel certified. No generic elimination format is made a mandatory terminal.

## 6. C1 — the aggregate acquisition theorem

Paper 0's ordinary scalar comparison gives a precise reusable constraint on any source-conditioned recovery policy. Let L be original bit length. At actual acquisition stages j, let W_j be nonnegative remaining integral potential, and let w_j be the charged work including failed probes, normalization, witness maps and verification. Suppose the policy maintains original witness existence, has a verified exit at W=0, and has a uniform computable initial W_0<=2^b(L) for a polynomial b. If on every nonterminal stage it proves

    W_(j+1) <= (1-1/p(L)) W_j

for a fixed polynomial p>=1, then at most ceil(p(L)(b(L)+1) ln 2)+1 stages suffice. Indeed W_j<=W_0 exp(-j/p); eventually W_j<1 and integrality forces zero. If each complete stage costs <=q(L) for a fixed polynomial q, total cost is polynomial. A more general charge-sensitive condition W_(j+1)<=exp(-w_j/P(L))W_j gives total work O(P(L)(1+log W_0)) provided the final-stage charge is bounded separately and no unpaid or zero-progress acquisition loops occur. This is the finite cumulative budget argument, not a proof of its hypotheses for SAT.

**Charge-sensitive discrete budget (including the final stage).** A useful exact alternative avoids real-valued termination thresholds. Suppose W_j are positive integers until the verified zero exit, every acquisition stage has integer charge w_j>=1, and the complete stage charge satisfies

    w_j * W_j <= P(L) * (W_j - W_(j+1)).

Then the potential decreases strictly and the run terminates. For every stage, including the last,

    w_j <= P(L) * (W_j-W_(j+1))/W_j
        <= P(L) * sum_(r=W_(j+1)+1)^W_j (1/r).

The intervals of integers telescope without overlap, hence the whole acquisition costs at most P(L) H_(W_0) <= P(L)(1+ln W_0). If log W_0 is polynomial in L, this is polynomial. This criterion charges the actual acquisition effort, not just the number of accepted corrections, and pays the last correction as well. It is an elementary consequence of cumulative comparison, not a claim that the existing SAT policy obeys the inequality. The single-debt reduction tests precisely its final-stage premise. A partial stage that refuses or fails must either be counted in the eventual successful stage or explicitly charged to another justified potential; it cannot be erased.

The missing theorem is existence of one actual policy satisfying the above conditions (or another all-in polynomial bound) on ALL inhabited original sources, without hidden witnesses or source-dependent exponents. Use affine exits, exact component separation, signed contractions, collective corrections and nonlinear projection as alternative producers, not as mandatory sequential stages. An initial logarithmic description bound alone is not a bound on the operations required to reduce it. Explicit projection requires charging total literal volume before deduplication, pivot search, retained clauses and reverse receipt storage. A bounded-pair pivot stop controls this part only; the remaining watched residual can still be arbitrary SAT. The one-defect test in §4 makes the last-stage acquisition premise especially clear.

Paper 0 gives the cumulative-budget proof, Paper 9 gives resource accounting and Paper 8 gives consumer-relative sufficiency. None supplies the missing uniform C1 hypothesis.

## 7. H1 — complete-language MCSP and exact prefix recurrence

Let n>=1, N=2^n, s=floor(2^(mu*n)). Define Low(n,s,x) iff an acyclic standard AND/OR/NOT circuit on n input bits, with at most s gates and no free constant wires, computes every bit of the original N-bit table x. Fix canonical address ordering. The original H machine has fixed finite control, one one-way read-only input tape and a two-way read/write work tape. Its clock is floor(c*N^(101/100)). Failure is timeout, rejection of Low, or acceptance of not-Low.

HAt(mu): for every fixed machine M, positive integer coefficient c and length cutoff L, there exists n>=L and a literal original x of length 2^n with Failure.

H: there exists delta>0 such that HAt(mu) holds for every 0<mu<=delta. This neighbourhood is essential to the present calibration: a statement for all positive mu is false since for mu>1 every truth table eventually has a circuit below the threshold by the elementary DNF bound. There is no assumed monotonicity of lower bounds across exact size thresholds.

For a retained legal size-s circuit C that agrees with x on [0,k), define

    MergeFits(C,k,b,D) :=
        legal(D) and size(D)<=s
        and forall i<k, D(i)=C(i)
        and D(k)=b.

Proposition 5. Under the prior-prefix invariant, this is equivalent to D agreeing with x on [0,k+1). A valid merge preserves that invariant; an empty merge implies the whole table is high. At k=N, the invariant is exactly Low. The proof is equality on the two disjoint sets i<k and i=k. This is exact across the full original language, not a planted-family recognizer. Native recurrence and exhaustive reference are in the Lean terminal owner. Exhaustive search is not a polynomial merge.

### 7.1 Sample refinement and its exact scope

CEGIS selects a circuit fitting retained samples, then finds a mismatch in the old prefix via a compact symbolic miter. Each mismatch adds a previously unseen address; exact sample UNSAT proves no merge exists. Refusal is UNKNOWN. At most k mismatches occur.

Proposition 6. Let k=N-1, old C be zero, target be the singleton 1_{i=k}. Its circuit has n-1 AND gates. Each alternative D_j=1_{i=k} OR 1_{i=j}, j<k, uses at most 3n-1 gates. A legal adversarial sample selector can return an alternative at every unsampled j, causing N-1 refinements. Rebuilding explicit samples then has quadratic cumulative sample volume. The same family fits s for every fixed mu>0 at large n. This proves a worst-case permitted strategy trace, NOT a lower bound on the ordinary watched selector, let alone all machines. A singleton patch can immediately solve this example. Section69's older B2 patch is a donor, not an identification of B2 gate cost with the standard basis.

### 7.2 Global acquisition of selectors

Let S be selector bits for the padded legal standard circuit family, a an original address and u gate auxiliaries. Build D(S,a,u) for a<k and disagreement of the candidate with the retained circuit. Using the shared selector IDs, Bad(S)=exists a,u D(S,a,u) is its exact projection. With A(S,v) the incoming bit constraint, the merge existence is

    exists S,v [ A(S,v) AND NOT Bad(S) ].

This is an explicit quantifier-elimination route: eliminate the existential counterexample coordinates before negation. It retains the correct quantifier order and can avoid mandatory one-address-at-a-time refinement. If Bad is represented as a CNF, its negation is the disjunction of falsified clauses, encoded by fresh selector-local certificate bits. An empty Bad conjunction makes all selectors bad, an empty Bad clause makes none bad. Positive global merge output is checked by the original miter; empty decisions rely on exact transformation and residual UNSAT replay. The route may be expensive, and current bounded results show greater logical work on some small controls. No universal improvement is inferred.

Actual [standard selector compiler](../../../scripts/check_pnp_section103_full_circuit_hit_20261202.js), [miter](../../../scripts/check_pnp_section111_compact_miter_20261203.js), [complete prefix runner](../../../scripts/check_pnp_terminal_prefix_merge.js). Native all-selector compiler and quantifier projection proof remain unpaid.

## 8. Actual execution, lower bounds and magnification

A correct ordinary machine must distinguish every low/high pair it accepts or rejects, including adversarial input order and all three failure arms. Exact same-configuration prefix and work-cut splices constrain candidate histories; previous roadmap sections prove finite crossing lemmas and scoped counting controls. However, a collision in a reduced observation does not imply collision of the full machine configuration. A pure read-count or one-cut information lower bound cannot on its own give an unbounded ratio to N^1.01. A known periodic/labelled promise family admits ordinary efficient recognizers; hardness of a restricted representation does not establish complete-language H.

McKay–Murray–Williams and Cheraghchi–Hirahara–Myrisiotis–Yoshida (CHMY) give the relevant external hardness magnification calibration. CHMY's one-work-tape lower bounds at larger thresholds are not a proof at the arbitrarily small threshold needed here. The repository's conditional opposing construction under P=NP uses PH collapse: the compact merge predicate is a polynomially described exists-forall circuit question in n+s, so a fixed polynomial-time decision procedure and bit-by-bit selector recovery exist under that assumption. On the original stream, retain one circuit, archive input if needed to find the length, use local scratch and perform the exact update at each bit. For a fixed total polynomial exponent d, choosing sufficiently small positive rational mu makes N*poly(n+s) fit the near-linear exponent, if the claimed physical implementation and archive movement costs are included in d. The published transfer is a mathematical donor; native same-model, basis, cutoff and arithmetic transport are still unpaid. The conditional algorithm is not forced to use either explicit CNF projection or the adversarial CEGIS trace.

Therefore H plus calibrated transfer implies not C (and classically S after finite patch). To establish H1 requires a failure against every fixed candidate at the calibrated threshold, not an expensive trace of a chosen solver. H2 requires the actual native ordinary-machine and magnification transfer.

## 9. S1 — direct inhabited misses and diagonal limits

The Agda coded search owner enumerates literal canonical words up to a given bound, checks original inhabitation by finite SAT, replays the SAME fixed code at its original clock and verifies the original output. findMissWithin is an exact bounded producer. A successful receipt directly supplies the pointwise S witness; bounded exhaustion supplies no global absence claim. Increasing the bound does not prove totality. S is precisely the universal existence of a successful bound (with lower cutoff retained).

Existing exact quiescent replay proves successes persist under a larger clock and misses transport to smaller clocks for the same code and source. A timeout of a meta-level miss search is not a witness against the source machine. Section35–36's literal own-Cook and nonstuttering full-scan virtual same-budget diagonal attempts are blocked by their actual budget inequalities; they cannot be revived merely by renaming a succinct formula. A genuinely different diagonal requires a proved semantic compression with all-in actual cost and cannot assume its own unknown opposite answer. No universal inhabited miss or H inhabitant is presently supplied.

## 10. Reuse from the manuscript family and all-in resource contract

The following owners are dependencies, not analogical claims or new premises about physics:

| Donor | Actual reusable mathematical part | Boundary |
|---|---|---|
| [Paper 0](https://github.com/chboishabba/dashi_agda/blob/80274fc1e6f6f299fb33a30b2847c5dab7f51dbb/Docs/papers/legacy/Paper0SubmissionDraft.md) | Cumulative additive and exponential comparison | Does not supply SAT gain |
| [Paper 7](https://github.com/chboishabba/dashi_agda/blob/80274fc1e6f6f299fb33a30b2847c5dab7f51dbb/Docs/papers/legacy/Paper7TerminalCompositionDraft.md) | Explicit premise-to-terminal composition | No new computational premise |
| [Paper 8](https://github.com/chboishabba/dashi_agda/blob/80274fc1e6f6f299fb33a30b2847c5dab7f51dbb/Docs/papers/live/Paper8UnificationDraft.md) | Consumer factorization and fixed-operator transport | Arbitrary SAT is not fixed linear evolution |
| [Paper 9 §10](https://github.com/chboishabba/dashi_agda/blob/80274fc1e6f6f299fb33a30b2847c5dab7f51dbb/Docs/papers/drafts/Paper9ExactCMModularJetCertificates.md) | Sum/peak cost, exact receipt construction/reopening, signed factorized execution | Slot count is not bit complexity |
| [Paper 10](https://github.com/chboishabba/dashi_agda/blob/80274fc1e6f6f299fb33a30b2847c5dab7f51dbb/Docs/papers/drafts/Paper10SignedCyclotomicMonsterDraft.md) | Lossless signed fibres, exact chart transport | Finite linear intertwiners do not solve nonlinear compatibility |
| [Hyperfabric universal history](../../roadmaps/HyperfabricUniversalComputationInfiniteHistory20261201.md) | Actual local-step simulation and productive finite observations | Universality does not imply efficiency or divergence decidability |

The actual [FibreProgramComplexityExact](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/ComputerScience/FibreProgramComplexityExact.agda) defines pathTransitionCount, path sum, peak and head-travel consumers, not an existing polynomial bound on arbitrary paths. [EfficientRecoverableQuotientExact](https://github.com/chboishabba/dashi_agda/blob/master/DASHI/Core/EfficientRecoverableQuotientExact.agda) explicitly separates quotient, receipt length, receipt acquisition and reopening. A suitable cost audit for each actual policy run is:

    total work = ingress + all acquisition attempts + all transformations
               + all receipt writes/reads + witness reconstruction
               + independent verification + output/serialization.

Also measure peak live original/working data, scratch, copies, stack, coefficient bit lengths and literal head movement. All integer operations must be charged by operand size. No precomputed chart, unknown witness, SAT oracle, arbitrary precision arithmetic, exponential parallel processors or native proof normalization is a free ordinary-machine primitive. Source/semantic correctness and physical implementation require same-original simulation. For C2 polynomial overhead is sufficient; for H2 near-linear exponent preservation needs the stronger explicit calibration.

## 11. Evidence and reproducibility

The following are reported executed finite controls in pinned source ledger §§36–39, not fresh executions by this editorial revision. No extrapolation to asymptotic bounds.

| Campaign | Reported exact scope |
|---|---|
| Majority lift | 112,320 pointwise checks; 3,484 neighbourhood controls; watched 23/24 verified, 1 UNKNOWN |
| Single-debt full-hull | 112,128 pointwise checks, 1,689 neighbourhoods, 72 known one-defect seeds |
| Global CNF projection | 216 finite sources, 1,057 retained-coordinate checks, 85 WITNESS, 131 EMPTY; 216 hybrid classifications |
| Global symbolic merge | 564 selector-specific projection checks; 80 complete classifications across two modes, 22 LOW, 58 HIGH, no UNKNOWN |
| Adversarial CEGIS | n=2..5, forced 3,7,15,31 refinements, correct original singleton returned |

Run from the proof-owner repository, after checking source revisions, using the existing local Node reference commands:

    node scripts/check_pnp_terminal_full_hull.js
    node scripts/check_pnp_mixed_source_certificate_20261129.js --projection-campaign
    node scripts/check_pnp_terminal_prefix_merge.js --global

Ordinary CEGIS/adversarial campaign is the same prefix script without --global. These are exact finite JS references, not ordinary-tape timing benchmarks. Reproduce locally with the established checkpoint/timeout policy. Agda and Lean source-written proof bodies require their pinned native kernels and axiom/dependency audit; no CI or kernel is invoked by manuscript editing. Negative results involving projected emptiness require faithful projection plus replay, not merely a solver status.

## 12. Remaining theorem inventory and conclusion

| Terminal payment | Exact remaining theorem |
|---|---|
| C1 | One uniform globally acquiring policy on every inhabited original with polynomial all-in work, or direct verified polynomial witness acquisition |
| C2/shared | Actual finite-code compilation, same original encoding/output/verification, polynomial physical cost and finite patch/model closure |
| H1 | Universal actual-machine hitting at calibrated small thresholds, surviving all opposing complete-language strategies |
| H2 | Native ordinary-machine model, basis, clock and published magnification transport |
| S1 | Universal original inhabited misses or calibrated H with S transfer |

C and S are competing outcomes; H is sufficient for separation under its transfer, not a third required simultaneous inhabitant. No fourth research endpoint is introduced. This manuscript contains classical constructions, exact integrations, restricted obstructions and explicit open universal hypotheses. The original P versus NP question remains unresolved. The next proof work must either construct the actual uniform global acquisition bound or derive an algorithm-independent actual computation obstruction. More conditional receivers and finite tests alone cannot close it.

### References and attribution

1. S. A. Cook, The complexity of theorem-proving procedures, STOC 1971, DOI [10.1145/800157.805047](https://doi.org/10.1145/800157.805047).
2. R. M. Karp, Reducibility among combinatorial problems, 1972, DOI [10.1007/978-1-4684-2001-2_9](https://doi.org/10.1007/978-1-4684-2001-2_9). L. A. Levin, Universal sequential search problems, 1973, Math-Net.Ru ppi914.
3. M. Davis and H. Putnam, A computing procedure for quantification theory, JACM 7(3), 1960; N. Eén and A. Biere, Effective preprocessing in SAT through variable and clause elimination, SAT 2005, [author resource](https://cca.informatik.uni-freiburg.de/bounded-variable-elimination/).
4. S. Arora and B. Barak, Computational Complexity: A Modern Approach, 2009, DOI [10.1017/CBO9780511804090](https://doi.org/10.1017/CBO9780511804090).
5. D. McKay, C. Murray and R. Williams, Weak lower bounds on resource-bounded compression imply strong separations of complexity classes, STOC 2019, DOI [10.1145/3313276.3316396](https://doi.org/10.1145/3313276.3316396).
6. M. Cheraghchi, S. Hirahara, D. Myrisiotis and Y. Yoshida, One-tape Turing machine and branching program lower bounds for MCSP, STACS 2021, DOI [10.4230/LIPIcs.STACS.2021.23](https://doi.org/10.4230/LIPIcs.STACS.2021.23); ECCC TR20-103 rev. 1.
7. S. Hirahara, NP-hardness of learning programs and partial MCSP, FOCS 2022, [ECCC TR22-119](https://eccc.weizmann.ac.il/report/2022/119/). Randomized partial-MCSP reductions do not establish deterministic complete-language H.
8. Existing DASHI/JMD proof-source provenance and individual manuscript ledgers, as linked above. Prior art for signed support, observer factorization, variable elimination, CEGIS, classical machine models and affine elimination is retained in their original source owners. Novelty of the combined integration requires independent literature review. No claim that these established mathematical operations originated in DASHI.



## 13. Joint factorized acquisition and actual witness transport — 4 December continuation

Section 41 of the [controlling roadmap](https://github.com/chboishabba/dashi_agda/blob/aad9265a648b6709cb13ab1c7c4266d45d4b31e5/Docs/roadmaps/PNPTerminalThreeLeavesConsumerExact20261203.md) records the new actual implementation and proofs, not a new terminal. Keep the original Sections 1–12 as the first integrated source baseline.

**Exact scope-local projection.** For a conjunction R AND A with R independent of pivot v, existential elimination is exactly R AND (A[v:=0] OR A[v:=1]). The unchanged factors are retained once, the two active cofactor roots are retained for reverse reconstruction, and hash-consing and signed complements avoid unnecessary common-subgraph duplication. An affine basis recovered from the original clauses permits every dependent coordinate to be expressed as a signed parity of free coordinates before nonlinear cofactoring. This is a concrete representation-sensitive acquisition producer, not a universal complexity bound. On fixed free dimension f, full direct enumeration is complete and costs exponential in f; f=O(log L) is a polynomially tractable restriction, not an invariant of all SAT sources.

**Native charge criterion.** [Lean ea8b8db6](https://github.com/chboishabba/dashi_lean4/commit/ea8b8db6927acfc69121ffeb8f32321320ff86ef) writes the actual scoped factor equivalence, functional auxiliary elimination and finite harmonic charged-stage telescope. These proof bodies remain kernel-unverified. A positive acquisition charge w_j with w_j W_j <= P(L)(W_j-W_(j+1)) bounds complete work by P(L) H_(W0), including the terminal correction. This still needs a uniform policy proof on original arbitrary nonlinear sources.

**Stronger full-language opponent.** The original MCSP symbolic gate values are functions of selectors and addresses. Existential projection can eliminate the address choices directly on their definitional gate DAG instead of eliminating all gate auxiliaries in CNF. The actual compiler re-encodes only reachable retained selector gates, uses the incoming-bit constraint and the existing verified watched/projection-hybrid solver. Positive candidates are checked by the original miter. This provides a stronger competing acquisition algorithm for H, not a lower bound or unconditional near-linear algorithm.

| Executed reference controls | Scope |
|---|---|
| Factorized projection | 350 finite sources, 2,411 retained-coordinate comparisons, 233 EMPTY |
| Affine-factor projection | 384 mixed sources, 153 WITNESS, 231 EMPTY; four affine-chain cases up to n=128 |
| One-debt/full-hull combined acquisition | 32 matched sources; 30 WITNESS and 2 EMPTY, no UNKNOWN vs watched's 2 UNKNOWN; 21,629,474 vs 7,421,602 logical work |
| MCSP direct merges | 4,724 selector-specific comparisons; 56 decisions, 38 WITNESS, 18 EMPTY, no UNKNOWN after paid residual fallback |
| Complete MCSP tiny tables | 120 classifications across three modes; all exact; n=2,s=1 matched 3,132,186 vs 161,826 logical work for explicit CNF vs factorized projection |

Logical metering is not physical time; finite fixtures are not universal asymptotics. All 32 combined SAT results used the affine-factor arm. Emptiness replay for factor/affine projection recomputes the transformation, not an independent native proof. Campaigns executed from fetched complete modules, not user's pinned local kernel. Commands: mixed-source script --factor-projection-campaign and --affine-factor-campaign, one-debt script --global-acquisition, prefix runner --factor.

**Actual machine output transport.** Existing StandardBlankTailBisimulationExact and CodedStandardGuardedExecutionCompilerExact already transport exact decision-side runs at equal step count. [Native a8e922be](https://github.com/chboishabba/dashi_agda/commit/a8e922be6df64791a3dca7826d29d99108e2084c) extends the actual search-code ABI: readback until first blank, quiescence, literal output and both directions between canonical and guarded Cook starts at the same clock. This is source-written, not a native kernel receipt; finite patch dispatch, full policy compilation and actual verifier bit costs remain distinct. It is incorrect to list the entire blank-tail bisimulation as missing.

**Claim boundary.** C1 uniform aggregate cost/termination, C2 actual code, H1 algorithm-independent calibrated lower bound, H2 native ordinary magnification and S1 universal inhabited misses remain open. Neither Clay outcome follows. Classical variable elimination, Shannon cofactors, AIG sharing, affine Gaussian elimination and functional Tseitin gate valuations are established prior art. Current literature on beta-acyclic SAT (doi:10.1016/j.tcs.2012.12.039), beta-acyclic counting (doi:10.4230/LIPIcs.STACS.2015.143) and Factoring Learned Clauses (SAT 2026) contextualizes restricted tractability and factoring, not unrestricted P versus NP.


## 14. Cost-normalized frontier admission and complementary source geometry

[Section 42 of the controlling ledger](https://github.com/chboishabba/dashi_agda/blob/8220ab6d1f1b1cbb4da5dc1be3bb553db3d2393a/Docs/roadmaps/PNPTerminalThreeLeavesConsumerExact20261203.md) records actual implementations and the following theorem scopes.

**Admitted acquisition theorem.** For a fixed initial normalized grade L=1+n+V0, let k=floor(log2 L). A pivot whose every non-tautological cross-polarity resolvent equals one of its original signed tails preserves clause volume after deduplication (classical DP-simplicial elimination). Otherwise, when the active remaining scope has at most k coordinates, enumerate at most L local rows, block exactly the rows on which neither polarity is compatible, and retain both original tail lists for constructive reopening. Each admitted stage satisfies V_next<=V+L(k+1), so V_j<=V0+nL(k+1). Candidate tests, failed admission scans, local row evaluation, receipts and reopening have polynomial bounds in the original grade. With W=1+remaining coordinates, each admitted projection pays wW<=Q(L)(n+1)(W-W_next), for a polynomial bound Q on its complete stage charge. A verified terminal exit can charge its polynomial readback with W_next=0. A refused stage with W unchanged must not be counted as a successful contraction. Complete affordable admission or an affordable residual exit on every original inhabited source remains the C1 hypothesis. See Lean 7408acf1 for source-written native subset, row, volume and charge lemmas.

A complete cyclic tournament implication source defeats both admission rules despite being easy: active scope n-1 and incomparable signed tails, all-zero and all-one satisfying. Existing binary SCC geometry supplies the correct bypass, now welded into the same affine-factor implementation. In any satisfying original assignment, mutually reachable literals have equal truth value; complementary mutually reachable literals imply contradiction. Orient SCC pairs to obtain signed affine relations before nonlinear cofactoring. This applies to mixed sources without pretending their entire language is 2-CNF. The tournament and a genuine nonlinear extension now complete at n=17,33,65,129, with rank n-1 and four remaining free coordinates for the mixed case. This is a constructive bypass of a particular admission obstruction, not a universal totality proof.

**Stronger standard-basis H opponent.** Set the incoming point using the exact address minterm I_k: old OR I_k for bit one, old AND NOT I_k for bit zero. At most live-old-size+2n+1 actual standard AND/OR/NOT gates, no free XOR/constant wire. If the original cap fits, prefix agreement is preserved without a sampled disagreement search. Otherwise use the factorized merge/CEGIS fallback. Existing §38 adversarial singleton family has direct patches at all tested n2..10, so the forced refinement sequence is not algorithm-independent.

**Exact calibrated original clocks.** For fixed positive rational mu=a/b and coefficient c, s=floor(2^(a*n/b)) and T=floor(c*2^(101*n/100)) are obtained by integer sandwiches s^b<=2^(a*n)<(s+1)^b and T^100<=c^100*2^(101*n)<(T+1)^100. Fixed powers and binary root search are polynomial bit algorithms in n for fixed parameters; reference charges are not physical machine transitions. Native sandwich transport is source-written on the actual H Failure predicate. Original failure/replay now authenticates exact threshold and clock, rejects stale parameters; finite host guard retained. This does not implement the remaining near-linear ordinary stream/archive magnification compiler.

**Original witness readback bound.** Existing StandardMachineSpanGrowthExact proves that every literal step grows represented span by at most one. Reusing it and the original binary input length theorem gives length(w)<=1+grade(f)+t for execute(p,t,f)=just w. This pays the output-length bound of the physical cost contract, subject to native acceptance; it does not compile independent verification or the whole policy, and does not give universal misses.

| Targeted executed controls | Exact scope |
|---|---|
| No-growth projection | 280 sources, 5622 retained-coordinate comparisons |
| Bounded active scope | 240 sources, 255 retained-coordinate comparisons, 252 scope stages |
| SCC affine weld | 400 sources, 3831 satisfying-word affine consequence checks, 145 EMPTY with replay |
| Standard point setting | 1776 generated controls, 23968 pointwise comparisons; 1767 tight-cap refusals |
| Complete patch-factor MCSP | 40 original tiny tables, 11 LOW, 29 HIGH, 0 UNKNOWN |
| Exact H calibration | 288 independent integer sandwiches; 6 actual failure receipts independently replayed |

Finite source tests, not universal complexity bounds, physical timing or native kernel receipts. All source-written native lemmas require pinned-kernel checks. No C, H or S terminal inhabitant supplied. Classical DP-simplicial elimination: Ordyniak, Paulusma, Szeider, TCS 2013 doi:10.1016/j.tcs.2012.12.039; nest-set width doi:10.1016/j.tcs.2022.12.002; knowledge compilation and quantification arXiv:1807.04263; SAT2026 A Canonical Generalization of OBDD doi:10.4230/LIPIcs.SAT.2026.10. These support the restricted tractability context, not unrestricted P versus NP. Standard SCC, local table blocking, point setting and root extraction remain established prior art.


## 15. Joint source acquisition and the autarky-to-witness boundary

[Section 43 of the controlling roadmap](https://github.com/chboishabba/dashi_agda/blob/09ae491d880aa6cfb7a4a9d996b430c7e0381fe3/Docs/roadmaps/PNPTerminalThreeLeavesConsumerExact20261203.md) develops the actual normalization and quotient acquisition policy, not a further abstract terminal.

**Proposition (fixed-orientation autarky).** For fixed complete assignment p, begin with all used variables D. Whenever a clause has no p-true literal in D, remove its variables from D. Any autarky E contained in D and agreeing with p cannot touch that clause, since it would need a p-true literal in E. Thus each removal preserves all such E. At the fixed point D is itself an autarky, hence the greatest compatible domain. The polynomial elimination procedure has at most n strict deletion rounds. This does not construct a useful orientation for arbitrary sources. The existing native autarky owner now contains source-written forced-prune and union lemmas, not yet kernel accepted. The actual solver composes literal indexed subsumption, prior matching autarky, SCC-oriented autarkies, renamable Horn and the existing residual portfolio, with original witness reopening.

**Proposition (full-hull guarded autarky reduction).** For the majority-lifted source and selector pins of Section 4, add for every payload coordinate x and positive selector pair p the two redundant clauses p OR x and p OR NOT x. A nonempty autarky touching a payload coordinate must satisfy the pair pins within its domain; if it touches only a selector there is already a touched pin. Some selector is assigned true. At least one selector pair has a true assigned member and no false assigned member, as otherwise the other positive pair fails. For every payload clause, its guard on that pair is touched but cannot be satisfied by selector negations, so the autarky itself satisfies the payload clause. Extending the partial payload arbitrarily gives an original witness by the majority pullback. Conversely a full satisfying assignment is an autarky. The added clauses are entailed by existing pins, preserving the full-hull result and original witness language; the earlier one-defect seed count is not preserved. Optional dense redundant guards on every payload pair block the raw frontier admission on sufficiently large instances, but subsumption can remove them. General autarky existence is known NP-complete; the specific combination here demonstrates why this particular full-hull geometry cannot assume affordable nonempty autarky acquisition.

**Verified quotient.** The actual reference discovers a candidate chart of contiguous triples plus a final selector triple from original coordinate indices, verifies the positive pins and checks every local grouped clause fibre for equality on the majority word and independence of live selector orientation. Complete copies of all three negative-pair guards permit one exact factorization before local checks; clauses containing a positive pin or tautology can be erased. Each group of at most three payload triples requires at most 512 original payload words and, without the exact factorization, four live selector orientations. The local blocked quotient rows are therefore computable with polynomial acquisition cost for this explicit chart. Their conjunction is exact on every original assignment satisfying the selector pins. Reopen with uniform triples and verify the literal original source. No satisfying assignment, generator metadata or unchecked inverse is supplied. A nonconstant-fibre mutation is rejected. This does not prove that arbitrary original sources have affordable chart discovery or that the reduced CNF is tractable.

| Executed scope | Result |
|---|---|
| Joint acquisition | 336 exact source classifications, 3584 oriented-subdomain checks |
| Guarded autarky | 4608 complete-word checks, 1344 nonempty autarkies with valid pullback, 228 neighbourhood checks |
| Verified quotient | 36 sources, 168 reduced-word comparisons |
| Six planted dense sources, matched 10M caps | Frontier 3/6, joint 5/6, verified quotient 6/6 witnesses |
| Charged work on those six sources | 31,231,977 / 27,642,901 / 7,275,248 respectively |

The initial unoptimized quotient attempt completed only 3/6 at 46,965,988 work; complete guard-copy factoring recovered all six. All six final quotient exits used the verified chart, reducing 15–21 coordinates to 4–6. These are finite reference controls and logical charges, not actual tape times or a universal theorem. The reduced source can be arbitrary 3-SAT, so the C1 controlling hypothesis remains affordable acquisition on every inhabited nonlinear core. General acquisition of useful autarkies or an unknown orientation cannot be inferred from the scoped pruning proof. The exact transfer to H/S and the original physical compiler obligations are unchanged. See Kullmann (2000), Investigations on autark assignments; Kullmann–Marques-Silva arXiv:1505.02371; Conditional Autarkies SAT2026 doi:10.4230/LIPIcs.SAT.2026.8 for prior art and scope. No Clay terminal inhabitant, no kernel or CI acceptance.


## 16. Direct nonlinear correction and the ordinary machine weld

[Section 44 of the controlling roadmap](https://github.com/chboishabba/dashi_agda/blob/af6fe51085dfeab8ffc30b58a14aef0c8fd15e44/Docs/roadmaps/PNPTerminalThreeLeavesConsumerExact20261203.md) records the following actual source and mathematical obligations.

**Original nonlinear core.** For any assignments x,y and original clause-occurrence defect E, let make count formerly false clauses becoming true, and break count formerly true clauses becoming false. Then E(y)+make=E(x)+break, by partition into the four truth-value pairs. A coordinate flip changes only incident clauses. The source-written Lean proof and executable signedCoreWalk maintain literal true-counts and the unsatisfied inventory, using fixed deterministic restarts and focused escape moves, checking the original formula at successful output. These are classical local-search ideas (Selman, Kautz, Cohen, AAAI 1994, Noise Strategies for Improving Local Search); no novelty of WalkSAT/GSAT or universal hitting claim. The old Section99 random fixture generator ensured every clause contained a positive literal, making all-one a witness; those earlier fixtures measure acquisition inefficiency rather than nonlinear hardness. The new matched planted originals exclude both constant witnesses. At equal 2M logical caps, previous quotient-joint solved16/24, new core-acquire18/24 (three newly recovered, one lost), work18,975,751 vs11,701,783. Independent recount checks97,263 over180 small fixtures. Six planted sources remain UNKNOWN, not empty. A fixed restart and reservation policy has no uniform success proof. The original C1 claim is precisely a uniform polynomial verified witness producer on arbitrary inhabited original SAT; existence of a useful chart does not pay for discovering it.

**Literal finite code and exception patch.** The generic inverse finite table compiler now enumerates all finite state/symbol keys, emits a rule exactly for a defined local transition, proves dispatch uniqueness and pointwise equality with the actual decoded standard control. The actual single-exception patch uses finite check, mismatch rewind, match rewind, writer, and output rewind blocks. On a hit of word length L with fixed output length W, its physical phase count is 2L+2W+4. On a mismatch after i<=L compared bits it returns to the resident initial configuration in 2i+2 steps, up to blank-tail representation. All live resident transitions are preserved; a quiescent old accepting key gets one identity link to the fresh accepting control. Rejecting quiescent keys remain absent. Therefore overhead <=2L+2W+5, and fixed finite compositions preserve ordinary polynomial runtime. Native actual constructors patchOne/patchFinite/patchSmall, resident exact-run transport, and strict finite-word enumeration with original verified compact witness are written. Native scan/rewind/output receipts, finite-list coverage and acceptance still need completion. Independent numeric-layout reference:11,430 comparisons,323 hits,9,176 preserved old halts,1,931 initial timeouts including two legitimate later halts at the widened clock. Widening fuel is not timeout preservation at unchanged residual fuel. Fixed finite exception table acquisition can be exponential in cutoff because it is a fixed program constant, not an input-dependent SAT solver.

**Literal MCSP archive and local scratch.** A one-way input and one two-way work tape with a finite product alphabet suffices to archive an unlabelled truth table and obtain n by repeated live-marker halving on the archive, preserving its bits. One unary marker per successful halving gives n when the input has length N=2^n. A one-sided local work interval stores the current circuit, address and bounded scratch. Read the next archived bit into finite control, execute a fixed local transition program on scratch, then move the entire scratch interval one cell right via right-to-left copy, preserving the underlying archive track. If initialization costs I, each update U(n,s), and width B(n,s), total physical transitions O(N(n+1+U+B)+I). There is no distant archive revisit per update; scratch width must be bounded by the local routine independent of elapsed prefix length. Actual executable finite transition wrapper is committed, and native MCSP.Machine phase/local compiler source written (native numeric encoding by finite index equivalence is noncomputable). Reference sweep reaches N=2048 in170,196 physical steps, max15 nonblank scratch symbols; a fixed small local MCSP table classifies all20 original n=1,2 truth tables at gate cap1, 8 LOW and12 HIGH, independently compared with standard basis inventory. This test does not instantiate a general polynomial local merge routine.

**Mathematical ordinary conditional H transfer.** If P=NP, the compact original standard-basis MergeFits query is in Sigma2^P and therefore P, on a polynomial-length encoding in n+s. Bitwise witness recovery uses polynomially many pinned queries, retaining a valid original circuit or correctly reporting empty. Simulate that fixed polynomial local procedure with bounded one-sided scratch (ordinary polynomial simulation), retaining n,s and prefix index, and apply the preceding literal archive wrapper. The resulting complete-language algorithm has fixed bound c*N*(n+s+1)^d. For any positive delta take an integer b>=100d with 1/b<=delta, threshold s=floor(2^(n/b)). For all sufficiently large n, n+1<=s and s^b<=N. Consequently work^100<=(c*2^d)^100*N^100*s^(100d)<=(c*2^d)^100*N^101. Exact integer clock calibration implies time <=floor((c*2^d)*N^1.01). No assumption of monotonicity of threshold languages. This is the conditional ordinary-machine direction consistent with CHMY STACS2021 Thm1, ECCC TR20-103 rev1 Appendix A, not a new hardness magnification theorem. Native clock-power comparison and phase transition compiler source exist; full native archive invariant, local polynomial realization from the collapse hypothesis, and whole-run cost acceptance remain unpaid. The hypothesis P=NP is not asserted, and no actual general polynomial merge code is obtained from it.

Together with the ordinary bounded-code verifier simulation and the finite exception argument, the mathematical implication is H -> not C -> S classically on the intended original finite model. Native exact transfer and finite exception receipts must still be accepted. Neither H nor S follows merely from this conditional route. Universal C1 or algorithm-independent H1/S1 are the controlling unresolved Clay alternatives. No new terminal flag, native kernel or CI acceptance.


## 17. Comparative philosophical methodology and native trialectic donors

The [source-attributed comparative philosophy synthesis](https://github.com/chboishabba/dashi_agda/blob/3117479cb0c5c979897fd788f436f2b104c0d0c9/Docs/PhilosophyCompletionGluingCrossPollination20261204.md) (PR #1574) integrates the earlier DASHI philosophical genealogy, JMD-sourced Plato bridges, Jain conditional predication, Hegel and Žižek, and native trialectic descent. The historical comparisons motivate, but do not prove, modern complexity results. In particular the actual native same-edge/different-face example demonstrates non-descent for a specified consumer and an exact face-retaining repair; effective descent on compatible structured locals does not pay for finding those locals. Completion before contraction can preserve satisfiability plus recoverable witness rather than all assignments, but only after paying for discovery, validation and original reopening. C and S remain opposed; H is a sufficient route to S under calibrated transfer. The distinction between ontological existence, epistemic verification and operational resource cost is methodological, not a historical P/NP claim. Full source attributions and the seven-mode register codec's non-identity with truth-functional higher-valued logic are retained at the philosophy owner. No new universal proof or kernel acceptance.


## 18. Completion versus explicit projection: exact affine ports and a tight representation obstruction

The [controlling Section 46 roadmap](https://github.com/chboishabba/dashi_agda/blob/be053e91be0dbcdcd0b917b1aee31e43ff4191ec/Docs/roadmaps/PNPTerminalThreeLeavesConsumerExact20261203.md) gives the implementation, exact controls and native source status. This is a concrete use of the comparative philosophy in Section 17, not a historical proof of complexity. The directly related prior art is Dechter, Bucket elimination (1999), DOI 10.1016/S0004-3702(99)00059-4, and Beame–Sun, Extending CDCL to Disjunctions of Parity Equations (SAT 2026), DOI 10.4230/LIPIcs.SAT.2026.5, arXiv:2605.15002v2 revised 21 November 2026. Credit their affine resolution/elimination; DASHI contribution is the integration with original-source affine chart, intrinsic normal components, signed correction, exact reopening and the terminal consumers. No claim of priority over general affine resolution or quadratic feature/Sidon constructions.

**Exact complementary ports.** A forbidden affine flat involving Boolean pivot v is the conjunction of a pivot-free affine support P(x) and v=e_P(x), where e_P is an affine bit. The allowed projection fails precisely if an outside forbidden flat holds or there exist active P,Q whose supports both hold and e_P(x)≠e_Q(x). The third disagreement equation, not merely pairwise support intersection, is necessary. It is itself affine over GF(2). Reverse recovery chooses the opposite of the common supported forbidden bit, or either bit if no port is active. Distinct parallel cosets have exact affine union in characteristic two, by preserving equal RHS rows and combining differing rows with a chosen differing row before dropping that row. The actual implementation canonically reduces the rows, merges parallel cosets, and optionally acquires a shared independent normal-coordinate basis, separates disjoint support components and reopens through the original linear chart. For retained peak P and n coordinates a conservative projection bound O((n+1)^5(P+1)^4) covers paid logical pair generation, canonicalization, temporary-pool cleanup and reopening; no uniform polynomial bound on P or physical cost is assumed.

**Reverse construction (tight output-size obstruction).** For k Boolean variables, define q(x)=(x_i*x_j) for i<j. Use h=k(k−1)/2 and a literal lifted CNF with k+3h variables, 7h+1 clauses: two functional auxiliary bits per pair t_ij=x_i AND x_j and u_ij=z_ij XOR t_ij, then OR of all u. Its literal encoding is O(k² log k). Project the auxiliary coordinates: the allowed relation on (x,z) is z≠q(x); its forbidden set is the quadratic graph G={(x,q(x))}. If two distinct graph points have base values a,b, their XOR reveals d=a XOR b. Choose any i with d_i=1 and orient a_i=0,b_i=1. Every quadratic difference a_i*a_j XOR b_i*b_j is then b_j, including the diagonal recovered from d. Thus the full XOR determines the unordered pair. Four distinct graph points cannot form an affine plane; any affine flat contained in G has at most two points. Any exact union of forbidden affine flats for the projected relation must therefore contain at least 2^(k−1) flats. Equality is possible by pairing graph points into affine lines. This obstruction is superpolynomial in the compact original literal source size and applies to all exact materializations in this retained coordinate representation, not merely one pivot order. The original lifted source is easily satisfiable. Functional auxiliary retention, compact circuits and consumer-specific decision are explicit bypasses, so it is not an arbitrary algorithm lower bound or a Clay proof. Native Lean pair-difference uniqueness and finite-cover counting sources are written; finite affine plane and compiler welds still require native acceptance.

**Executed reference evidence.** 6,300 projection and 6,300 parallel-union comparisons, 1,918 reverse extensions, 600 original small-source classifications across the two flat modes. Quadratic graph: 43,434 unordered-pair signatures, 1,096 complete projected-point comparisons, 1,068 original auxiliary reopenings. On the 24 nonconstant planted nonlinear sources of §16, both full affine-flat modes at 2M each refused every source; bounded non-growth completion plus signed flat walk recovered 14/24 including one previously unresolved source. A fixed three-arm portfolio (old signed/joint, old quotient/joint, new flat walk) at 2M per arm, 6M total, recovered20/24 at28,772,221 aggregate logical work, vs18/24 at11,701,783 and16/24 at18,975,751 for the two old 2M policies. Four planted refusals remain. This is not an equal-total-budget speedup or universal progress. All successful outputs checked against original literals. Empty replay recomputes the deterministic exact algorithm rather than a separately implemented certificate checker.

**Original terminal welds.** Actual finite exception table coverage for every inhabited original below cutoff and the literal quiescent accepting/rejecting links (with identical binary readout) are source-written in PNPTerminalCodedRecoveryExact. Remaining C2: native scan/rewind/writer, finite fold, all-in verifier/policy compilation. Actual affine-flat decision arm connected to existing standard-basis factor selector and independently checked prefix miter; 40 original tables n=1,2,s=0,1:11 LOW,29 HIGH,0 UNKNOWN;10,393,842 charged logical work. This strengthens the H1 opposing algorithm set but does not derive a general near-linear bound. H2 native archive/run and PH-to-local-code physical transfer remain. C1 uniform affordable consumer-sufficient acquisition without mandatory materialization, H1 algorithm-independent calibrated obstruction, and S1 universal inhabited misses or calibrated H remain open. Source-written and targeted JS references executed; no native kernels/CI or universal endpoint inhabitant.
