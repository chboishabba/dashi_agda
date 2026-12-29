# Final paper slate after the PR and sibling-repository audit

**Audit date:** 2026-12-16  
**Scope:** current Agda and Lean PR bodies, the active Clay dossiers, and the
live sibling repositories under `../`.

This is the editorial answer to “which papers are we actually doing?” A result
is on the active slate only when the audited material contains one coherent
mathematical, physical, computational, or formal-methods contribution with a
recognisable readership. A formal receipt, a source bridge, or a long
integration history is not enough on its own.

## Active papers

These are the papers to develop as concise journal manuscripts.

1. **Periodic Navier–Stokes Signed-Commutator Reduction and Shared Analytic
   Frontier**

   Paper 1. The dashiCFD sparse-vortex and free-surface work is an integration
   and diagnostic lane for this paper, not a second NS paper. The manuscript
   must state the exact periodic result, the signed-commutator reduction, and
   the remaining analytic boundary without presenting the Clay problem as
   solved.

2. **Source-Preserving Dimensional Reduction and Einstein–Israel Geometry**

   Paper 2b. This is the source-preserving dimensional/geometric manuscript;
   the finite GR antecedent remains historical support.

3. **Four-Dimensional Quantum Yang–Mills Existence, Mass Gap and Local Fields
   from the Literal Wilson Family**

   Paper 3. Wilson, Balaban, DHR, Hilbert-space, and Yukawa/CKM material stays
   under this programme only where it supplies a stated theorem or a clearly
   labelled downstream section.

4. **Exact CM Derivative Certificates from Modular Polynomial Slices**

   Paper 9. This is the focused computational-number-theory manuscript. The
   certificate surface must remain separate from any claim that the associated
   arithmetic or physical promotion is complete.

5. **Exact Cyclotomic Intertwiners for Finite Heisenberg Representations**

   Paper 10. The GF(729) recognition, Ogg/SSP15 address, Y443 Coxeter cut,
   Monster/Heisenberg character work, and related 369 material are satellites
   here unless a future audit extracts a genuinely independent theorem.

6. **Global Compatibility, Constructive Recovery and Computational Resource
   Bounds**

   Paper 11. The Gödel codec and global compatibility/resource statements belong
   here only when written as a precise complexity or constructive-recovery
   result; the source codecs themselves are not the paper.

7. **Exact Multirate Energy Accounting and Periodic Contraction in a Restricted
   Waveguide–Memory Model**

   New standalone applied-mathematics/control paper from [Agda PR #1519](https://github.com/chboishabba/dashi_agda/pull/1519). Its
   contribution is the exact finite-dimensional energy ledger, logarithmic
   multirate accumulation, and explicit rational periodic contraction. The
   scope must stay restricted to the stated model; it is not a theorem about a
   smooth rotating machine or a general nonlinear waveguide.

8. **False-Herald Obstructions in a Two-Mode Fermionic Fock Parity Channel**

   New standalone mathematical-physics/formalisation paper from [Lean PR #85](https://github.com/chboishabba/dashi_lean4/pull/85).
   Its contribution is the exact distinction between parity-only acceptance,
   strict no-loss heralding, and single-particle success, including the
   double-loss obstruction. The manuscript must keep the finite four-Majorana
   model distinct from a full physical field theory.

## Conditional additions, not yet counted as active papers

These are worth preserving as possible papers, but they do not yet clear the
evidence gate.

- **Source-Preserving MaleCNS Structure–Function Benchmark with Exact Identity
  Recovery** — dashiBRAIN #7. Needs recoverable source data and transforms,
  fixed train/test splits, null rationale, replication, and literature-level
  benchmark comparison.
- **Geometric Transport Compilation and Observer-Directed Radiance
  Representations** — dashiRTX #6. Needs compiled/native validation, a stated
  algorithmic theorem or benchmark, baseline comparisons, and evidence beyond
  a selected finite control.

The following are retained as research leads, not silently promoted:

- Agda #1478: explicit local Koenigs/tetration construction, pending a genuine
  novelty and prior-art result;
- Agda #1582: Loewner/pleccative transport, pending extraction of one independent
  theorem from the conditional synthesis;
- Agda #1583: exact Sudoku solver, pending a general algorithmic theorem or
  reproducible benchmark;
- dashiBRAIN #3, Kakeya #1485/Lean #106, Lean #83, Lean #86, and the
  dashifine experiments remain formalisation or methods leads until their
  independent result is isolated.

## Dossiers and support, not papers yet

- RH, BSD, and Hodge remain candidate dossiers: their central same-object or
  generality gates are not closed by the audited PRs.
- The 369 Clay variants remain a bounded companion/crosswalk to the relevant
  base papers, not 369 papers.
- Paper 8 (closure grammar), Papers 0 and 2a, and Papers 4–7 remain support or
  historical/conditional formal-methods material unless a separate theorem,
  dataset, or benchmark is extracted. Paper 7 is explicitly internal
  composition/governance material.
- dashiCFD, dashiCORE, dashiQ, dashiTRADE, dashifine, and dashitest do not add
  standalone papers on the present audit. Their useful results feed the owners
  named above or remain implementation/reproducibility support.

## Audit conclusion

The current journal programme is therefore **eight active papers**, with **two
conditional additions**. Everything else has an explicit owner or a reason for
not being counted as a paper. This prevents PR count, Round/R-number count,
formal-file count, and Clay-variant count from inflating the manuscript list.
