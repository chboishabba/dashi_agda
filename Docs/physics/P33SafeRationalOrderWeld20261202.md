# P33 safe rational-order weld — 2026-12-02

## P0: unblock the migration check without solving unrelated physics

Baseline: PR #1556 at `7ef3340595` and master have the same P33 norm module blob. PR #1536 still imports the legacy finite L2 owner at `133c2e98ad`. The P33 norm owner needs only scalar square/add positivity, already provided by `NSTriadKNLuoFiniteRationalOrderCore`. Reuse that existing core rather than introducing a proof or axiom duplicate.

- [x] Mark the existing lightweight order core safe; it depends only on standard-library ordered rational arithmetic.
- [x] Wire P33 norm to that core; preserve the quaternion carrier and all theorem signatures.
- [x] Audit the full legacy L2 local dependency cut (finite L2, ordered Euclidean carrier, complex3, integer lattice, signed Galerkin coefficient): no unsafe directives or postulates identified in those source bodies. Add safe annotations, so other safe consumers can continue to reuse their exact existing constructions.
- [x] Repair concrete scalar association and translation direction, use typed ring equalities and the standard-library free-variable solver interface instead of applying solve-forall to individual values.
- [ ] Kernel check the lightweight core, legacy L2 and P33 norm, then the actual affected migration endpoints. A source-written proof is not an executed receipt.
- [ ] If a deeper error appears, repair only the precise safe-cone/typing boundary. Do not weaken safe, introduce postulates, or promote Clay claims.

Library reference: https://agda.github.io/agda-stdlib/master/Data.Rational.Properties.html and https://agda.github.io/agda-stdlib/v2.4/Data.Rational.Tactic.RingSolver.html ; actual host toolchain remains repository-sanctioned. No CI or Agda invoked in this commit. The four restored live historical sources from 7ef3340595 must remain intact.
