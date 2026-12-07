# P0 — original T5 + antipodal five / E8 bracket (2026-12-07)

DASHI / Johl Brown. Reuse existing standard E8 lattice/tetracode construction; no claim of novelty for E8, the tetracode, or the classical simply-laced lattice cocycle. Existing DASHI chart donors: T5E8RelativeComplementCandidateExact, Griess1990OriginalKernel5M81243240ChartExact, BalancedTernaryAntipodalOrbitExact, TetracodeE8ExplicitMapExact, T5E8ProjectiveGeometryBoundaryExact. Preserve Robert Griess's M81 source attribution and the distinction from this selected chart.

## Executed finite layer

`node scripts/check_t5_antipodal5_e8_chevalley.cjs` consumes the existing Python tetracode matrix and generators rather than duplicating them. The same audit function was executed in the chat's JS runtime on the pinned donor (master 93c2af06); Node replay and Agda/Lean kernel checks are not claimed. The candidate coordinate solver is floating arithmetic but every resulting integer coordinate is reconstructed against the exact doubled-coordinate matrix before use. All bracket and Jacobi evaluations use bounded exact integers; coefficients represent three times the unscaled bracket.

- 240 distinct relative labels map onto all 240 standard doubled E8 roots; 240 antipodes commute.
- 13,440 ordered root-sum pairs preserve the C3² grade; 120 opposite pairs land in Cartan.
- The 8 nonzero grades each contain 27 root directions. Zero grade contains 24 roots + 8 Cartan directions.
- 2,511,496 distinct ordered-by-index basis triples tested; 249,776 have at least one nonzero nested term; all Jacobi sums vanish.
- Three diagonal labels select three of the eight Cartan basis directions. Four noncentral antipodal classes choose the second direction of each A2 block; the centre chooses the remaining first direction. This is a selected basis completion, not canonical or native equivariance.

## Source-written formal layer

T5Antipodal5E8BracketTransportExact gives dimension equalities and conditional alternating/skew/Jacobi transport across an explicit section/retraction. It does NOT provide an inhabitant of the concrete linear chart or an Agda certificate of the executable Jacobi table. Source not typechecked.

## Remaining terminal gates, ordered by dependency

P0.1 Reuse native Kernel5 / diagonal membership, SSP two-trit quotient, and E8 generated root owner. Construct dependent basis sum (relative labels plus diagonal plus Q5), explicit to/from maps for zero and nonzero grades, and both inverse proofs. Use the actual Eisenstein matrix and exact divisibility; avoid a fresh Fin248 proxy unless it is proved equivalent to the original labels.

P0.2 Formalize the E8 root-lattice coordinate cocycle (integral simple-root coordinates, bimultiplicativity, diagonal and opposite signs); establish sparse Chevalley bracket and normalization on the concrete 248-dimensional free module. Prove root-sum closure and graded bracket, bilinearity and Jacobi, using the classical lattice construction or independently checked finite basis certificates. Instantiate the transport theorem. Verify the selected Cartan basis spans and explicitly preserve rational scalar extension. Verify A2^4 zero-grade Lie structure and all eight mixed representations.

P0.3 Distinguish the transported bracket from existing native products and actions. Original P3^5/C3^5 adjacency and simple circulant form no-go remain; Griess order-13 actor cannot be carried faithfully to the E8 Weyl group on the same roots. No assertion of native additive, nonassociative, C5, or Weyl equivalence. Test actual native C3 characters as grade actions (over a field with primitive cube root), preserving phase/sign and commuting-square/cube coherence. Find maximal common subgroup by explicit permutations and generator intertwining, not by equal counts.

P0.4 Integrate only proof-bearing conclusions into TOE/teleodynamics; keep physical, consciousness, and learning claims out until separate measured consumers. Replay Node locally, then typecheck Agda/Lean exact heads. No CI or GPU needed. The external classical E8 identification and all internal transport assumptions must remain separately named.

## Important distinction

The 248 basis labels support a transported bracket; the 243 labels themselves are not a 243-dimensional Lie subalgebra by default. The antipodal-five completion is basis/grade geometry, not yet a universal characterization of five distinguished Cartan vectors.
