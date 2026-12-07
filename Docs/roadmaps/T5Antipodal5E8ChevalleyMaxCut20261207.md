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

## 7 December continuation — common Coxeter projection, signed phase, and quasicrystal receiver

Attribution: the classical E8 lattice, Coxeter spectral theory, Eisenstein construction and lattice cocycle are prior art. Veit Elser and N. J. A. Sloane, *A highly symmetric four-dimensional quasicrystal*, J. Phys. A 20 (1987), DOI 10.1088/0305-4470/20/18/016, own the original E8 quasicrystal construction; Robert V. Moody's model-set survey is already attributed in ConsciousAccessRound4SourceAtlas. Robert Griess owns the original M81 work. DASHI / Johl Brown owns the present source-specific cross-chart weld, signed orientation refinement, exact finite audit and proposed integration, not those external discoveries. Moxness's folding visualizations and QGR's interpretive models retain separate attribution and do not establish physical claims.

Reuse: scripts/exceptional_e8_centralizer_transport.py (literal G,U,R and reflection order), ExceptionalE8Order3SameObjectSymplecticExact, T5E8RelativeComplementCandidateExact, T5E8CyclicActionBridgeExact, Biology/QuasiperiodicInternalSpaceBoundaryExact, Biology/TriadicKernelLiftQuotientExact, Docs/support/reference/ConsciousAccessRound4PadicReasoningField.md. The latter two already own finite internal-window coding, lift/split, and projection collision; do not recreate them.

### Exact signed phase and quotient chart
Let L be the E8 lattice, c its donor Coxeter element, w=c^10 and g=c^6. The map U is the existing F3^4 quotient. B=U g R mod 3 intertwines g on U. The five-trit mean m(x)=2 sum(x_i) mod 3 splits x into (v,m) with v=x-m*1 in the mean-zero subspace. Coordinate rotation r and global sign n preserve that subspace. On nonzero v the action of r and n is free C10. Choose one representative of each of the eight C10 orbits and extend an orientation e(v) in {+1,-1} by e(rv)=e(v), e(-v)=-e(v). Then tau(v,m)=(v,m+e(v)) has order 3 and commutes with both r and n. The *untwisted* diagonal translation t instead satisfies n t n=t^-1 and fails every sign-commutation test on the full 243 carrier. No such nonzero sign-odd orientation exists at v=0: leave the diagonal separate, do not assert global free C3.

The four cyclic translates of the native seed (1,-1,0,0,0) and of the quotient seed (1,0,0,0) under B are bases. Their coefficient chart gives a linear bijection F3^4 -> U intertwining r and g and sign. Choose one root over the quotient of each native C30 orbit representative. Extend by the joint action of tau,r,n and w,g,-I. This constructs both inverse tables, with the actual U square commuting for all 240 labels. Choice of representatives is not canonical and does not establish a native metric or identify this chart with the earlier tetracode bracket chart.

### Exact common irrational projection
A=g+g^-1 is integral and G-self-adjoint. The finite audit checks A^2+A-I=0 and tr(A)=-4. Thus eigenvalues a=(sqrt(5)-1)/2 and b=-(sqrt(5)+1)/2 each have multiplicity four. P+=(A-bI)/sqrt(5), P-=I-P+ are complementary orthogonal projectors. Their kernels have no nonzero rational vector: a rational eigenvector for an irrational eigenvalue contradicts rationality of A. Hence both restrict injectively to L. This is different from the finite render collision: a coarse or finite physical observer may forget internal coordinates even though the exact irrational projection is injective. For the cut-and-project scheme the internal projection is dense: a nontrivial continuous character annihilating its closure would give a nonzero vector in the internal space lying in the dual lattice (rational since G is integral and invertible), impossible by the same irrational eigenspace argument. Choose a compact window with nonempty interior and boundary of measure zero for a regular model set; the literal Elser–Sloane window and full H4 reflection action must still be recovered, not inferred from shell counts.

For a root alpha, <alpha,alpha>=2 and m=<alpha,A alpha> is 0 or -2, 120 each. Hence ||P+ alpha||²=1+(m+1)/sqrt(5) and ||P- alpha||²=1-(m+1)/sqrt(5). The projected root radii have ratio phi=(1+sqrt(5))/2. This proves two golden-related shells in this chart, not by itself the entire H4 recognition.

### Refinement commutes with inflation
D=I-w satisfies D²=-3w; F=I+A=A^-1 is an integral lattice automorphism with eigenvalues phi and -1/phi. D and F commute, since all are polynomials in c, and both commute with P+ and P-. F preserves every D^n L and descends to the quotient tower. The identity D²=-3w gives D^(2k)L=3^k L, so |L/D^n L|=81^n, and the D-adic and 3-adic filtrations are cofinal. On either Euclidean summand D*D=3I: D is a sqrt(3) similarity, while F expands one space and contracts its conjugate. The resulting commuting square/cube acts on a single parent lattice. A fixed acceptance window need not be invariant: transform the internal window along with the lattice operation and retain boundary membership.

### New exact computation
scripts/check_e8_coxeter_golden_phase_weld.cjs consumes the existing Python matrix donor rather than a fresh E8 definition. Executed the exact same audit function in the chat JS runtime against the donor at the inspected branch. Results: 240 roots, two 120-root shells, 80 nonzero fibres of size 3, zero fixed nonzero C5 classes, 0/243 untwisted phase/sign commutations, 8 joint C30 orbits, 81-element linear base bijection, 240-element joint equivariant bijection, ramified square and golden-unit commutation. No local Node or Agda/Lean execution claimed.

### Revised terminal cuts
1. Weld the new concrete quotient and joint action to the earlier tetracode bracket chart by their actual shared root coordinates; compare, do not equate, the native actions. Compute the metric and cocycle pullback and quantify native residuals.
2. Add proof-bearing U/B and twisted orientation laws to the existing Agda owners; source-write the lattice projector identities and irrational injectivity/density using existing Bishop quadratic-number and golden-ratio owners. Check the actual finite donor chart in both provers.
3. Recover the exact H4 reflection generators and acceptance window from attributed original Elser–Sloane construction, certify scaled-shell root geometry and physical/internal residual transport. No new biological or physical authority.
4. Retain the selected 3+5 Cartan chart as basis labels. A real w-invariant 3+5 linear splitting is impossible: w^2+w+I=0, so every real w-invariant subspace is a complex vector space and has even real dimension. Use transported mixed Cartan action or restrict the actor; do not claim an invariant odd-dimensional decomposition under this w.
5. Connect the D-adic and golden operators to actual indexed commuting cubes and Fourier/TOE consumers after the relevant proof bodies and native checks; preserve attribution and keep ESD untouched.
