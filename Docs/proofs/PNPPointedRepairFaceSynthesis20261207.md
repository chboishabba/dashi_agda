# Original repair cube: pointed ternary face, Walsh and cardinality synthesis

7 December 2026. Johl Brown (JMD) original pointed antipodal/refinement geometry; DASHI integration, separate original donor provenance. Classical hypergeometric counting, Walsh expansion and method of conditional expectations prior art. Consumes the original repairCubeLedger (not a replacement SAT relation), and #1581 d1e7ad3f source/attachment inspiration. This is post-acquisition consumer evaluation; no free endpoint acquisition.

Let x,y be actual original endpoint assignments and let the nonempty disjoint repair masks cover x xor y. Require the original ledger's obstruction to be absent. Every old satisfied clause is preserved on the entire cube, and each originally false repairable occurrence has an original support R_c of axes. Each selected subset S gives G(S)=sum_c 1_(S intersects R_c). Duplicate clause occurrences remain distinct.

On a partial face with selected P, neutral Z, excluded complement, m=|Z|, r_c=|R_c intersect Z|, h_c=1_(P intersects R_c). Uniform completion over all neutral vertices has expectation sum_c [1-(1-h_c)2^(-r_c)] and exact extrema G(P), G(P union Z). On a fixed-cardinality slice choose precisely k neutral axes, 0<=k<=m. The exact count is D=binom(m,k), and the numerator of expected coverage is
  sum_c [D-(1-h_c)binom(m-r_c,k)].
Binomial outside its range is zero. This follows by counting completions avoiding the support, not a probabilistic independence assumption on the slice. Clausewise lower and upper are h_c or forced hit when k>m-r_c, and h_c or possible hit when r_c>0,k>0. Their sums bound the true extrema, but need not be jointly attained for fixed k.

For nonempty neutral coordinate subset I, the exact restricted Walsh coefficient is
  (-1)^(|I|+1) sum_(c:h_c=0,I subset R_c intersect Z) 2^(-r_c).
Constant coefficient is the all-face expectation. Global complement of the neutral selections (holding fixed coordinates) multiplies each Walsh character by (-1)^|I|, and maps slice k to slice m-k. A fixed cardinality slice generally is not a Boolean product law, so the same Walsh orthogonality is not claimed there. The original repair-gain function is not in general antipodally invariant. The two orientations are required to reopen it. No C3 Fourier identification.

The conditional expectation identity at any neutral axis i, 0<k<m, is
 E_m,k=(k/m)E_(m-1,k-1; i selected)+(1-k/m)E_(m-1,k; i excluded).
Thus choose the greater conditional expectation (ties deterministic); one remaining neutral axis is fixed at each step and the remaining cardinality updated. Forced k=0 or k=m branches are explicit. Inductively the final original gain is >= the starting exact expected value. This is an average guarantee for the *admitted cube* and budget, not an optimizer guarantee or a proof of arbitrary SAT acquisition. It is a nonenumerative synthesis witness of the original face.

Implementation scripts/check_pnp_pointed_repair_face_20261207.js commit 65fc6714bd8074759045f438820ec9129127b1f3, blob 5649a386132253172f194eaa1f9fb652ff9b9568, actual original mixed source blob c5cfae6e073fb6d6d37ec4434ad3f45003927a58. Uses original K.repairCubeLedger and original Work meter. Retains source copies and occurrence supports, refuses unsafe cube, verifies final original clauses. BigInt exact integer arithmetic; charges are logical units, not a complete bit-operation proof. No change to default solver or UNKNOWN semantics.

Exact committed-source V8 readback receipt commit 22de6b4c5eef80112a6e218c8f6ea821be948ff8. 130 admitted randomized cubes, 94 unsafe omitted by original coarsening; 910 faces, 1473 cardinality slices and corresponding syntheses, 1800 restricted Walsh comparisons, 54 duplicate-occurrence controls among attempted cubes. 96-axis cyclic two-support source, budget 24: certified exact expected gain 1101217759571072253183840 / 26101718353106752508100, actual gain 48, original Work 12012342. Unsafe cube rejected. Small campaign enumerates only for independent finite comparison; wide consumer does not enumerate vertices. No native proof or asymptotic complexity acceptance.

Remaining P0: original support-demand / adaptive projected productive acquisition must still produce a safe endpoint and paid masks on arbitrary interacting cores; exact original policy/clock and H1/H2/S1 obligations remain. Use this consumer when the actual policy asks for a budgeted safe partial repair, rather than replacing the known full monotone move by a worse partial one. No CI, merge, or universal complexity result.
