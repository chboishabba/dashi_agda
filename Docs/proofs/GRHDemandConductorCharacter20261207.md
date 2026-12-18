# Demand-masked prime acquisition and adjacent character reopening

Johl Brown / DASHI integration. Classical residue partitions, finite cyclic
groups, cyclotomic polynomial arithmetic and memoized folds are prior art.
Existing fixed-width Miller/Rabin and GMP independent verifier retained.
Donors inspected: #1580 d41a2c31 E8RamifiedLocalCharacterMaskExact.agda
(blob d41d89be) separates local kernel averages from global character
representations; #1576 723c632e GeometricFourierCharacterHistoryExact.agda
(blob 350bda68) preserves explicit group actions and homomorphisms;
#1559 ModularHyperfabricMemoizedConsumerExact.agda (blob b36a6b3f)
materializes a shared fold with original incidence semantics. #1560
c0639c85 changed-path inventory only. No assumption that E8 or C3^4
is the unit group of an arbitrary integer modulus.

## Sparse union and residual proof

Fix interval (lo,hi] and positive retained modulus Q. Candidate integers
are at least two. Each query (q,a) with q|Q selects the fibre
D(q,a)={r in [0,Q): r mod q=a mod q}. Keep a mask A of completely
verified residue classes and their exact counts. For a batch let D be
the union of its fibres. Acquire only B=D minus A. Compile B into
sorted distinct residues. From integer n, choose the smallest active
residue >= n mod Q, or wrap to the next period. The difference is the
least nonnegative gap to an eligible integer, by Euclidean division.
Compare gap to hi-n before adding. Advance from n+1 unless n=hi.
This enumerates precisely the union, in strictly increasing order,
without traversing excluded integers. The empty interval or mask
is immediate exhaustion.

A page is independently checked using existing GMP primality receipt
verification, scoped epoch, interval, retained modulus, exact start,
each next candidate and exact end. The producer's candidate labels
are not trusted. Only after the entire page passes are prime bins
updated. At round exhaustion mark all B paid. By induction, A and B
are disjoint and the new paid set is A union D. Each bin's exact prime
count has been acquired once; partial bins are never published as
complete. A later batch may use already paid classes while an unrelated
round is active. Repeating a paid batch costs zero new decisions.
A query is admitted when its entire fine fibre is paid; this criterion
is sufficient for the actual prime count and necessary for unrestricted
nonnegative histogram information (delta vs zero at an unpaid requested
cell). It is not necessary in all arithmetic contexts: e.g. known
nonunit obstructions may provide stronger information. The retained
histogram still includes nonunit counts, not only Dirichlet units.

The cost is exactly the number of candidate integers in the union of
all demanded fibres (excluding 0 and 1); not the sum of overlapping
queries nor the full interval if the union is sparse. This counts
candidate decisions, not elapsed time or bit complexity. Native limit
Q<=4096 is an explicit storage bound; caller owns state and buffers
exclusively. No durable checkpoint authentication, foreign process
state admission or general graph ABI implemented. Existing arithmetic
receipt verifier is reused, not a new independent proof of its external
u64 finite-range theorem.

## Local prime-radix character receiver

For prime p dividing q, with pq|Q, the reduction of units modulo pq
to units modulo q is surjective. The kernel consists precisely of
1+jq for 0<=j<p; since q^2 is divisible by pq, their product is
1+(j+k)q mod pq. Thus 1+q generates a cyclic kernel of order p.
For a unit representative a in [0,q), its child residues are
a(1+jq) mod pq = a+((a mod p)j mod p)q. Multiplication by a mod p
permutes the p children. This is NOT the general unit extension
when p does not divide q; nor is a nonunit fibre a character torsor.

Let f_j count verified primes in child j, M=sum f_j.
The first local character mark is sum f_j zeta_p^j. In the integral
cyclotomic basis 1,...,zeta_p^(p-2), using Phi_p=1+...+X^(p-1),
its coefficients are c_j=f_j-f_(p-1). Together with M recover
f_(p-1)=(M-sum c_j)/p and f_j=f_(p-1)+c_j. Check integral
division and nonnegative bounded counts, refuse invalid input before
publishing output. Signed wide arithmetic safe: at most 4096 terms
bounded in magnitude by uint64 mass. The actual local kernel character
is not automatically a global Dirichlet character; a global extension
must use the original character group and conductor transport.
The separately implemented additive radix-three receiver is valid
also for nonunits; it is not a multiplicative character there.
Marks currently read admitted bins; no faster analytical character
acquisition, global FFT or arbitrary-radix conductor theorem asserted.

## Executed acceptance

Current parent 0bf7c470 preserved. Local dependencies git hash-object
match original progression 7b0a9e8d, histogram 91f9c153, Miller
4752151d and root df21ab7a0. GCC -std=c11 -O2 -Wall -Wextra -Werror
and GCC -O1 -g -Wall -Wextra -Werror -fsanitize=undefined
-fno-sanitize-recover=all, linked -lgmp; both runs per new executable
bounded by timeout 90. All four passed. 
grh_progression_demand_u64.c 972c010f, blob
82cc985ec7610156411da9a7d486226316a6041a matches readback:
PASS queries=780 marks=222 pages=401 rejected=1604
sparse_acquired=6397 separate=17059 full=11999.
Six intervals, three overlapping batches on Q=135, independent
trial-prime oracle, verify union cardinality, already-paid query during
active round, repeated batch zero work, full residual completion,
wrong end, wrong epoch, wrong candidate, duplicate refusal, empty and
uint64 boundary controls. 401 pages includes full completion and edge
controls; sparse decision comparison excludes later full completion.
GRHDemandMaskExact.lean b84480b9 writes finite mask disjointness,
union, no reacquisition, sum sufficiency and generic collision;
unelaborated, not native simulation proof.
grh_progression_local_character_u64.c 68e5e7aa, blob
ac4bdd579ff70e6c670692c582fcac26d94ffcf1 matches readback:
PASS fibres=1363 children=3990 p2=675 p3=400 p5=288 controls=6.
Q=1800, verified complete interval (0,5000], independent trial count
of every unit child at all admitted adjacent 2,3,5 extensions;
invalid extension, nonunit, composite radix, incomplete coverage,
inconsistent inverse and wide mass controls. The reported 6 explicit
controls are outside the unit/nonunit exhaustive loop.
Formal Lean/Agda acceptance remains outstanding. No CI or merge.
