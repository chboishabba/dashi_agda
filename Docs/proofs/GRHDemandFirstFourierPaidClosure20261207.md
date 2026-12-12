# Demand-first conductor Fourier graph and incremental paid closure

Johl Brown / DASHI integration. Classical Cooley–Tukey, coprime
Good–Thomas/CRT FFT, dataflow memoization and exact centered modular
arithmetic. Reuse the original #1576 Fourier plan (723c632e), actual
DASHI/Crypto/ModularHyperfabricMemoizedConsumerExact.agda (b36a6b3f,
stable oldEntry and materialized table), dynamic CRT graph source and
V3 admission. The latest #1580 and #1582 heads were checked for
context. Concurrent parent 75f7d3f6 preserved. No claim of new
classical Fourier or memoization mathematics.

## Exact demand-first recurrence

For one immutable source/field/builder, a cyclic row of length n
and phase exponent step stores a result by its ordered input roots,
step and output frequency k. A direct leaf computes just the
requested sum. When n=ab, k=r+a*t, the exponent factorization
for input j+b*i gives w^(jr)(w^b)^(ir)(w^a)^(jt). Therefore
compile only the r coefficient of each a-point row, multiply
by the correct twiddle, then compile only the t coefficient
of the b-point column. Induct on n. A tensor stage computes
one demanded point using only its required preceding axis line.
The point cache is scoped by the immutable input and the axis
stage/index. Original input root IDs and ordered argument
multiplicities are preserved; structural sharing is not an
assertion that repeated operand occurrences can be discarded.

For gcd(a,b)=1 set e_a=b*(b^-1 mod a), e_b=a*(a^-1 mod b).
Then e_a+e_b=1, e_a^2=e_a, e_b^2=e_b and e_a*e_b=0 mod n.
For x=i*e_a+j*e_b and k=r*e_a+t*e_b the original phase
w^(x*k)=(w^e_a)^(i*r)(w^e_b)^(j*t). This gives the twiddle-free
coprime branch, using output r=k mod a and t=k mod b.
No change in global character labels; same original cyclic index.
Existing C planner's split decisions are reused and a legal
coprime split becomes CRT; no claim of an independently
reoptimized CRT/Rader/Bluestein costed plan. Rader/Bluestein
remain outstanding; those convolution branches need additional
admitted auxiliary root orders or explicit fallback.

## Incremental paid closure

Let A be the downward-closed set of already materialized cells
in an immutable append-only graph, and D a new root set. Starting
at unpaid roots, visit an unpaid vertex's children only if they
are unpaid, deduplicate by exact node ID. Since child indices
strictly decrease, the traversal terminates and visits exactly
Anc(D) minus A (including D itself when unpaid). A paid vertex
can be skipped because all its dependencies are already paid.
Evaluate the new vertices in topological (ascending) order.
Every child is either in the old table or in the staged table.
Induction on the ascending indices proves equality with full
evaluation. Prepare the output before merging staged entries;
if evaluation or admission fails, the old table is unchanged.
Thus success extends A by exactly the new dependency closure;
a repeated demand adds zero cells. This is structural sufficiency,
not algebraically minimal circuit size. Lookup/set overhead and
memory cost are not zero; no general runtime superiority claim.

## Actual source attachment

DynamicGraph now validates the immutable histogram mass before
compilation, builds a lazy demand::CT per chart/direction, and
exposes selectModes and projectSelected. A coarse inverse lazily
requests the original inflated fine roots and adds the original
nonunit contributions; no host spectrum re-encoding. Ordered
fork keys and constant keys keep stable graph IDs. The full
forwardRoots/project interfaces remain available on demand.
The private append-only builder has the existing reference and
cell bounds. readPaid independently admits the auxiliary prime
once using the existing Pocklington/V3 construction, then uses
the original centered arithmetic cell evaluator factored out as
evaluateCell. Its staged Counts starts with retained bit charges
of the paid table. Failure leaves paid values and retained bit
charges unchanged; compiler nodes already appended may remain
available for later work. The external ScopedDynamicRead still
binds exact compiled V3 bytes and roots. readPaid is a local
private graph execution path, not a new authenticated wire or
durable cache protocol. No whole-graph traversal is needed by the
paid closure; original V3 restriction/encoding/decoding still
may scan the graph. Source changes and integration tests are
committed, but this full adapter and original C++ dependency
suite have NOT been compiled in this tranche.

## Executed native acceptance

New standalone C++20 header and test use an independent test
graph and direct finite tensor DFT, fixture field P=77761,
G=11 independently checked in the test by trial division
and exact generator order (P-1=2^6*3^5*5). Positive and negative
unnormalized phase directions, empty chart and 11 nontrivial
axis shapes, including C2 x C243 and coprime cyclic 6/10/18/45/90.
For each, two selected roots compiled first, then all roots,
compared against direct tensor phase sum, repeated read zero
cells, separate-cache comparison, invalid root, staged late
failure followed by successful retry. The full adapter performs
inverse normalization; standalone test deliberately compares
unnormalized negative-phase sums. First provisional run caught
a fixture field incompatible with order 243, corrected before
acceptance. Initial core test and expanded final test both pass
optimized and UBSan, final results:

    g++ -std=c++20 -O2 -Wall -Wextra -Werror check_hyperfabric_demand.cpp -o check
    timeout 90 ./check
    g++ -std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all check_hyperfabric_demand.cpp -o check-ubsan
    timeout 90 ./check-ubsan
    PASS coefficients=1858 sparse_compiled=6583 full_compiled=32747 incremental_paid=32747 separate_paid=39330 refusals=52

Both final source blobs match local git hash-object and GitHub
readback/update content hashes:
modular_hyperfabric_demand.hpp 1d028f23 / a14d1805690458f926feef08d1aa87b930f2b5b4,
check_hyperfabric_demand.cpp f9c71a63 / 32e037d80c4655ba0690e7a3bb8f133663c000ff.
The fixture counts are compiled/evaluated graph cells on the
independent test graph, not production V3 measurements or
wall-clock benchmarks. Source-only attachment:
modular_hyperfabric_operations.cpp 5e360219 (shared evaluator);
modular_hyperfabric_dynamic.cpp 35685443, 2d7278bd (actual
demand-first, scoped incremental paid cache and integration
regression additions). No CI, merge, GPU, VkFFT, or Agda/Lean
execution. Remaining acceptance: build and execute full V3/GMP
adapter and original operation fixtures; source-bound EP
admission remains a principal mathematical objective; complete
Rader/Bluestein plan/root transport, incremental durable
checkpoint compaction, formal native correspondence and matched
end-to-end benchmark.
