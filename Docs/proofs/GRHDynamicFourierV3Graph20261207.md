# Dynamic certified Fourier-to-V3 graph weld — 7 December 2026

Johl Brown / DASHI integration. Classical Pocklington, CRT unit charts,
Cooley–Tukey and backwards dataflow slicing; original GMP, Boost,
arithmetic and wire owners retained. Public arithmetic only, not a
constant-time or deployed cryptographic API. Recovery-first: parent
e68a5a77, Fourier #1576 head 723c632e, Loewner #1582 head bba57016
(metadata checked). The supplied stationary-history report motivates
retaining source evidence and independently checking the consumer
scope; no claim that its analytic finite-tail theorem is an arithmetic
Fourier theorem.

## Actual implementation and mathematical correspondence

The C ABI bridge grh_character_graph_bridge.c owns a dynamic_exec and
the existing Pocklington proof. It calls chart_any, dashi_dynamic_select
and dashi_dynamic_begin; exports the admitted prime, root order,
phase table values, exact original CT split decisions and actual
phase-address inflation. It does not introduce a competing field
selector or optimizer. The handle is in-process, owned by RAII on the
C++ side; pointer arguments, node indices and immutable input arrays
are trusted local API contracts, not an untrusted network ABI.

The C++ DynamicGraph reconstructs the original chart, retains an
immutable histogram and the compiled forward roots, and exports the
actual prime certificate node labels and factor references through
typed GMP/primitive getters. AdmissionV3::primeBase independently
replays that DAG and binds its exact root prime as modulus. Root-order
admission is done by the existing C dynamic executor; it is not a new
serialized root proof in V3. Existing V3 wire remains unchanged.
Only 0 and 1 atoms plus shared doubling and addition construct scalar
constants. Thus even the smallest admitted odd prime is supported;
the original signed atom schema is preserved.

The graph follows the original native planner's direct/CT recurrence.
Direct leaves sum input roots times admitted phases. For n=ab, row
input j+b*i, output r+a*t, and order-n root w, the phase is
w^(jr) (w^b)^(ir) (w^a)^(jt), since w^(ab*i*t)=1.
Compile b a-point rows, shared twiddles, a b-point columns and scatter.
Induction on n, then on the mixed-radix axes, proves equality of the
graph's centered residues modulo P with the native finite DFT.
Multiplication by one is represented by the existing input root.
The inverse uses the negative phase and modular group-size inverse.
The graph preserves original signed per-operation receipts, not a
telescoping global carry identity.

For a coarser divisor q, select the actual inflated fine roots by
the existing integer phase-address transport. Compile the coarse
inverse directly on those roots in the same graph, and add original
fine nonunit bins at their reduced residue. No host spectrum values
are materialized and re-encoded as coarse input constants. The
nonnegative total mass bound B<P makes the reconstructed residue
count unique as an integer. The source spectrum and histogram cannot
be mismatched through project: the object retains both internally.
The raw-count constructor is still a trusted-input mathematical
transform interface, not a prime-count certificate.

## Consumer-relative execution slice

Given a finite topologically ordered operation graph and a list of
selected roots, mark those roots and sweep indices in decreasing
order, marking both children of every marked nonatom. Since every
child has strictly smaller index, all ancestors are marked by the
end; induction on path length proves every marked vertex lies on
a path to a selected root. Thus the marked set is exactly the
backwards dependency closure (not necessarily the least algebraic
circuit computing the desired values).

Re-emit the marked vertices in increasing order, recording the old
to new index. Every required child has already been re-emitted.
Induction on the original vertex index proves the same centered
receipt and residue at each retained node: atoms have the same
coefficient and each fork has the same tag and previously proved
operand residues. Remap the selected roots, preserving their order
and multiplicity. Therefore selected graph execution gives the
original consumer outputs with no unneeded vertices evaluated.
The receiver retains exact expected compiled bytes and the remapped
view, rejecting different bytes before calling original V3. This
binds the local compiler's interpretation, rather than treating any
prime-base graph as a Fourier proof. Original context/authority and
wire arithmetic admission still apply.

This is backwards slicing after full compilation, not a demand-first
FFT compiler, not algebraic optimality and not incremental reuse
across different slices. Each slice has a separate V3 materialization;
a repeat of the same slice uses the existing cache. Separate coarse
queries share symbolic fine roots but may execute shared ancestors
again. Root indices are local builder identities, not serialized
untrusted consumer declarations. A future demand API should bind
semantic mode indices and maintain a union cache across slices.

## Complete DPR1 source to histogram

For independently supplied (lo,hi] use the original q=1, a=0
progression scope. Replay the entire DPR1 transcript through
dashi_restart_replay and require exhaustion. Then parse the same
immutable bytes again and fold prime-labelled records to n mod Q.
By the original coverage invariant, every candidate at least two
in the interval has exactly one independently verified decision,
and every prime receipt denotes an actual prime. Consequently
the bins equal the original public prime counts, not merely a
list of certified primes lacking coverage. A truncated, wrong-scope
or incomplete transcript produces no histogram. The second pass
uses the first pass's verified framing; immutability between passes
is required. No adversarial shared-memory mutation guarantee.
fromTranscript constructs the immutable graph only after this
admission; it is not an EP analytical theorem receiver. The native
raw histogram interface remains available for nonprime test vectors.

## Local execution receipts

Two new committed files:
- scripts/reference/grh_character_graph_bridge.c 5682a1f7,
  exact executed/readback blob 5335d52f3779de7f52af4b8840dfa205caeda097.
- fracdash-impl/native/modular_hyperfabric_dynamic.cpp b2342f06,
  exact executed/readback blob 821252a8439d683ceb9c63e96934b97ae27d1370.

Original C dependencies reconstructed locally, git hash-object:
grh_character_dynamic.c 9c44cb7bb47a4752f4926a671f90fa7ebb1a9b92,
grh_character_crt_exact.c 2574e737dea530523ac579bd47714c5122efac78,
grh_pocklington_gmp.c 8abd498a94ebb5787baff4238203b76af8e97488,
grh_pocklington_restart.c 9143cb9a7520177ab49f6649d21d112ff7c55676.
C++ library-only reconstruction (omitted unrelated existing test
mains and unused fixed-field CharacterBuilder). Compared FNV-1a
64 of exact library text with connector readback: wire prefix
6258 bytes 1040bd6a5d79de16, operations prefix 7711 bytes
8759a678685191a2, field prefix through AdmissionV3 plus namespace
close 2977 bytes 28c9d9c9da507105. These are prefix checks, not
full dependency blob checks. New sources include original full
repository files normally; local acceptance did not compile those
entire C++ dependency files or rerun their legacy test mains.

From repository root reproduce with:
    gcc -std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-function -DDASHI_GRAPH_FIXTURE -c scripts/reference/grh_character_graph_bridge.c -o /tmp/dashi-graph-bridge.o
    g++ -std=c++20 -O2 -Wall -Wextra -Werror -Wno-unused-function -DDASHI_DYNAMIC_GRAPH_TEST fracdash-impl/native/modular_hyperfabric_dynamic.cpp /tmp/dashi-graph-bridge.o -lgmp -o /tmp/dashi-graph-test
    timeout 90 /tmp/dashi-graph-test

Repeat both compilation commands replacing -O2 with -O1 -g
-fsanitize=undefined -fno-sanitize-recover=all. Both local
executions PASS:
checks=1434 modes=529 counts=859 refusals=24
full_cells=15657 selected_cells=3684.
Q={1,8,9,49,121,343,135}, actual trial-generated prime histograms
through 5000; forward compared to same admitted field's direct
DFT, all divisor projections to direct residue folds. Repeated
same graph cache hit checked. Selected output roots 0 and floor(n/2)
over seven charts (duplicate root when n=1), actual selected cells
including constant atoms, not runtime or primality acquisition
counts. Complete DPR1 fixture 499 decisions (95 certified prime
nodes, 404 divisor receipts), verified source -> Q=49 -> q=7,
all seven output bins match independent trial enumeration. These
seven are additional to the 859 divisor counts. Wrong scope,
truncation, valid incomplete prefix, modified graph bytes, excess
mass and zero divisor refused. No GPU, VkFFT, CI, merge or
Lean/Agda acceptance. Explicit limits still apply, no scalability
or uniform search success guarantee.

Remaining: full Fourier compiler lowering (coprime CRT, Rader,
Bluestein), demand-first compilation and incremental union cache,
stable semantic wire scope and persisted root/field receipts,
scalable durable transcript, actual EP source admission, formal
kernel/native correspondence and matched end-to-end benchmarks.
