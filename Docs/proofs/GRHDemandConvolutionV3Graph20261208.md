# Demand-selected Rader/Bluestein graph lowering and canonical phase transport

Johl Brown / DASHI integration. Classical Rader, Bluestein, Cooley–Tukey,
Good–Thomas and finite-field convolution; original joint field, Pocklington,
native arithmetic and paid dependency owners retained. Recovery-first
parent 1e7efc7e, with joint planner 55e66f84, actual scalar conductor
receiver bf7e80e1 and convolution owner 2f0842f8. Prior reported complete
incremental CT/CRT V3 build and scalar joint receiver acceptance remain
separate from the new integration changes.

## Canonical convolution phase transport

Let z have exact order L, n divide L and w=z^(L/n).
A row with phase step s=(L/n)*u mod L and gcd(u,n)=1
uses primitive root w^u. For every input x and output k,
sum_j x_j (w^u)^(j*k) = sum_j x_j w^(j*(u*k mod n)).
Thus the canonical positive-phase Rader/Bluestein kernel suffices
for every primitive row root, including Good–Thomas idempotent
subrows and negative phase (u=-1 mod n). Normalize only once
at the tensor inverse boundary. This does not identify different
fields or allow a nonprimitive row phase.

The existing certified joint-field selector chooses the common
prime and joint root before graph compilation. The existing
joint_kernel independently prepares the canonical positive
convolution kernel, checks its primary phase against the chart,
and retains its resident arrays. For Rader, input is indexed
by g^(-j), kernel by w^(g^j), and nonzero canonical output
g^t is x0 plus convolution[t]; DC is sum x. For Bluestein,
input is multiplied by chirp[j], padded with zero, convolved
with the signed-difference kernel, then multiplied by chirp[k].
The kernel spectrum and convolution phases are exact scalars
in the same admitted field. The convolution inverse has scale
1/m; this is distinct from the final tensor inverse scale.

## Demand graph lowering

Extend the original CT row compiler with an optional selected-row
hook and row carrier bound 8192. If no special plan is selected,
the existing direct/CT/CRT recurrence is unchanged. Special
rows compile only the requested convolution coefficient through
two original CT objects, one for the forward input spectrum and
one for the inverse convolution. The convolution product uses
a graph operation multiplying the original input spectrum root
by the admitted cached kernel coefficient. Kernel constants
are encoded with the original 0/1 atom and addition machinery
in the actual V3 adapter. No host-materialized input spectrum
is substituted. A row may require all forward modes; no
general sparsity or optimality claim.

Kernel descriptors are cached per row length in a field-local
ConvolutionRows object. The ordered input root vector keys
a resident row state; the canonical output index keys its
results. Both convolution CT plans are fixed to the same
ordered input and immutable kernel. All graph IDs are local
to the same append-only builder. A repeated or differently
phased request for the same canonical coefficient can reuse
the same root. Evaluation uses the existing Paid closure and
original signed cell evaluator in the actual adapter; the
standalone test uses an independent simple modular graph.
The descriptors are trusted local exports of the original C
owner, not a new byte-level proof authority. Shape, permutation
and primitive phase guards are explicit; full root and prime
admission remains the original C/Pocklington machinery.

The actual C bridge now opens the original joint_consumer
with a zero histogram for plan/field acquisition only.
The C++ constructor validates actual histogram mass and
retains actual immutable input. Direct reference uses the
same primary field and actual histogram, not the zero array.
The bridge exports only actual chosen plan/split and resident
canonical kernel data. Certificate export and replay into V3,
original conductor inflation and transcript histogram gate
remain. DynamicGraph is explicitly noncopyable/nonmovable
because its retained callbacks reference its own address.
All fine/coarse plans share one ConvolutionRows owner;
separate inverse tensor plans retain the existing normalization.
External V3 still binds exact compiled bytes and root view.
No stable portable semantic certificate or external kernel
admission is implied. Joint scalar planner scores CT rather
than CRT at coprime splits; the graph uses existing CRT
lowering where legal. CRT-inclusive reoptimization remains
distinct. Joint scalar plan minimizes its modeled full-row
cost, not a selected-demand cost; convolution may cost more
than direct evaluation for a tiny demand.

## Executed source and limits

Full new standalone header and test reconstructed locally
without repository network fetch, then committed and compared
with Git blob hashes:
fracdash-impl/native/modular_hyperfabric_demand.hpp 73acb332
  5e988e42f0ea8c2e864765391858c720542fee30
fracdash-impl/native/modular_hyperfabric_convolution_demand.hpp 9da8567a
  8c14508f720b9d614c3978edf4f4c637f13caca5
fracdash-impl/native/check_hyperfabric_convolution_demand.cpp 23d86708
  22f7230ea980f3dfbcb1ae73621870f6d7e6ba44.

Executed commands in a local directory containing those three
exact files:
  g++ -std=c++20 -O2 -Wall -Wextra -Werror check_hyperfabric_convolution_demand.cpp -o check
  timeout 90 ./check
  g++ -std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all check_hyperfabric_convolution_demand.cpp -o check-ubsan
  timeout 90 ./check-ubsan
Both PASS comparisons=1102 selected_cells=29345 full_cells=49386 repeat_batches=32 kernel_loads=16.
Eight fixtures (N,n,kind)=(2,2,R),(17,17,R),(13,13,B),
(51,17,R),(65,13,B),(25,25,B),(257,257,R),(97,97,B).
Each direction uses independent trial-certified fixture prime,
exact root-order test, independently computed direct kernel DFT,
and literal direct row DFT comparator. Two distinct requested
modes per fixture/direction with duplicate root, followed by
full acquisition. All 32 repeated batches add zero cells.
The test is unnormalized in negative direction, matching raw
row semantics; actual tensor normalization stays in DynamicGraph.
No matched wall-clock benchmark. These cell counts are not
production V3 signed receipt metrics.

Actual adapter source commits:
scripts/reference/grh_character_graph_bridge.c 6004348a
  5188bac47d38617ac8aed147b11e54d24082efee
fracdash-impl/native/modular_hyperfabric_dynamic.cpp 71e80d51
  b8739773a284166ab0dc44a9e7e76c6dd02cc603.
The full revised C/GMP and C++ adapter was NOT compiled in
this turn; added real conductor integration tests compare
selected output roots against same-field direct DFT and external
V3 signed receipts, require both convolution branches, and
check repeated paid read. This is source-written acceptance
pending, not a newly executed production graph receipt.
Previously executed scalar joint/convolution and earlier CT/CRT
V3 acceptance recorded separately in parent roadmap. No CI,
merge, formal kernel, GPU or VkFFT execution.

Remaining controlling P0: build revised full V3 adapter and
original regression suites; selected-demand vs full-row cost
and CRT-inclusive plan reoptimization; persisted semantic
field/kernel/source scope; actual EP analytic proof admission
and formal Li/enclosure transport; shared certificate factor
discovery, journal compaction/crash/fuzz, kernel/native
correspondence and matched end-to-end benchmark. DASHI only.
