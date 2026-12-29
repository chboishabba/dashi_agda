# Joint-root certified Rader/Bluestein conductor lowering — 8 December 2026

Johl Brown / DASHI integration. Classical Cooley–Tukey, Rader,
Bluestein, Pocklington and finite group orthogonality; original
DASHI CRT chart and GMP owners preserved. Recovered Fourier donor
#1576 head 723c632e, scripts/dashi_fourier_plan.py blob 712bdd54.
This is public arithmetic research, not a new primality theorem or
constant-time cryptographic API.

## Common phase authority and convolution identities

For actual cyclic axis orders m_i, let L0=lcm_i m_i. Retain the
original unit-group chart. If an order-n recursive row uses Rader,
require a prime n and a convolution root of order n-1. Its joint
requirement is lcm(n,n-1). For Bluestein require a chirp of order
2n and padded convolution length M, the least power of two at
least 2n-1. The joint requirement is lcm(2n,M). All requirements
must divide a common certified order J, itself a multiple of L0.

The existing bounded Pocklington selector admits P>B with an
exact order-J root z; probable-prime screening is only a heuristic.
The primary chart root is z^(J/L0). Each row root is z^(J/n),
also the corresponding power of the chart root. Each convolution
root is z^(J/M). Only primary and convolution phase tables are
stored, not a table of size J. The original row table cap is now
8192; joint-order authority is capped at 2^26. The legacy selector
still accepts only original chart orders <=4096.

For Rader, choose a certified generator g of the multiplicative
group of the prime index field n. Write x_j = x[g^(-j)] and
b_j = w^(g^j), j modulo n-1, where w has order n in the
auxiliary field. The cyclic convolution coefficient t is

    sum_j x[g^(-j)] w^(g^(t-j))
      = sum_i x[i] w^(i*g^t), i running through nonzero indices.

Add x[0] to obtain output frequency g^t. The zero-frequency
output is the full input sum. Negative direction substitutes
w^-1; the convolution FFT inverse is normalized by 1/(n-1).

For Bluestein, let v have order 2n with v^2=w, use v^-1 for
negative direction. The identity w^(jk)=v^(j^2+k^2-(j-k)^2)
gives input chirp x[j] v^(j^2), symmetric difference kernel
v^(-d^2), -(n-1)<=d<=n-1, and output chirp v^(k^2).
Padding M>=2n-1 prevents signed-difference aliasing. Cyclic
convolution is computed through the original CT executor,
with the kernel transform cached. The original normalized
inverse API is preserved; dashi_conv_run_raw omits only the
outer n^-1 normalization, not the convolution inverse scaling.

## Costed compiler and exact tensor correspondence

For the existing direct/CT convolution executor, C(1)=0,
C(n)=min(n(2n-1), b C(a)+a C(b)+n over n=ab).
The new planner first solves these costs through 8192. For each
divisor n of L0, and a fixed proposed joint order J, solve
direct, recursive CT and all locally admitted Rader/Bluestein
alternatives bottom-up. Convolution cold charge is 3*C(M)+2*M
plus 2*(n-1) (Rader) or 2*n (Bluestein); this counts two runtime
convolution FFTs, one kernel FFT, pointwise multiplication and
convolution scaling, plus the original chirp or scatter sums.
This is a conservative per-invocation count since a resident
kernel can be reused. Excludes field selection, phase generation,
certificate replay, planning, memory and final tensor scaling.

For carrier size N, score=sum_i (N/m_i)*rowCost(m_i).
Starting at J=L0, consider adjoining each feasible divisor
row requirement by lcm, re-solve all rows and choose a strict
score improvement (tie by smaller order). At most 32 extensions.
This is deterministic greedy root extension, not global optimum
over all joint orders; a bound can prevent beneficial choices.
The compiler may select a prime leaf inside a composite axis.
The previously executed demand-first CRT branch is not used by
this scalar planner; its inner CT convolution costs deliberately
match the original scalar executor. Joint cost reoptimization
including coprime CRT remains distinct.

The new joint_consumer retains the original histogram, certified
joint field and matching primary phase, compiled plan and
direction-specific convolution kernels. Recursive CT combines
canonical child roots w^b,w^a and its twiddle phase. Every
convolution leaf uses the identical canonical primary root
(checked explicitly). Induction on n proves that each row is
the original unnormalized cyclic DFT in the chosen direction.
Induction over original axes proves tensor correspondence.
Only one inverse scale by 1/N is applied at the end. Projection
selects original inflated fine modes, inverts the coarse chart
and adds separately retained nonunit bins. It never accepts an
externally supplied spectrum. B<P ensures unique integer counts.

If the enlarged field cannot be acquired under the explicit
attempt budget, discard that proposed plan before any transform,
replan at L0 and try the original selector. No previous field
values are transported across field reselection. Failure there
returns refusal. Cached kernels are capped at 128, with no
claim of memory optimality; failed work may retain individually
admitted kernels but never publishes a partial output. The
consumer is an in-process trusted C API (caller-sized arrays,
immutable handle), not a serialized field/spectrum certificate.
No graph lowering of Rader/Bluestein in V3 is claimed.

## Current-turn executed acceptance

Initial current head 28e62020 contained joint selector 75213782
(ef13d3cb02685f97729a99bb41037b593c770b20) and convolution
kernels 28e62020 (f5b4dc1b6f31c6eed0077c0c6d299a52b8e2141b).
Prior interrupted turn reported full incremental V3 integration
PASS 1488 checks, 529 modes, 859 counts, 24 refusals and 10725
full / 695 selected graph cells, optimized and UBSan, and
standalone convolution PASS 68 direction-specific plans,
29823 coefficient comparisons, 9941 round trips, 106 refusals.
Those are prior reported receipts, not freshly rerun in this
turn; current roadmap records them separately from the new
executions below. Original full V3 source suite is not rebuilt
in this tranche.

New files:
- grh_fourier_joint_plan.h 2b8a136c,
  blob 55e66f84dbc3c26d2dff7005643f6474b3ab65fb.
- check_grh_fourier_joint_plan.c 6468ec24,
  blob d9d45d5b74a46bcd3e07692ea98dd44f5b3ca8bf.
- grh_fourier_convolution_exact.c raw inverse API 845a207a,
  blob 2f0842f80f0384197ce0e3512630af7ca2821d24.
- grh_character_joint_exact.c initial 151ac12c, final
  8e50f81f, blob bf7e80e1108d1a47c5b80cdb3c93ba5500ac7648.

Planner header/test and final conductor source exact local
git hash-object and committed readback/update hashes match.
Direct raw repository download failed DNS in this runner.
Reconstructed exact *used library portions* of the five
dependencies from connector text; length and FNV-1a 64 match
connector-derived slices, not full dependency blob checks:
grh_pocklington_gmp.c prefix before progression comment
3572 bytes / 3e6748d510582d53;
grh_pocklington_restart.c minimal include/define prologue
plus original discovery section through test guard
3125 / 8165faff0cd4bd59;
grh_character_crt_exact.c prefix before test guard
5555 / 5ae569ff265abe23;
grh_character_dynamic.c prefix before mass_ok
7259 / f46e6e66ea9e383a;
grh_fourier_convolution_exact.c prefix before test guard
5011 / b584ef9867ab3c79.
All actual used arithmetic and admission functions are present,
no replacement field or certificate stubs. Unused transcript
functions and legacy test mains omitted from local reconstruction.
Full repository build still needs to be executed separately.

Reproduce from scripts/reference:
    gcc -std=c11 -O2 -Wall -Wextra -Werror check_grh_fourier_joint_plan.c -o /tmp/jp
    timeout 90 /tmp/jp
    gcc -std=c11 -O2 -Wall -Wextra -Werror -Wno-unused-function -DDASHI_JOINT_TEST grh_character_joint_exact.c -lgmp -o /tmp/joint
    timeout 90 /tmp/joint
Repeat with -O1 -g -fsanitize=undefined
-fno-sanitize-recover=all. Both optimized and UBSan executions
of each final test passed:
    PASS ct_costs=8192 shapes=20 expanded=9 rader_nodes=58 bluestein_nodes=3 baseline=11448827 planned=2041048 refusals=4
    PASS modes=13207 counts=19515 expanded=5 rader_rows=20935 bluestein_rows=10 cold=1903982 warm=1687760 model=2426652 fallback=1

Planner test checks independent all-split recursive CT cost
oracle through 8192, 20 explicit shapes, selected plan recursive
cost and root scope, base-order cap and four invalid shapes.
Aggregate baseline/selected costs are model counts, not timings.
Conductor test uses actual trial prime histograms through 5000
for Q={1,8,49,121,343,1031,1543,2039,2027,4073,4096};
same-field direct forward coefficient parity, every divisor
count by independent residue folding, repeated forward with
zero new kernel builds, invalid project before forward, zero
divisor, excess mass and insufficient root cap. Five expanded
orders and both actual convolution branches exercised.
Aggregate matched direct DFT 60943806 modular operations vs
warm 1687760; cold 1903982 includes kernel FFT builds only,
not full setup. 36.1x warm operation ratio, no runtime claim.
At Q2039, order 2038 -> 2086912, both Rader and Bluestein rows;
at Q4073, order 4072 -> 521216, both branches. Forced actual
bounded fallback: Q1543, B1542, attempts1, expanded candidate
197377 composite; base candidate P1543 certified, all 1543
residue counts reconstructed. Separate nonexpanded lane tested.
No GPU, VkFFT, CI, merge or kernel elaboration performed.

Remaining: attach Rader/Bluestein to demand-first V3 operation
graph with semantic root scope and exact CRT cost choice; actual
EP analytical source admission, formal Li/rational enclosure,
native/kernel correspondence, shared factor discovery and
durability/compaction/fuzz, matched end-to-end runtime.
