# Dynamic certified auxiliary fields and costed exact Fourier lowering

Johl Brown / DASHI integration. Classical Pocklington, finite abelian groups,
Cooley–Tukey, orthogonality and CRT; original GMP and DASHI arithmetic
owners retained. Latest donor #1576 head 723c632e, actual
scripts/dashi_fourier_plan.py blob 712bdd5465ea080364f116ff657993acd4ce2040
(direct/CT/coprime CRT/Rader/Bluestein costed recurrence), scalar phase
address owner 92c98ea3. Latest #1580 head 07cda3bb actual
scripts/e8_ramified_smith_fourier.py daefc240f95b9864c9f528639d674286f5660ce6
retains original lattice-to-global frequency chart. #1579 head 9de3ebd1
changed-path inventory. Do not identify E8 digits with integer units.
Native C CT is a lowering of the donor's direct/CT subgrammar, not execution
of the entire Python compiler or the GPU executor.

## Original chart and dynamic authority

The original chart enumerates the exact CRT product of cyclic prime-power
unit groups, including the two axes of 2-power unit groups. Its construction
does not mathematically depend on the auxiliary field. Extract chart_any
from the original chart; keep chart as the legacy wrapper requiring each
axis order to divide the fixed P-1. No carrier or generator change.
For axis orders m_i let L=lcm_i m_i (empty product chart L=1).
L divides the group order and is <=4096 under the original storage bound.

For a nonnegative total histogram bound B, choose a candidate
P=1+k*lcm(2,L)>B. The native search is bounded and restricted to uint64;
GMP probable-prime screening is only a search heuristic. Positive
admission requires the original automatic Pocklington discovery,
a verified DAG rooted at P, and a root z in F_P with exact order L.
To check the order, require z^L=1 and z^(L/r)!=1 for every distinct
prime r dividing L. If the actual order d properly divided L then
some prime r would divide L/d, giving d|(L/r), contradiction.
The producer searches z=a^((P-1)/L) and the receiver independently
checks all these conditions before constructing the execution state.
No primitive generator of the entire field is required.
Since each m_i divides L and L divides P-1, z^(L/m_i) has order m_i.
The product of axis orders is prime to P, even if that product
exceeds P, so inverse normalization is defined. Counts are lifted
uniquely because every true count is <=B<P. No claim that the
bounded search succeeds for all inputs; multiple CRT fields or GMP
scalar fields for a bound above the uint64 field range are outstanding.

## Costed CT lowering on the same chart

For n=ab, write input j+b*i (0<=j<b,0<=i<a) and output r+a*t
(0<=r<a,0<=t<b). If w has order n, expand the original phase:

 w^((j+b*i)*(r+a*t))
 = w^(j*r) (w^b)^(i*r) (w^a)^(j*t)

because the omitted factor w^(ab*i*t)=1. Thus form b a-point
rows at root w^b, multiply each row coefficient by w^(j*r),
form a b-point columns at root w^a and scatter at r+a*t.
The two index maps are bijective. This is the actual original
cyclic DFT, not a replacement carrier. Induct on n; direct leaves
implement the definition, child orders are strictly smaller.
Each node's arithmetic count is exact for its loop:
direct n^2 products + n(n-1) adds; split cost
b*C(a)+a*C(b)+n with one modular product per twiddle.
The plan chooses the least mul+add among direct and all proper
factor splits, using previously solved divisor lengths. It is not
a globally optimal Fourier circuit or a memory/runtime cost proof.
Root power table built once per admitted field; both paths use
the same table. Separable execution on the original mixed-radix
axes is the tensor product of the cyclic transforms. Negative
phase plus multiplication by group-order inverse gives inverse
by finite geometric-sum orthogonality. Native counters exclude
phase-table setup, field selection, chart construction, planner,
normalization exponentiation and memory movements.

## Exact conductor pullback without discrete-log search

For q|Q the actual unit reduction sends each fine generator
to a coarse mixed-radix coordinate x. If coarse mode has
coordinates k_i, its phase in Z/LZ on that generator is
E=sum_i (L/m_i)*k_i*x_i mod L. A fine axis of order d has
generator image of order dividing d, so d*E=0 mod L,
equivalently E divisible by L/d. The inflated frequency is
E/(L/d) in [0,d). This agrees with the original character
pullback on each generator, hence on the entire unit group.
Unlike the legacy field-valued search for a matching power,
the new receiver computes this phase address directly.
Select inflated modes, invert on the coarse unit chart and
add back all fine nonunit bins at their actual coarse residue.
The integer reconstruction is exact under the total mass bound.
Projection assumes matching internally generated spectrum and
histogram; external arbitrary spectra are not proof certificates.

## Executed acceptance and limits

Parent 5b6cd709. Original CRT blob a83d19a03c690acbe2b7cc560a56a45505813732
reconstructed and hash verified before patch. Chart patch 99715ad6,
exact local/readback blob 2574e737dea530523ac579bd47714c5122efac78.
Existing Pocklington and restart blobs 8abd498a94ebb5787baff4238203b76af8e97488
and 9143cb9a7520177ab49f6649d21d112ff7c55676 verified locally.
New grh_character_dynamic.c 4985fef0, executed and Git readback blob
9c44cb7bb47a4752f4926a671f90fa7ebb1a9b92.

GCC 14.2, GMP 6.3, local AMD EPYC 9V74 x86_64 container.
Both legacy and dynamic binaries compiled with -std=c11 -O2
-Wall -Wextra -Werror and independently -O1 -g -Wall -Wextra
-Werror -fsanitize=undefined -fno-sanitize-recover=all,
linked -lgmp, timeout90 each. All four runs pass.
Legacy PASS count=7524 modes=2340 roundtrip=677
new_prime_extensions=50 refusals=4 primes=95.
Dynamic PASS fields=14 modes=3341 folds=16481
fast_ops=126356 direct_ops=4455544 large_bound=1.
Fourteen actual Q in {1,8,9,27,49,121,343,29,47,97,135,360,1800,4096};
each with a dynamically certified P>5000, actual prime histogram
through 5000 (trial division oracle), every mode compared with
matched direct DFT and inverse readback, every divisor count
checked against independent prime enumeration. Separate synthetic
large histogram with mass 10^12 at Q=49 selects a field above
that bound and reconstructs counts at q=7; 15 field selections
total. Invalid root, wrong certificate modulus, zero order,
zero attempt budget, uint64-exhausted bound and excessive
histogram mass refused. This is not an exhaustive test of every
Q<=4096 or an analytical Dirichlet L-function calculation.

Matched local warm CPU microbenchmark Q=4096 (C2 x C1024),
P=12289, L=1024: 86016 modular adds/products vs 4198400 direct.
Ten optimized forward runs measured 0.003434 s vs 0.134883 s
(CLOCK_MONOTONIC sums, ~39.3x in this run); UBSan 0.005481 s vs
0.163133 s. Both same precomputed phases and inputs, same
container, sequential alternating execution; outputs compared
after each run. Excludes root/certificate/plan/chart construction,
not a statistical speed guarantee, GPU or VkFFT comparison.
Aggregate operation ratio ~35.26x on the fourteen prime histogram
fixtures; no claim about end-to-end prime enumeration throughput.

Remaining controlling weld: actual dynamic-field CT plan into
existing V3 operation graph (currently fixed auxiliary builder);
coprime CRT, Rader/Bluestein and demand-selected frequency lowering;
native GPU and whole pipeline benchmark; compact incremental
durable transcript and dependency reuse; source-bound conditional
EP admission and formal kernel/native refinement. No Lean/Agda
compiler on PATH, no CI or merge, no cryptographic deployment.
