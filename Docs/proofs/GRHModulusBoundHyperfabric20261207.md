# Modulus-bound native hyperfabric and admitted character execution

Johl Brown / DASHI integration. Original modular_hyperfabric_wire and
modular_hyperfabric_operations owners, Pocklington, CRT, finite-field
Fourier orthogonality, Boost and GMP attribution retained. This is
public arithmetic, not a constant-time or deployed cryptographic API.

## Actual admission and scope

The old operation evaluator accepts general odd q>=3, but AdmissionV2
previously evaluated with q=5. Patch f28f4eed binds an immutable q
to the original AdmissionV2 instance. Legacy construction defaults
to 5. Its cache is scoped to that instance, exact graph bytes and
expected Context (source, law, consumer). V2 wire bytes alone still
do not identify a modulus; use V3 for transferable scoped messages.
The old additive-only V1 Admission remains unchanged.

V3 wraps the original V2 operation word in [1,-1,authority],
canonical length-delimited balanced-ternary modulus, then framed
inner operation word. No change to original tags, references,
atoms or V2 encoding. Reject unsupported modulus, authority,
malformed/trailing trits, wrong context, wrong root or wrong
modulus before reusing/evaluating the cached graph. The scope
of the V2 cache is now nested inside immutable V3 scope.
Authority ring requires only an admitted odd modulus. Authority
prime_base is constructed only by verifying the existing
Pocklington DAG and matching its selected node exactly to the
modulus. A serialized authority marker is not a certificate.
The receiver retains the admitted modulus/authority, not a
caller-owned mutable DAG reference. The certificate is an external
in-memory input; a durable proof serialization is not implemented.

In particular, ring arithmetic at q=9 remains admitted and
must not be conflated with field arithmetic. A prime base field
does not imply an arbitrary polynomial quotient or module is a
field. q=2 is outside the original centered odd-modulus evaluator.

For raw operation x and q odd positive, h=floor(q/2), the centered
representative r in [-h,h] and carry w satisfy x=r+qw. If another
pair s,v satisfies this identity, s-r=q(w-v). The left magnitude
is <=2h<q, whereas a nonzero integer w-v has magnitude >=1.
Thus w=v and r=s. Induction on the original topological graph
establishes each local operation receipt given correct atom
readouts and the centered arithmetic implementation. This
does not identify local carries with a globally telescoping
multiplication ledger. GRHModularOperationReceiptExact.lean
e3a2211c writes general uniqueness and odd-diameter proof
candidates, not kernel-elaborated or a full C++ refinement proof.

## Existing CRT character graph attachment

CharacterBuilder reconstructs the admitted unit chart from its
modulus Q, verifies the auxiliary prime and primitive generator
through field_admit, and compiles the same separable DFT axes
as the original grh_character_crt_exact.c. Constants are
represented using the original atoms 0,1,2 and shared binary
doubling/addition nodes; no atom-wire widening. By induction
on the positive integer n, constant(n) evaluates to n mod P.
For each axis order m, stage outputs sum_j input_j w^(jk)
using the same exact phase recurrence. The inverse stage uses
w^-1 and multiplies by 1/|U(Q)| at the end. Induction over axes
gives the original finite-field DFT. The auxiliary receiver
requires prime_base and exact P=754974721, not just any field.
That specialized reader gates arithmetic authority, not proof
that arbitrary caller-supplied graph bytes represent a DFT.

The integration tests use a complete certified prime DAG through
500, checked against independent trial division. Histograms are
formed from its nodes. Fine DFT and inverse are actual roots of
one native operation graph, read through the original V2 cache
under V3 scope. The first read materializes all graph cells;
the second reads cached roots with zero new cells. This is
memoized materialization, not proof of demand-only evaluation.
For every divisor tested, select actual inflated fine character
modes, compile a coarse inverse graph, and add back nonunit
fine bins separately. Compare with the existing exact CRT
projection. The host currently materializes selected coefficient
constants for the coarse graph; no fully fused cross-conductor
graph or independently verified serialized spectrum is claimed.
No general fast FFT or measured speedup.

## Native executed acceptance

Reconstructed the exact original wire source from Git
0405ce5aef8b52ac76137a5d1a156cced7dc231a; patched operation source
3fc6963e28e629decc5a1b6a52df7ee24427d9d9 matches f28f4eed;
dependencies grh_character_crt_exact.c a83d19a03c690acbe2b7cc560a56a45505813732
and grh_pocklington_gmp.c 8abd498a94ebb5787baff4238203b76af8e97488
match Git blobs. GCC/G++ 14.2.0.
Legacy patched operation source built with
g++ -std=c++20 -O2 -Wall -Wextra -Werror and timeout90:
PASS 85882 checks; 720 polynomial fixtures, 180 rectangular module
fixtures; v2 cache and refusal controls.
New fracdash-impl/native/modular_hyperfabric_field.cpp final
1b93f2d4, local blob a78cbf916da002408d5d6f96826e3fcf4901733c
matches committed readback. Optimized and UBSan:
g++ -std=c++20 -O2 -Wall -Wextra -Werror
    -DDASHI_HYPERFABRIC_FIELD_TEST modular_hyperfabric_field.cpp -lgmp
g++ -std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=undefined
    -fno-sanitize-recover=all -DDASHI_HYPERFABRIC_FIELD_TEST
    modular_hyperfabric_field.cpp -lgmp
Both executions timeout90 PASS checks=1946 refusals=16 modes=125
folds=387 forward_inverse_cells=10208.
The count includes 998 comparisons/plan-factor checks for
n=2..500, 95 certified primes, certified moduli 7, P and
461168601842738790401 (69 bits), original same graph modulo
5/7/9, repeated cache reads, malformed/cross-scope/forged
certificate and wrong-field refusal. The wide test evaluates
2^81 by 80 shared doubling nodes after atom 2 and compares
against independent centered integer remainder. Fine chart Q
in {1,8,9,27,45,135}, every divisor tested. 125 forward modes
and inverse coefficients each checked, 387 projected residue
counts including nonunits. Cells metric sums fine graphs only;
not a runtime benchmark. No Lean/Agda execution, CI or merge.

Outstanding: bind persisted certificate and progression page
chains, general factor acquisition and negative strong-witness
integration, dynamic auxiliary-field/root selection and fast
Fourier lowering, source-bound EP admission, full formal
wire/graph/native correspondence and matched performance.
