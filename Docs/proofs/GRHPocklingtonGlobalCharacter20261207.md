# Arbitrary-precision certificate DAG and exact global character image

Johl Brown / DASHI integration. Classical Pocklington partial-factor
primality criterion, CRT, finite abelian group decomposition and
Fourier orthogonality; GMP authors and prior arithmetic owners retained.
Pocklington authority: FLINT primality proving documentation,
https://flintlib.org/doc/algorithms/number-theory/primality-proving.html
(Theorem 1); Handbook of Applied Cryptography, Fact 4.40.
No priority claim on these classical algorithms.

## Certificate DAG

For n>2 odd, let F=product of distinct earlier certified primes
q_i to positive exponents e_i, with F|(n-1) and F^2>n. For each q_i
require a witness a_i in [2,n-1] with
 a_i^(n-1)=1 mod n, gcd(a_i^((n-1)/q_i)-1,n)=1.
For any prime divisor r of n, the order of a_i modulo r divides
n-1 but not (n-1)/q_i. Thus its q_i-adic valuation is exactly
v_qi(n-1), at least e_i; q_i^e_i divides r-1. Distinct primes
imply F divides r-1. Hence every prime divisor r>=F+1>sqrt(n).
Composite n has a prime divisor <=sqrt(n), contradiction.
Base node 2 is immediate. Induction along strictly increasing
node labels and strictly ordered earlier factor references proves
all admitted nodes prime. No Miller pass or GRH assumption enters.
Factor powers are consumed by repeated exact division of n-1,
preventing oversized intermediate factors and rejecting incorrect
multiplicities. A producer searches bounded witnesses using the
same mathematical checks as replay; replay requires no search
or factorization oracle, but both use GMP (not independent
arithmetic implementations). The supplied factor plan is an input;
this is not a general factoring algorithm or complete primality
decision procedure. Missing factors or witnesses leave acquisition
incomplete. Current native bound 4096 bits, 512 graph nodes,
64 factors per node, witness search cap 65536. Witnesses in
the verifier are unsigned long. DAG is in-memory, not a serialized
untrusted pointer format. Caller ownership and initialization required.

The arbitrary-precision progression consumer initializes the literal
first candidate from normalized residue and strict interval, and
steps only when the expected candidate has an admitted prime DAG
node or a verified nontrivial divisor. Counts publish only on
exhaustion. Induction on the candidate prefix is the same as the
previous fixed-width receiver. It does not yet consume failed
Miller witness receipts, general ECPP proofs, or a persisted
checkpoint; a composite without supplied factor can block this lane.
No negative conclusion follows from certificate-generation failure.

## Global finite character image

For Q>0 decompose U(Q) into prime-power unit groups by CRT. Odd
prime-power components have cyclic groups; U(2) is trivial,
U(4)=C2 and U(2^k)=C2 x C(2^(k-2)) for k>=3 with generators -1
and 5. Lift each component generator by CRT to a residue congruent
to 1 on all other prime-power factors. Enumerate mixed-radix
coordinates, checking bijection to the actual unit residues.
The chart is admitted only when every axis order divides P-1
for P=754974721=45*2^24+1. Its primality is checked through
the above DAG using F=2^24; generator 11 is checked by the
three prime divisors 2,3,5 of P-1 and the Fermat equality.
Roots of unity w_i=11^((P-1)/m_i) then have exact order m_i.
The separable DFT on the product is invertible by orthogonality
with inverse scaling by 1/|U(Q)|. The signs are positive forward,
negative inverse. Every integer count is recovered without wrap
when total histogram mass <P; refuse larger mass rather than
silently read a congruence as an integer count.

For q|Q, let pi:U(Q)->U(q) reduce residues. This is surjective
by CRT. A coarse character k inflates by composition pi, and
its fine frequency on each cyclic axis is found by evaluating
the coarse character on the image of that fine axis generator.
This uniquely determines the fine character on every element.
Consequently sum_{u in U(Q)} H_Q(u) chi(pi(u)) is the fine
Fourier coefficient at that inflated mode, equal to the
coarse Fourier coefficient of the pushed-forward unit histogram.
Read these fine modes, invert on U(q), and separately fold every
fine nonunit bin to its actual residue modulo q. This last step
is essential even for prime-only histograms: a prime dividing Q
but not q contributes to a coarse unit class. No assumption that
a local kernel character extends at the same index globally.

The implementation's field-valued characters correspond to
complex characters by matching abstract cyclic phase labels;
it does not calculate complex L-function values or analytical
character-sum bounds. Current spectrum projection assumes
trusted matching histogram and spectrum from forward_counts;
it is not a standalone external spectrum certificate. Fixed
field and Q<=4096 admit only compatible axis orders (e.g. 49
refused); general dynamic auxiliary field/CRT across count
moduli, scalable FFT kernels, and verified demand-cache attachment
remain. Transform is separable direct DFT, not a benchmarked
fast FFT. Exact finite count reconstruction is independent of GRH.

## Source and execution receipts

Current parent c50c1023. Recovered existing selected ternary Rabin
polynomial certificates (5acf1fc6, script 163de0e2) as precedent;
those are irreducibility proofs, not integer primality certificates.
Recovered actual native operation graph owner
fracdash-impl/native/modular_hyperfabric_operations.cpp e9fc145a
and Agda ModularHyperfabricOperationReceiptExact 917b1a68.
The native evaluate accepts general odd q, but AdmissionV2 currently
hardcodes 5, and the Agda link receipt is specifically mod 5.
Do not confuse ring-operation correctness with field admission.
Next attachment must preserve exact graph and wire/context scope,
parameterize the native admission modulus and gate only consumers
that need a field with the admitted prime certificate. Not done here.

grh_pocklington_gmp.c b8d8bd05, executed blob
8abd498a94ebb5787baff4238203b76af8e97488 matches Git readback.
GCC -std=c11 -O2 -Wall -Wextra -Werror and -O1 -g
-Wall -Wextra -Werror -fsanitize=undefined
-fno-sanitize-recover=all, both -DDASHI_POCK_TEST -lgmp,
timeout90 per execution. Both PASS:
small_primes=168 small_refusals=831 wide=5 nodes=173
mutations=4 wide_progression=2.
Small trial division independent oracle for [2,1000]; five wide
certified primes 69,73,88,133,264 bits (exact bit lengths can be
derived from decimal fixture), includes one dependent on an
earlier wide prime, not only factor 2. Wide progression uses
n=461168601842738790401 and n+2 with divisor 13; wrong root,
duplicate candidate, wrong divisor and premature count rejected.
Invalid exponent, self-reference, invalid witness and repeated
factor rejected. Each wide append refused with insufficient witness
cap and succeeds with cap 64. No arbitrary candidate factoring claim.

grh_character_crt_exact.c c3ab8176, executed blob
a83d19a03c690acbe2b7cc560a56a45505813732 matches Git readback.
Same GCC optimized and UBSan flags, -DDASHI_CRT_TEST -lgmp,
timeout90 per execution; both PASS:
count=7524 modes=2340 roundtrip=677 new_prime_extensions=50
refusals=4 primes=95. Prime DAG verified for primes through 500,
separate trial oracle confirms fixture completeness. Moduli
1,8,9,27,135,360,1800 and all their divisors; all coarse counts
including nonunits compared, each inflated mode checked on every
fine unit. Invalid modulus, unsupported root order, count wrap
and incompatible reduction refused. No measured runtime speedup,
formal kernel acceptance, CI, merge or cryptographic deployment.
