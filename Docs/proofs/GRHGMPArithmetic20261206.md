# Variable-precision Miller/root reference — 6 December 2026

Reuses the same strong Miller predicate, conditional Bach witness cap and
Tonelli–Shanks invariant from GRHMillerRootClock20261206.md and
GRHTonelliShanksClock20261206.md. GMP mpz values retain arbitrary limb
width; there is a deliberate resource admission limit of 65535 modulus
bits, to keep unsigned-long search bounds and uint64 receipts bounded.
No claim of unlimited-resource execution. The root output must be a
distinct initialized mpz object, not alias p or input. Input can be
negative; normalize via mpz_mod. Caller supplies prime and root caps.
The root output is only meaningful on ROOT_CONDITIONAL. The p=2 and
zero-residue branches are exact identities, not measured modular products.

The two modular-product counters are charged for each multiply/reduce,
including the final nontrivial root verification. For admitted b:
prime_products <= 6b^3; root_products <= 2b(b^2+4)+2b^2+3b+1.
Sum <= 8b^3+2b^2+11b+1; at b=65535 this is below 2^64.
The counter bounds are operation bounds, not timing or GMP allocation
bounds. If the input residue has B bits, charge its normalization and
input handling separately (the b-only estimate presupposes a reduced
or O(b)-bit input). No constant-time guarantee, no compiled semantics
proof, no GMP library verification. Finite cap is not GRH admission.

Actual local GCC with GMP 6.3.0, -O2 -Wall -Wextra -Werror and UBSan
-O1 -g -fsanitize=undefined -fno-sanitize-recover=all, timeout 90 each:
PASS field=10001 small_roots=1060 wide=3 controls=4 in both builds.
Trial division oracle for 0..10000, full square membership on primes
<=97. Wide 65-, 89-, 127-bit modulus cases with negative unreduced
planted-square input; GMP probable-prime cross-check is not an
independent formal primality certificate. Controls: insufficient prime
cap, insufficient root cap, composite rejection, oversized modulus.
Exact locally executed source blob e9439016a6543294cbe5f090f933ddff877ad619.
No Lean/Lake/Agda/Rust on PATH. C/GMP is an executed reference, not a
production language decision. No secret factoring or security claim.
