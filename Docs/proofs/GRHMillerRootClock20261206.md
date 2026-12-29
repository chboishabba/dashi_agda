# Conditional deterministic Miller plus modular roots — 6 December 2026

Authority: Eric Bach, Explicit bounds for primality testing and related
problems, Math. Comp. 55 (1990), 355–380, DOI 10.1090/S0025-5718-1990-1023756-8.
Bach's ERH witness bound is 2 log² n. LLS pinned
649ccd812871bba1c41e7a9783ac267d4bdce574, LLS/Bach2/Main2.lean has
miller2_of_GRH : Miller.MillerStatement 2 via Miller.miller_of_bach.
Its lakefile pins Miller b484d444b20cd5693d6a7117389eb6adc6ccfec4.
Direct fetches Miller/Reduction.lean, Miller/Statement.lean and README
returned 404. Exact dependency predicate correspondence and admission remain
outstanding. No proof of GRH is asserted; the standalone Lean candidate
explicitly assumes the strong-witness proposition.

For odd n≥3 write n−1=2^s d with odd d. For a in [2,n−1],
the strong-pass predicate is a^d=1 mod n or a^(2^j d)=−1 mod n for
some 0≤j<s. For prime n, Fermat gives a^(2^s d)=1 and in a field
the only roots of z²=1 are ±1. The first occurrence of 1 in the
squaring chain either occurs initially or is preceded by −1, so
every tested base passes. If an intermediate 1 occurs without a
preceding −1, later squarings remain 1, justifying early rejection.
A failed test therefore refutes primality without GRH. If n is
composite, Bach's conditional bound provides a failed base within
2 log² n; hence testing through min(n−1,2b²) suffices since b is
the bit width and log n≤b. Passing the complete scan is conditional,
not an independently checked primality certificate. A caller cap
below the full scan returns INCOMPLETE unless a witness was found.
n<2, n=2, even n handled explicitly.

Binary modular powers need at most 2b modular products per base,
and the squaring chain at most b more. At most 2b² bases:
6b³ modular products. Combining with the earlier root bound gives
8b³+2b²+11b+1 as a conservative total modular-product cap.
The schoolbook generalized arithmetic bound is O(b^5) bit work,
not a certified compiled bit clock. The current C reference is
u64 with u128 intermediate multiplication, not constant-time or
arbitrary-precision. The root branch is gated on CONDITIONAL_PASS,
and propagates conditional root/nonsquare labels. Returned roots
are directly checked even if the analytic hypothesis fails.
The primality and root receipts remain separately inspectable.

Executed locally using GCC optimized -O2 -Wall -Wextra -Werror
and UBSan -O1 -g -fsanitize=undefined -fno-sanitize-recover=all,
both with -DDASHI_MILLER_TEST and timeout 90:
PASS primes=9592 nonprimes=90409 rootscope=23069 hard_composites=10 wide=2 controls=3.
Small primality oracle: independently constructed sieve. Small roots:
exhaustive square membership. Wide tests: verify returned square, not
independent proof of wide prime input. Exact executed blob
4752151d65b236ee8799af983dc1a35f79093ecc; included root source blob
df21ab7a0080ba69c5c8485dd4526acca2597eff. No Lean/Lake/Agda/Rust on PATH,
no CI. No hidden-factor recovery or cryptographic deployment claim.
