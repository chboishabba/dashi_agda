# Tonelli–Shanks same-field correctness and cost (DASHI)

C reference: scripts/reference/grh_modsqrt_u64.c. It assumes a certified prime
p; it is not a primality test and is not constant-time. It returns a root,
nonsquare, exhausted, or invalid. A root is explicitly verified. No composite
input interpretation of NONSQUARE is claimed. LLS witness admission is separate.

Let p be odd prime, p−1=2^s d with d odd, and a a nonzero square.
Euler criterion supplies a^((p−1)/2)=1. At entry v=a^((d+1)/2),
t=a^d, hence v²=a t and t^(2^(s−1))=1. If t=1 return v. A nonresidue
z supplies c=z^d of exact order 2^s. Let m=s.
Loop invariant: v²=a t; ord(c)=2^m; t^(2^(m−1))=1.
If t≠1 then the least i with t^(2^i)=1 has 1≤i<m.
In the cyclic finite-field multiplicative group, t^(2^(i−1))=−1.
w=c^(2^(m−i−1)) has order 2^(i+1); c'=w² has order 2^i,
and (c')^(2^(i−1))=−1. Thus t'=t c' has order dividing 2^(i−1),
v'=v w preserves v'²=a t', and m'=i strictly decreases.
When t=1, v²=a. This is an ordinary mathematical proof of the update,
not a formal verification of the C semantics or a new theorem about GRH.

LLS gives 0<n≤log²(p) with nonsquare residue for p≥5. Reduce n modulo p:
the residue is ≥2 (0,1 are squares), ≤n, and <p.
Since log p≤bitWidth(p), enumeration of 2..min(bitWidth²,p−1)
finds a nonresidue. If the caller sets a smaller cap exhaustion is legitimate.
For p=3 the square branch always t=1. p=2 and a=0 handled directly.
The native implementation uses u128 for u64 products, so no product overflow.

With b=bitWidth(p), each binary modular power costs ≤2b products;
at most b² probes plus at most four other powers. Each of ≤b rounds
uses at most 2b+3 products; final check costs one. Therefore the
receipt's bound is 2b(b²+4)+2b²+3b+1. Schoolbook arithmetic yields
O(b^5) bit work for the generalized integer algorithm with O(b²) per
modular product, excluding certified-prime acquisition. This counts
modular products, not native wall time or a proven compiled bit clock.
Fixed-width code is not an arbitrary-precision implementation.

Actual local gcc -O2 -Wall -Wextra -Werror and gcc UBSan executions:
PASS exhaustive=23069 roots=11584 nonsquares=11485 wide=128 controls=3.
All residues of every prime ≤521; planted-root tests at two large u64
moduli; exhaustion/invalid controls. Large tests verify returned squares,
not independently certify the supplied large primes. Exact source blob
df21ab7a0080ba69c5c8485dd4526acca2597eff. Timeout 90 each.
No Rust, Lean or Agda executable on local PATH. C chosen only for an
executed research reference, not a new production-language decision.
