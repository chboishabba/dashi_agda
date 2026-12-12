# Monster CRT as a deferred consumer of FRACDASH — 2026-12-12

Attribution: JMD, [Monster-CRT Codec](https://monster-crt.oneapp.dev/monster-crt-codec.html), external serialization fixture; classical CRT, p-adic valuation/unit decomposition and Conway FRACTRAN. DASHI contribution is the specific consumer integration, not invention of these classical identities.

Source pin 9f1bbba7f0c11f1bff65991bdb8cb3855984398b. Reuse:
- DASHI/Moonshine/MonsterOrderExponentCorrectionExact.agda (authoritative k_p);
- DASHI/Combinatorics/MonsterSSPFractranProjection.agda and Docs/SSP15FractranCompression.md (typed carrier and conditional compression);
- DASHI/ComputerScience/HyperfabricFractranPrimeArithmeticExact.agda (numeric interface);
- fracdash-impl/native/signed_fractran.hpp, affine_history.hpp, graph_fractran_affine.hpp (existing guarded execution/history);
- DASHI/Arithmetic/SignedSSPCertifiedCRTReadoutSquareExact.agda (specific +2 decoded arithmetic square, not arbitrary CRT execution);
- DASHI/Core/ConsumerIndexedResidualRefinementExact.agda and ConsumerFibreRefinementSchedulerExact.agda (consumer repair and selection);
- Docs/roadmaps/HyperfabricUniversalComputationInfiniteHistory20261201.md (original computation programme).

## A. Exact consumer collision and minimum raw precision

Let q=p^k, p prime, k>=1, d>=1. On inputs divisible by p^d, the quotient residue n/p^d mod p^k is determined by n mod p^(k+d): the remainder is divisible by p^d and divides to the desired residue. The lift is minimal among raw p-adic prefix observers: n=p^d and m=n+p^(k+d-1) have the same prefix at k+d-1, both are enabled, and their quotients differ by p^(k-1), not zero mod p^k. The fixed-depth collision is witnessed even for all Monster lanes together: n=3 and m=3+M agree mod M, and division by 3 distinguishes them mod M. This is an intermediate-state example, not a collision of two admitted 22-byte input blocks.

The new Agda source specializes the original consumer relevant collision theorem to the concrete enabled 9/18 modulo 9 example; it does not claim kernel verification or the arbitrary precision theorem.

For a certified word of reduced fractions supported on P, cumulative valuation delta D_p(t), D_p(0)=0. To supply raw mod p^k at every prefix from initial raw residue, sufficient depth is k+max(0,-min_t D_p(t)). Every non-p factor is a unit; at a prefix with negative D the required initial precision increases by -D. This is a readout theorem conditional on the word having been selected legally; ordered first-enabled guard decisions are independent and require sufficient guard observations. It is not an arbitrary branch predictor.

## B. Normalized unit chart and deferred endpoint

For positive n let e_p=v_p(n) and U_p=(n/p^e_p) mod p^k. For reduced a/b with b|n, write a=p^alpha A, b=p^beta B, p does not divide AB. Then e'_p=e_p+alpha-beta, U'_p=U_p A B^(-1) mod p^k. Proof: cancel the exact powers in n a/b and reduce the remaining equality B u'_p=A u_p modulo p^k. B is invertible. Ordered enabledness for a reduced denominator supported on P is exactly the conjunction of e_p>=v_p(b) for its support. For a denominator outside P, require the actual additional lane/guard evidence; never assume it is enabled.

For an already-authorized word on P, D_p=e_p(final)-e_p(initial). With the outside-P multiplicative ratio C a unit at every p retained separately, the complete endpoint is

    e'_p=e_p+D_p
    U'_p=U_p C product_(r in P,r != p) r^D_r mod p^k
    read_p=p^e'_p U'_p mod p^k.

Negative powers are powers of modular inverses. This follows by multiplication of the one-step identity; no replay of the word's unit updates is necessary. For P-supported words C=1. When n=c product_r r^e_r with fixed coprime residual c, an even simpler consumer computes the endpoint from current valuations and c:

    if e_p >= k_p: return 0
    else: return p^e_p * (c product_(r != p) r^e_r mod p^(k_p-e_p)).

Thus no separate unit history is required when the exact residual cofactor and complete valuation support already survive in the original history. The consumer may skip saturated channels and compute only requested lanes; if later division desaturates a channel it reopens from valuations and retained cofactor, not the zero residue. This is ordinary modular arithmetic with the original consumer-indexed architecture. Use binary exponentiation or a certified modular power cache; charge exponent bit lengths, acquisition, guard selection, readout, storage, cache, CRT join and output. No new asymptotic or wall-clock superiority claimed.

Finite CRT join is exact modulo M, not exact unbounded n. Exact bytes additionally require original length/order and range. Zero source blocks are valid codec blocks but not positive FRACTRAN states; retain the explicit zero/serialization boundary. General source-code execution is not inferred.

## C. Local acceptance

scripts/check_monster_crt_fractran_readout.py: independently executed standard-library Python integer referee, Git blob f26f5319d14ed38df9e3ff30087bbf83cfc634f0 matches executed bytes. 256 seeded 176-bit positive inputs, 32 selected steps each with ordered changing rule lists, denominator support P and retained external numerator cofactors:
- 8192 ordered priority checks, 245760 valuation/unit and residue comparisons;
- 8192 CRT reconstructions, 8192 deferred endpoint comparisons;
- 120 collision/minimal precision checks, 480 positive lift checks; full-M collision separately.
This is not execution of the existing native kernel, a fixed-program performance benchmark, or Agda acceptance. No CI invoked.

## D. Next integration gates

1. Connect actual existing native affine-history endpoints and independent guard receipts to this readout; do not create another execution engine.
2. Use canonical SSP15 atlas for this fixed interoperability fixture, not the unrestricted typed CFG prime atlas; preserve outside support or explicitly decline.
3. Instantiate arbitrary-depth division/normalized-unit proof in the existing arithmetic/residual owner; kernel check locally.
4. Compare literal product export, per-step CRT, deferred endpoint, and requested-channel/saturated skipping on identical fixed original workloads, count discovery/reopen costs. Test byte roundtrip and independent original source result including zero, leading zero, final partial block, out-of-range rejection.
5. Add an optional format adapter only if demanded by a real consumer. JMD's browser executes reconstructed JS, not FRACDASH. Do not equate source serialization with compiler correctness or the Monster group action.
