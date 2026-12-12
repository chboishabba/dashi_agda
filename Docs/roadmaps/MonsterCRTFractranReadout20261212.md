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

## E. 12 December continuation: native CM2 history and actual byte boundary

Native reader [monster_crt_readout.hpp](../../fracdash-impl/native/monster_crt_readout.hpp), commit 6f415ad5. It reads the existing affine::History verified snapshot and uses the original bounded CM2 literal control tag mapping (check_signed_fractran.cpp). This is not the distinct graph/typed-CFG prime atlas. Tags outside Ogg support still enter the modular products. The exact counter is retained as balanced trits; for a unit base, exponent reduction modulo Euler phi uses a signed digit fold, with no large integer exponent conversion. On the p-primary coordinate, a clipped valuation determines saturation and precision. No CRT arithmetic in the transition engine itself. History verification, copying and reopening are paid; the terminal observation includes a possible no-rule halt attempt with unchanged value.

Local C++20 -O2 -Wall -Wextra -Werror, timeout 90s, GCC 14.2.0 environment. Original donor source copies verified against Git blobs signed_fractran.hpp 3fa7ed1be5a0e299a0f96b3ed9aa8b6a6deb4e19, cfg_network.hpp b3f221a05f575a35c1503f825e3626eb55d1b034 and affine_history.hpp 8f54c2d9aeded56114efe0b7767b37334f66ad10. Local direct checkout unavailable due to DNS; tested copies are byte-identical. No CI.

Native referee [check_monster_crt_native.cpp](../../fracdash-impl/native/check_monster_crt_native.cpp), commit 17da507c, executed: 128 drain seeds, 16768 successful original fraction transitions; 17024 clock points, 383 compressed segments, 255360 eager lane comparisons, 14053 saturated lanes, 66 byte roundtrips; also deferred full and selective readouts at each point and 128 tampered-clock rejections. Literal integer FRACTRAN scan shares the original tag atlas convention, independently evaluates ordered divisibility and integer effects. 2 billion live growth steps in one native segment, all 15 residues of 5*2^1000000000 compared to direct modular powers; no literal integer expansion. Extra outside-Ogg tag and 257-trit exponent tests passed. Local reader and checker Git blobs respectively 6d8a0b6c2681e9559ffe169d89c5659eea2fe24d and 02393e38acb60b1c5183e17842486167ed2968ef, verified equal to committed source.

Matched cost [check_monster_crt_cost.cpp](../../fracdash-impl/native/check_monster_crt_cost.cpp), commit c8f02535, local/committed blob ca1daf0d41cee1ee3bf0c348132a8bc4b9608bc6. Five-run median nanoseconds, warm atlas; fixed program and seed shared, includes execution, compressed history verification/copy and terminal read, excludes CRT join/output and common input preparation. Growth clock 8192, 1 segment: literal 3236917 ns, eager 9082279 ns, deferred full 2514 ns, selective 1773 ns. Drain clock 8195 (includes no-rule observation), 3 segments: literal 3370894 ns, eager 9034338 ns, deferred full 11167 ns, selective 9934 ns. Growth eager/full/single lane requests 122895/15/1, trit visits 895638/126/9. Drain 122940/15/1, trit visits 895512/0/0. All routes agree on relevant residues and original clock/live status. This is a structured loop benchmark of the EXISTING affine acceleration plus consumer, not a general speedup or a comparison against optimized original Haskell leaps. Arbitrary CFG, nonrepeating and mixed workload comparison remains open.

Arbitrary positive divisor and modulus proof source [MonsterCRTExactDivisionLift.agda](../../DASHI/Arithmetic/MonsterCRTExactDivisionLift.agda), commit 31526679: scaledRemainder, divisionLiftReadout, liftedConsumerSufficient. Reuses stdlib Euclidean division and original ConsumerIndexedResidualRefinementExact, no postulate. Agda not installed, source-written only; kernel acceptance and general minimality formalization remain outstanding.

Byte adapter [monster_crt_codec.hpp](../../fracdash-impl/native/monster_crt_codec.hpp), commit 84dccb5c, and [check_monster_crt_codec.cpp](../../fracdash-impl/native/check_monster_crt_codec.cpp), commit b0c29178, local/committed blobs 57b25f46ca52d537bc89fe6a04bb0a36b6612210 and ba4ae14e0e85f7c5945336323bbe64745ba5ea98. Exact big-endian 22-byte blocks with offsets and lengths; zero, leading zero, partial block and empty streams preserved. Rejects malformed offsets, length, noncanonical residues and out-of-range reconstructed bytes. Eight supplied JMD blocks (176 bytes) decoded/reencoded exactly; 1028 independent seeded roundtrips, 6 invalid controls refused. Browser inaccessible; remaining 8 source blocks and live JS integration not checked. In-range tampering can decode; no integrity or arbitrary source execution claim. No source code executed from browser. Boost stays at serialization/referee boundary.

Remaining: attach the actual general sparse graph/typed CFG and wide history endpoint using its own atlas and source-authorized lineage (not the CM2 tag map); generic Agda unit evolution, minimality and kernel checks; optional wire JSON/JS adapter if requested; matched actual original optimized leap/cycle and nonrepeating workloads including acquisition, persistence and final byte/CRT costs. Do not reimplement existing execution/history owners. The CM2 native reader and pasted byte fixture are complete within stated scope. No master merge or automatic product promotion.
