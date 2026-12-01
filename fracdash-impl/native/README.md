# Native signed-exponent FRACTRAN kernel — 2026-12-01

This is an executable C++20 counterpart of the actual
`DASHI.ComputerScience.HyperfabricFractranCompilerExact` and
`HyperfabricBalancedCounterExact` owners, in the upstream DASHI repository.
It is not extracted Agda and is not yet an integrated release of the
external FRACDASH satellite.

Original sources and ownership:
- John H. Conway, FRACTRAN, ordered integral-product semantics.
- Andrej Dudenhefner, Certified Decision Procedures for Two-Counter Machines,
  FSCD 2022, DOI 10.4230/LIPIcs.FSCD.2022.16.
- Original CPU baseline: [fractran/src/Fractran.hs at the FRACDASH pin](https://github.com/chboishabba/fractran/blob/6ccc7ccf2acef5a7215b9c0ecaa31ec48d573018/src/Fractran.hs).
  Its original prime-exponent Map/compat/times and optimization owners
  remain unchanged. FRACDASH AGENTS.md recommends exact CPU baselines and
  valuation guards before GPU batching; preserve original attribution.
- DASHI application weld and signed kernel, under Johl Brown's research
  direction; agent-assisted implementation. Existing JMD source-attribution
  rules remain distinct. No external performance or proof claim.

## Execution and limits

`signed_fractran.hpp` is a header-only native engine. Canonical
nonnegative counters use least-significant-first trits, empty zero and
leading +1. Carry and borrow operate directly on the vector of signed
digits. Control identity is a finite-program address plus phase.
The physical control address uses size_t, not an unbounded integer;
available memory and address space remain physical constraints.
The hot path does not calculate a prime product, modulus or arbitrary
precision integer. The independent test uses Boost cpp_int solely as
the bounded integer referee. Runtime guard/update and reference
interpreter are separate.

The compiler retains the positive-decrement-before-fallback order and
fresh intermediate phase. Receipt stores literal before/after state
and the original program's blocked-prefix length; replay checks all
earlier guards and the actual selected rule or all-blocked halt.
History owns its program and retains full receipts and live continuation.
Pause/resume here is in memory. Budget exhaustion never asserts halt or
divergence; no persistent checkpoint format, GPU lane, or production
allocation optimization has yet been implemented. Full receipt copies
have nontrivial resource cost.

## Local referee (no CI)

From this directory, with g++ and Boost headers installed:

```sh
build_dir="$(mktemp -d)"
g++ -std=c++20 -O2 -Wall -Wextra -Werror check_signed_fractran.cpp -o "$build_dir/check_signed_fractran"
timeout 90s "$build_dir/check_signed_fractran"
rm -rf "$build_dir"
```

The 2026-12-01 local execution used GCC 14.2.0 and passed. Exact byte
hashes and counters: `scripts/receipts/hyperfabric_fractran_native_20261201.json`.
The integer referee materializes only bounded test exponents, while
large native counter arithmetic is tested separately through 3^256.
No speed comparison, Agda kernel acceptance, or GPU validation is
claimed by this campaign.
