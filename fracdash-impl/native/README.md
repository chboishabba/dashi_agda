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
The original History pause/resume is in memory. The compact checkpoint
adapter below supplies persistent continuation without changing that owner.
Budget exhaustion never asserts halt or divergence. GPU and production
allocation optimization remain separate. Full receipt copies have cost.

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


## Unified native continuation (2026-12-01)

The direct tape executor (`tape_checkpoint.hpp`) follows
`HyperfabricBalancedTapeUniversalityExact` / classical single-tape TM
semantics. The indexed fraction executor remains
`cfg_network.hpp::CompactHistory`. `indexed_checkpoint.hpp` only converts
its original programme, seed, selected ordinals, endpoint and stopped
marker into a replay-validated transport representation; restoring uses
the original reference scan and indexed owner. The two direct execution
paths use the same signed Counter. No additional computational semantics
are introduced by the checkpoint layer.

Run the complete local referee and separate-process CLI campaign:
```sh
bash fracdash-impl/native/check_native_continuation.sh
```

The native CLI (`hf_run.cpp`, C++20, Linux) accepts
`init tape|frac checkpoint seed-file`, `resume tape|frac checkpoint budget`,
and `verify tape|frac checkpoint`. It reports observation clock, actual
halt or live prefix, observations added and observed rate. One resume
invocation publishes one checkpoint; bound the budget to the desired
checkpoint interval. The observation clock includes the no-rule halt
attempt, and is not a source CM2 macro clock. The acceptance runner
contains literal seed file examples.

Checkpoint v36901 is decimal unsigned tokens separated by whitespace:
kind (1 tape, 2 fractions), programme, seed, path length and original
ordinals, endpoint, stopped flag. Seed files omit version/kind and
everything after seed. A trit vector is its length followed by trits
encoded as 0/1/2 for -1/0/+1; a Counter is such a vector with canonical
leading +1 or empty zero. Tape rows have 3 slots in -1/0/+1 order, each a
presence flag followed, if present, by target Counter, written trit and
direction (0 left, 1 stay, 2 right). Tape state is control Counter, left
vector, scanned trit, right vector (left/right vectors store nearest at
back). Fraction rules are source and target size_t addresses, source and
target phase (0 boundary, 1 first, 2 second), effect (0 keep, 1 grow A,
2 grow B, 3 take A, 4 take B). Fraction state is pc, phase, Counter A,
Counter B. Literal fraction equivalence only applies to certified
compiled rule lists; arbitrary raw rule inputs are not automatically such
a compiler certificate.

Reads replay from seed, compare ordinals, endpoint and stop status;
malformed tokens, wrong versions/types, impossible paths and invalid
counter encodings are refused. This is consistency validation, not a
signature or authentication of programme provenance. For Linux disk
publication use a private directory and one writer: exclusive same-dir
temp, file fsync, rename, directory fsync. The implementation has not been
tested against actual power loss. A directory-sync failure is reported
even if the rename already succeeded. No stale temp is silently replaced.

Current costs: full prefix replay on load/save, full tape transport
copies, text serialization and a bounded reader (10M aggregate declared
elements); physical memory/address limits apply. No general performance
or asymptotic improvement claim. Native typed-state, LLVM/Blaze, GPU and
external FRACDASH satellite integration remain separate. No Agda kernel
check was performed. Receipt:
`scripts/receipts/hyperfabric_native_continuation_20261201.json`.
