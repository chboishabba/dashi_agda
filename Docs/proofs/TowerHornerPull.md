# One decimal floor and a separate finite fibre experiment

19 December 2026 · Johl Brown / DASHI research direction and synthesis.
Base [0eced8a8](https://github.com/chboishabba/dashi_agda/commit/0eced8a8437a6d93d8d037240017019873490204).
Brown proposed the cross-domain comparison and fusion. No priority or external speed record is claimed.

## What is fused

The [Paper 9 manuscript](../papers/drafts/Paper9ExactCMModularJetCertificates.md),
[Horner note](Paper9FactorialHornerSuffixAndFiniteSeparation20261201.md) and
[whole-system roadmap](../roadmaps/Paper9WholeSystemClosure20261201.md) distinguish
the classical D. and G. Chudnovsky series (see also [Milla](https://arxiv.org/abs/1809.00533)),
JMD architecture, DASHI endpoint work, independent replay and publication.
The consolidated harness compares several implementations. Its in-place arm already
uses one series. Shared endpoints and residual tests have prior art here in
check_pi_gmp_codec_memory.cpp, check_pi_gmp_quotient_residual.cpp and native replay.

[This candidate](../../scripts/pi_fused_floor.cpp) combines a reduced leaf, a single
outward-rounded denominator box, a decimal-scaled integer root and one quotient
with remainder. It computes the floor and returns its decimal SHA-256 for comparison.
It does not emit the production proof bundle. The following argument assumes the
classical identity and the alternating-series enclosure used by the reference.

Cancel 24 in each nonzero leaf P,Q and scale its T accordingly. The rational ratio
and hence the split sum are unchanged. For split (P,Q,T) and next leaf (p,q,t),
the adjacent sums have numerators Tq and Tq+Pt over Qq. Order them by sign and
divide all three integers by the same power of two, rounding outwards. Write
the denominator interval as [u,u+e] and numerator interval as [a,b].
All lower endpoints are positive. With g guard bits set

    R = floor(sqrt(10005 (426880 × 10^d × 2^g)^2))
    L = a × 2^g, W = (b-a) × 2^g
    R u / (L+W) ≤ π × 10^d ≤ (R+1)(u+e) / L.

Divide Ru = y(L+W)+r with 0 ≤ r < L+W. The upper endpoint is strictly
below y+1 exactly when

    r + R e + u + e + y W < L.

This test keeps every lost bit covered. Term count and retained bit length
only plan work. An inconclusive test increases precision and terms, then
refuses after four attempts. The scaled root is recomputed on retry.
The suffix experiment below cannot replace this real interval test.

## Reproduction

From the repository root on Linux with GMP, OpenSSL, g++ and Python 3.10+ run

    python3 scripts/check_pi_fused_floor.py --large
    python3 scripts/check_pi_fused_oracle.py
    python3 scripts/check_pnp_tower_horner_pull.py

[Paired timings](../receipts/PiFusedFloor20261219.json) on AMD EPYC 9V74,
one process at a time, same compiler flags and alternating order. Each child
reports one internal time including decimal conversion and hashing, excluding
process startup, independent replay and publication. Four trials per arm through
one million places, two at each larger size. Peak RSS is the Linux child high
water mark. The [earlier consolidated run](../receipts/TowerHornerGMP20261218.json)
is separate and supplies no denominator for these ratios.

| Decimal places | In-place median ms | Fused median ms | Ratio |
|---:|---:|---:|---:|
|10,000|3.01|2.01|1.50|
|100,000|45.29|23.27|1.95|
|500,000|301.24|183.46|1.64|
|1,000,000|747.90|443.24|1.69|
|5,000,000|5388.69|3321.36|1.62|
|10,000,000|12132.87|8101.52|1.50|

All 40 timed hashes matched the pinned expectations. Another 71 small inputs
matched the reference. The independent oracle uses John Machin's 1706 formula
16 atan(1/5) − 4 atan(1/239) for π, enclosing each alternating term and its
remainder with integers. All 105 cases through 4,000 places passed and a
deliberately short one-term enclosure refused. These checks do not establish
an Agda proof of the analytic identity or a comparison against external software.

## Which information survives a pull

The [finite reference](../../scripts/check_pnp_tower_horner_pull.py) uses the
original normalized Horner numerator with C = 640320³, plus an optional
synthetic additive digit x per step. Zero recovers the Paper 9 recurrence.
Legendre valuations and a table of factorial units modulo 9^k charge 9^k entries.
Since v₃(C)=3, the last r=ceil(2k/3) terms suffice modulo 9^k. For independent
digits and length at least r, changing just the earliest retained digit from
zero to one changes the answer by C^(r−1), nonzero modulo 9^k. This proves
minimal suffix length for this family, not for an arbitrary consumer.

At k=3 the [self-indexed carrier](../../DASHI/Biology/SelfIndexingHyperfabricTetrationExact.agda)
has a level with 9^9 addresses and 9^(9^9) possible fields. Given indexed
access, two reads suffice. Across 81 digit pairs a decoder using only the last
digit gets at most 9 correct. Both digits give 81. No full field was built.
An ordered quaternion product distinguishes two histories with identical
suffix observations. The cyclic i,j,k bracket examples reuse the SU(2) logic
in [BalabanSU2LieBracket](../../DASHI/Physics/YangMills/BalabanSU2LieBracket.agda)
and [SU2AdjointGenericInstance](../../DASHI/Physics/YangMills/SU2AdjointGenericInstance.agda).
See [the earlier attribution and counterexample](SignedGliderReturn.md).

Following [the joint-row price work](https://github.com/chboishabba/dashi_agda/blob/759fb4d82bf87aa8921621650b42a4ae34f87d1b/Docs/proofs/PNPJointRowPriceDescent20261215.md),
restrict histories to allowed permutations and set each digit to its column
modulo nine. Enumerate ordered suffixes and check joint extension by augmenting
paths on remaining rows before keeping one witness per output. Failed attempts
cost work too. For fixed k this requires at most O(n^r) suffixes with O(n³)
matching per suffix plus table, input and arithmetic costs. No unrestricted
SAT reduction follows. [Checks](../receipts/TowerHornerPull20261218.json)
include 2,565 literal comparisons, 140 exhaustive small incidence comparisons,
and a dense n=20 case with 380 attempts, 110,094 edge visits and 81 outputs.
Each dense suffix represents 18! histories. This is factorial multiplicity
relative to listing permutations, with no runtime lower bound on other methods.

[Agda source](../../DASHI/ArithmeticGeometry/TowerHornerPullExact.agda) connects
FactorsThrough and the affine law under an explicit prefix-erasure hypothesis.
The budget also requires a paid trace. Neither premise is supplied by timing.
Kernel check pending, no local Agda installation.

## Throughput accounting

Original Leech-LILA credit belongs to Anatolii Kornienko. The x369 comparison
uses the [DASHI geometry plan](https://github.com/chboishabba/LeechTransformer/blob/c2d600ac2a7878d75886c67294bd8dcac328e167/docs/X369_GEOMETRY_MAXCUT_20261218.md)
and [archived measurements](https://github.com/chboishabba/LeechTransformer/blob/b9f077eb19be32097411abfd4d63d5eaefc3a0a3/train_logs/x369_rx580_throughput_receipts_20261218.md).
Run the following with LOG pointing to train_logs at that commit in Bash.

    python3 scripts/audit_x369_tower_rates.py "$LOG"/x369_{resident_h2,resident_h45,round19_train,round19_base}_summary.json

The raw H2 and Round 19 training wall rates are 13,655,046 and 2,076,284
transitions/s rounded. H4.5 records 843,152 wall transitions/s and 156,759
generated tokens/s under device timing. Round 19 base generation is 7,923
tokens/s. These are recomputations from recorded times, without a hardware
rerun. To measure a scaling law, vary size under equal output, quality and
hardware while charging construction, misses, transfers and verification.
