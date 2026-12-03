# World iris / DASHI hyperfabric comparison — 2026-12-04

## Attribution and scope
- Daugman, How Iris Recognition Works, IEEE TCSVT 14 (2004), 21–30, doi:10.1109/TCSVT.2003.818350: iris phase, masks, fractional Hamming distance, cyclic alignment.
- Bloemen, Gillespie, Kales, Sippl, Walch, Large-Scale MPC (2024), https://arxiv.org/html/2405.04463v2, §§3–5 and appendix B: masked bit (-1,0,1), signed dot-product reduction, sharing, secure comparisons and GPU architecture. Their ternary arithmetic is prior art, not a DASHI invention. https://github.com/worldcoin/iris-mpc is the implementation reference; no production revision pinned yet.
- Shamir (1979), Yao (1982), ABY3 (Mohassel and Rindal, 2018) retain their respective foundational provenance.
- DASHI native owners (master blobs inspected): SSPTritCarrier 633ac129a3d17154ec2c73305022af60cfb97fa2; BinaryBalancedTernarySubcarrierExact c9ade4f43191c2790f62230c805e95d29e2e36e6; Base369Ternary27HypervoxelFabricGeometryExact eabb5876f391abc285d042a789ab4a29fc6b82b0; Base369InteractionAntipodalFibreExact e3cf1fd264ecf56713dda8db47e29989c5cb3ae2; JPlusOne369FibreCarryHyperformalismExact 91d4d43343d7dfc9a83cd78050318d9028dc3247; JInvariantLambdaCyclotomicParityExact e441985512497cdfae03b76513cae9651f756691.
- JMDDASHIThreeCResidualWeldExact 8b0fef51ecf2c8ab2f4a4669a44c7827671bba86 explicitly credits JMD 3C centralizer/North Star, DASHI doubled ternary orbit/residual 54, joint cyclic character synthesis. No biometric, Monster/VOA, Eisenstein or cryptographic ownership transfer. No numerical coincidence promoted.
- New contribution here is interoperability, orientation non-descent, and a proposed refinement contract, not a new iris recognition or MPC protocol.

## Whole geometry
World's bit convention is opposite the existing DASHI binary embedding: use embedBit(boolComplement(bit)) on valid coordinates, zero otherwise. Quotient invalid bits, not valid signs. On paired equal-length streams (M,D,S) is common support, masked XOR count and integer dot. S+2D=M. Score addition is the concatenation observer; native 27/729/19683 state carriers correspond to 3/6/9 coordinate blocks. 12800=1422*9+2; seven zero padding coordinates leave all three score components unchanged. Existing antipodal quotient provides same-observation/different-score witness: all-positive nine coordinates versus first-block flip give scores (9,0,9) and (9,3,3) with the same block-orientation quotient. Thus neither sign nor valid support may be erased in a matching backend.

Strict predicate for 0<=a<=b, b>0: M>0 and bD<aM, equivalently M>0 and bS>(b-2a)M. Reject M=0; a production minimum support/normalization/threshold policy is a separate adapter. Masked normalized dissimilarity need not be a metric: x=(1,0,1), y=(1,1,0), z=(0,1,-1) give d(x,y)=d(y,z)=0, d(x,z)=1. Rotations are coordinate permutations of the physical angular axis, applied to code AND mask; the 31 offsets in the paper need not form a group. Do not identify them with C3, S3, or arbitrary digit rotation.

## J+1 / coarse-to-fine contract
Let F=aM-bD. Unexamined k coordinates each contribute one of 0, a, a-b; hence F_partial-k(b-a)<=F_full<=F_partial+ka. Lower>0 certifies a strict match (positive overlap follows); upper<=0 certifies no match. Otherwise retain the partial score and refine the remaining aligned coordinates. If minimum overlap is imposed, track its bounds separately. Known supports give tighter intervals. This is a deterministic correctness bound, not an efficiency or privacy theorem: worst case examines every coordinate, and data-dependent branching, memory access, rotation selection or disclosed partial scores can leak. Any private backend needs oblivious or simulator-proven equivalent scheduling. No actual biometrics needed for tests.

For a fixed query, (M,D) is sufficient for a single comparison; (M,S) is equivalent given parity and valid score constraints. Neither recovers the original template or the full rotation response. A reusable template cannot be replaced by its scalar norm or fixed-query score. Global orientation quotient also fails; preserve the fibre only inside the private trust boundary. A complete cyclic correlation may be expressed by convolution/DFT; integer NTT/CRT must prove exact signed lift, padding, angular-axis layout and wraparound, and use both code and mask channels. A 31-shift direct baseline may be cheaper. No automatic ternary/Eisenstein arithmetic acceleration or World production compatibility.

## P0 ledger (source vs acceptance)
| gate | current status | remaining exact payment |
| --- | --- | --- |
| P0.1 source attribution | inspected above | pin production revision and actual matching policy |
| P0.2 local/stream arithmetic | Agda source written | local kernel acceptance; independent raw mask and XOR transport |
| P0.3 27/729/19683 consumers | Agda source written | kernel acceptance; explicit stream/block reassembly and padding theorem |
| P0.4 orientation non-descent | native witness consumed in Agda | kernel acceptance; arbitrary-query sufficiency boundary |
| P0.5 threshold | strict predicate written, algebra derived | kernel-checked cross-multiplication equivalence, score ranges, min overlap and exact signed modular lift |
| P0.6 rotational transport | specification | physical angular layout, simultaneous code/mask permutation, source rotation list and two-eye membership policy |
| P0.7 J+1 certificate | inequality derived, synthetic fixtures | kernel theorem for interval completion, retained residual/rechart consumer, worst-case and leakage boundaries |
| P0.8 native execution | open | Rust reference and differential synthetic fixtures against pinned upstream; GPU-native reduction only after correctness, compare packed/bitwise and published MPC baseline |
| P0.9 MPC | open | security-preserving adapter to existing protocol, ring representation/range proof, simulator or composition proof, transcript/access/abort and leakage policy; no raw reveal or new production biometric dataset |
| P0.10 acceptance | open | local Agda kernel, Rust CPU/GPU, synthetic-only differential and end-to-end MPC correctness/security review; no CI reliance or live identity integration |

Published source benchmark (2024): 690k comparisons/s single CPU core; 4.29 billion/s with three parties each using eight H100s. These are authors' results, not DASHI benchmarks. No speedup, false-match/false-nonmatch improvement, uniqueness guarantee or production security established. Semihonest honest-majority assumptions in the cited paper cannot be silently upgraded.

Local acceptance target: agda -i . DASHI/Crypto/WorldIrisHyperformalMaskedComparisonExact.agda (use repository pinned Agda/stdlib environment). Independent synthetic Python oracle is not an Agda or Rust run. No CI requested; no real biometric data. 
