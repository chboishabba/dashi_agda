# Restart-safe proof acquisition and dependency graph union — 7 December 2026

Johl Brown / DASHI integration. Classical Pocklington criterion, Fermat,
strong Miller witnesses, topological dependency graphs and POSIX atomic
file publication are prior art. Existing GMP and original
grh_pocklington_gmp.c arithmetic owners preserved. Public arithmetic only.
No claim of arbitrary-factor recovery, cryptographic key generation,
constant-time execution or new primality theorem.

## Bounded certificate dependency acquisition

For a candidate n, recursively collect candidate factors of n-1 by
bounded trial division. Retain their complete multiplicities while
the product F has not yet exceeded sqrt(n); stop when F^2>n.
An unprocessed remaining cofactor may be proposed as a dependency
but is never assumed prime. Dependencies are strictly smaller
than their parent; duplicate labels are collected only once.
Sort all labels by numerical value, so all dependencies precede
their parent. For each label construct the original Pocklington
factor plan from already admitted nodes and call the existing
dashi_pock_append, which checks the actual factor product and
searches for the existing modular witnesses. Final verification
is required and the last node must be the original target.
Therefore every positive result is an unconditional Pocklington
certificate by induction, even if the acquisition heuristic
proposed a composite dependency. Failure is incomplete, not
proof of compositeness. Discovery is fresh; cross-query reuse
of dependency discovery, general factorization, ECPP and better
heuristics are not supplied. The trial budget counts divisor
probes in the collection phase, not witness work, GMP cost
or wall time; depth <=64, trial limit <=65536, original node,
factor, bit and witness caps retained.

## Canonical restart frame and independent scope

DPR1 contains a four-byte magic, canonical unsigned big-endian
length-prefixed integers q,a,lo,hi, a bounded node count and
sorted Pocklington DAG (each label, factor count and factor
child/exponent/witness triplets), then a bounded receipt count
and the actual candidate receipts. Lengths and small numeric
fields are unsigned big-endian 32-bit; integers have no leading
zero and zero has length zero. Witnesses in this frame fit u32.
Bounds: 4 MiB, 8192 receipt records, original 4096-bit integer,
512-node and 64-factor limits. The expected scope is supplied
independently of the file. No cursor or count is serialized.
The encoder is a framing operation, not an admission of
every supplied record; the replay is the authoritative gate.

The verifier decodes fresh owned GMP values, verifies the
original DAG once, reconstructs first candidate from the
original strict interval and residue, then checks every
candidate in order. A prime is admitted only when its node
matches the expected candidate exactly. A nontrivial divisor
or a failed strong witness admits a composite. For odd prime
n, writing n-1=2^s d with d odd, Fermat forces a^(2^s d)=1,
and the first occurrence of 1 is either initial or preceded
by -1 because a prime field has only the two square roots of
1. Thus a failed strong test refutes primality unconditionally.
Positive strong passes are never accepted as prime evidence.
Every accepted receipt advances exactly one candidate, and
count increases exactly on prime receipts; induction on the
record list establishes the exact prefix invariant. EOF is
required, and malformed, incomplete or out-of-scope input
publishes no state. Exact count remains unavailable if the
reconstructed progression is live.

## Local publication and rollback policy

The POSIX helper verifies the entire candidate transcript,
compares its reconstructed prefix length with a caller-supplied
minimum, writes a same-directory mkstemp file, fsyncs it,
renames atomically and fsyncs the parent directory. Refusal
before rename preserves the existing checkpoint. A failed
parent fsync after rename is reported separately as renamed
but durability uncertain. Load rejects nonregular files,
final symlinks, oversized files, extra bytes, invalid proof
and prefixes shorter than the independently retained minimum.
Single writer and trusted stable directory/path required;
no hostile directory race protection, locking, signed anchor
or multiwriter policy. An old valid prefix is mathematically
valid; rollback prevention needs an independent minimum anchor.
The tests execute file publish/reopen on the local filesystem,
not a power-loss fault injection or independent process crash.

## Dependency union and exact continuation

To extend a saved prefix with a newly acquired prime proof,
first replay the existing bytes and independently verify the
extra DAG. Form the sorted union of labels, identifying equal
prime labels. For each distinct label keep the old proof if
present, otherwise the new proof. Each source has strictly
increasing labels; hence each child is smaller than its
parent and has already received a union index. Remap each
child through its source-to-union index map. For a shared
label both maps point at the same union node, so replacing
its proof preserves the exact prime represented by every
reference. The remapped graph is again checked by the original
Pocklington verifier. Rewrite the existing prime receipts
with the old-to-union root map, retaining all other evidence
and the identical candidate sequence. Append exactly one
new receipt for the reconstructed next candidate, with the
selected new root mapped when necessary. Replay the entire
new transcript and check exact increment of prefix and prime
count. Only then copy new bytes to caller output, allowing
in-place aliasing; refusal leaves the output and used length
unchanged. This is a full snapshot rewrite/replay, not an
incremental authenticated log or asymptotically cheap restart.
The saved bytes contain certificates and receipts, not
a trusted foreign memory representation.

## Native execution receipt

Parent 463365c7. Latest #1582 head 15351b7f changed-path
inventory reviewed for ordered residual histories; no
Loewner-specific mathematics imported. Existing dependency
reconstructed locally and hash checked:
grh_pocklington_gmp.c 8abd498a94ebb5787baff4238203b76af8e97488.

GCC Debian 14.2.0-19, GMP 6.3.0. Each new source compiled
with -std=c11 -O2 -Wall -Wextra -Werror and independently
with -O1 -g -Wall -Wextra -Werror -fsanitize=undefined
-fno-sanitize-recover=all, linked -lgmp; each execution
bounded by timeout 90. All four executed runs pass.

grh_pocklington_restart.c commit 5b5427cf, exact executed
and Git readback blob 9143cb9a7520177ab49f6649d21d112ff7c55676:
PASS primes=168 refusals=831 wide_dependencies=4
prefix_replays=3 truncated=129 strong_replay=1
invalid_controls=6 disk_controls=6.
Independent trial oracle for every n=2..1000. Automatically
discovered four-node certificate for 8301034833169298227219
(73 bits), and separate certificate for 461168601842738790401
(69 bits) using only trial limit 2. Zero trial budget refused
on the wide dependency fixture. All three complete prefixes
of the wide two-candidate progression (zero, one, two records)
replayed; all 129 strict byte truncations of complete frame
refused. Wrong magic, trailing byte, wrong scope, wrong prime
root, false divisor and false strong-reject receipt refused.
Correct base-2 strong reject independently replayed for the
wide composite. Disk checks include actual file publish/load,
refusal of older prefix under a retained minimum, previous
file preservation and explicit rollback detection. No actual
crash or power-failure simulation.

grh_pocklington_resume.c commit b6f3f978, exact executed
and Git readback blob 8cf8253909b84b0c95c224c5ba87e1d8bba4f717:
PASS resumed_candidates=2 total_candidates=3 prime_count=2
merged_nodes=5 remapped_root=3 refusals=5.
Actual file saved at the first candidate 7, reopened from
bytes, extended with strong reject for 9 and an independently
discovered certificate for 11. Merge [2,3,7] and [2,5,11]
to [2,3,5,7,11]; old prime-7 root changes from index 2 to
3, exact count remains two after exhaustion. Refuse skipped
candidate, unavailable certificate, too-short prefix against
anchor, too-small output and extension after exhaustion.
In-place output and byte-preserving refusal exercised.
Final checkpoint published and reloaded under minimum 3.

Remaining: bounded general factor acquisition and reuse across
targets, scalable checkpoint compaction/incremental verification,
trusted durable rollback anchor, process/crash and fuzz acceptance,
stable ABI; dynamic auxiliary fields and optimized Fourier,
EP source-bound admission, formal replay/native refinement,
matched wall-clock benchmarks. No Lean or Agda executable on
PATH; ordinary proof bodies above are not kernel receipts.
No CI, merge or cryptographic deployment.
