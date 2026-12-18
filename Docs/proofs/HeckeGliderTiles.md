# The Hecke ladder and a recursive local verifier

18 December 2026. DASHI extension of [9e1c1dfc](https://github.com/chboishabba/dashi_agda/commit/9e1c1dfc881a6c97dfeca0c8560046275f11087a)
motivated by the two supplied Hecke and recursive DAWG diagrams.

## Reproduce

From the repository root run

    python3 scripts/check_hecke_glider_tiles.py
    node scripts/check_recursive_hecke_tiles.mjs
    DASHI_NO_TMUX=1 scripts/run_agda29_parallel_check.sh DASHI/ArithmeticGeometry/HeckeGliderTilesExact.agda

Python and Node 24 passed. The Agda wrapper stopped before checking because
Agda and Nix were absent. The [Agda source](../../DASHI/ArithmeticGeometry/HeckeGliderTilesExact.agda)
covers finite Delta equalities, a Fricke row and four representative pairs.
The full enumeration and worker checks are separate executable evidence.

## Which multiplication?

[RamanujanTauHecke23Exact](../../DASHI/Moonshine/RamanujanTauHecke23Exact.agda)
already gives 2,3,6,9,12,27. See Miyake, Modular Forms,
[DOI](https://doi.org/10.1007/3-540-29593-3) and
[Newton §5](https://people.maths.ox.ac.uk/newton/lec1.pdf#page=37).
At level one and weight 12 the product is the sum of d¹¹ T_(mn/d²)
over divisors d of gcd(m,n). The two columns below reach the same
indexed operator only after subtracting the indicated correction.

| Index | Coprime product | Sequential construction | Delta eigenvalue |
|---:|---|---|---:|
| 6 | T₂ T₃ | T₆ | −6048 |
| 12 | T₄ T₃ | T₂ T₆ − 2048 T₃ | −370944 |
| 36 | T₄ T₉ | T₃ T₁₂ − 177147 T₄ | 167282496 |
| 72 | T₈ T₉ | T₂ T₃₆ − 2048 T₁₈ | −9600560640 |

The [checker](../../scripts/check_hecke_glider_tiles.py) expands
q times the product of (1−q^j)^24 through q^864 independently. It checks
12 Fourier coefficients of each of the four eigen-equations. For all
144 ordered pairs of divisors of 72 it also checks the positive character
T_n ↦ σ₁₁(n), the sum of eleventh powers of divisors. Multiplicativity
for Hecke convolution follows prime by prime by multiplying the geometric
sums and grouping by the common exponent removed. This is a nonnegative
character on the formal positive Hecke basis with coefficientwise order.
Delta is signed. Neither calculation identifies an unspecified ATG spectrum.

## Which observation suffices?

For mn=72 the gcd can only be 1,2,3,6. The Hecke formula proves that
(mn,gcd) determines the formal product. The d terms have distinct
indices, so their support recovers the divisor set and hence its maximum.
The Delta readout still separates all four cases here.

| Representative | gcd | τ(m)τ(n) |
|---|---:|---:|
| 8 × 9 | 1 | −9600560640 |
| 2 × 36 | 2 | −4014779904 |
| 3 × 24 | 3 | 5364817920 |
| 6 × 12 | 6 | 2243469312 |

All twelve ordered pairs are checked. Four labels are necessary and
sufficient at this fixed product. This concerns a different consumer from
[one-step predecessor recovery](GliderConsumer.md). The Agda file reuses
the original factorisation, PNP epoch and TOE section via GliderConsumerExact.Weld.

## The register modification

Use the original [GL1 chart](GliderShtuka.md) and its actual polynomial
register M. Multiplying by M(6), M(2), M(3), M(2) over the four ticks gives
M(6), M(12), M(36), M(72). These polynomials are fixed by coefficient
Frobenius. The clock therefore reaches (2,4,4) independently. For a pair
of registers, enumerate all common exponent subvectors d and divide
M(m)M(n) by M(d)². Keep each resulting section with its integer weight
d¹¹ in a formal sum. Reducing weights inside the characteristic-two
field would lose the even corrections. Unique factorisation gives the
termwise inverse. This transports a labelled algebra through the chosen
encoding. No canonical modular-curve to Drinfeld correspondence or
absolute Shtuka construction is assumed.

## Why 71 occurs

[PrimeFrickeGenusControlExact](../../DASHI/Moonshine/PrimeFrickeGenusControlExact.agda)
owns the genus table. See [Ogg](https://celebratio.org/Ogg_AP/article/1157/)
and [Duncan and Ono](https://doi.org/10.1016/j.jnt.2015.06.001).
The checker enumerates reduced primitive positive definite quadratic
forms for discriminants −4p and, when valid, −p. For odd primes below
100 it recovers the odd SSP15 list by genus zero. At 71 it obtains
g₀=6, class numbers 7 and 7, fourteen fixed points and quotient genus 0.
The shift n−1 hits 5,11,35,71. In particular 35 is composite.

Independently, [Sutherland's lattice convention](https://math.mit.edu/classes/18.783/2022/LectureSlides24.pdf#page=6)
counts index-p sublattices by lines modulo p. The 5040 nonzero vectors
modulo 71 give 72 lines of 70 vectors each. This explains 72 as the
degree at index 71. At index 72 the ordinary all-sublattice count
is σ₁(72)=195 by triangular normal form. The neighbouring indices
do not identify the operators or establish a Monster action.

## Recursive hosting boundary

[ReplicationCapabilityNonCollapseExact](../../DASHI/Interop/ReplicationCapabilityNonCollapseExact.agda)
separates replication from authority. The [local host](../../scripts/check_recursive_hecke_tiles.mjs)
uses [Node workers](https://nodejs.org/api/worker_threads.html), a fixed
WebAssembly i64 multiplier, and [raw CIDv1](https://docs.ipfs.tech/concepts/content-addressing/)
identifiers over AES-256-GCM encrypted data. The root pins the first CID.
Each package commits to its child. Each worker verifies its local row,
the previous register and the Hecke correction before spawning the same
host on the remaining suffix. The final worker receives compute only.
The host checks corruption, key mismatch, insufficient depth, denied spawn,
a wrong coefficient and an omitted correction.

Only trusted local code executes. The package chain is data, with one
ephemeral key shared by trusted workers. The rights list is an application
check, not process isolation. No network publishing, IPFS pinning, Cloudflare
deployment, external NORA registry, persistent key service or chat control
plane is involved. Local CIDs confer no proof or access authority.
