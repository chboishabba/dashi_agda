# P.408 P0 bidi closure diagram

The accompanying [PlantUML source](YMClayP0BidiClosure.puml) shows the
route-neutral intermediate introduced by
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda).

It is intentionally plain-language: the forward route may vary, but the
physical witness, cutoff family, marks, normalization, and common floor must
remain the same when entering the intermediate. The intermediate then exposes
both the forward floor consumed by the mass-gap master and the backward
pullback obligations consumed by the transfer receiver.

The terminal-minus-loss route is shown explicitly because it is the first
non-CSK10 route with a concrete remaining weld: its scalar total loss must be
identified with the literal list-valued pullback loss on the same terminal and
physical gap.

The GB3 branch is now shown separately. Its existing same-witness dual gives
the ordered chain `mᵀ C†m ≤ ||g_J||² ≤ E`; the missing physical theorem is the
left-hand visibility bound on the same marked normalization. This keeps the
receiver and the producer visibly distinct.

The geometric-dual branch makes that producer obligation constructive in the
right coordinates: one same-witness dual pairing must see at least `aD`, its
projected squared cost must stay below `KD`, and the finite-dimensional
Cauchy/Gram comparison then yields a reserve of order `a²D/K`. The new Agda
contract retains the literal Gram object and normalization; it does not assert
that the Wilson family already supplies the dual vector or the uniform
constants.

The signed-response bridge is also explicit. The M+epsilon compiler first
produces a common floor for the signed response; a route-specific identification
must then prove that this response is the literal physical gap before the
shared middle can expose `forwardFloorAt`. This is the exact boundary where
TB3, GB3, or direct P.408 physics must enter.

The OD3/OD4 overlap-residual branch is also explicit as a separate producer.
Its projected two-pin residual is nonnegative and its exact finite-cutoff
identities place it between the literal reserve and the signed physical
response. The remaining physical estimate is isolated to one visibility
inequality: the projected residual must see a uniform fraction of the actual
`M+epsilon` normalization on the ordered family. The branch carries the same
terminal/list receiver, so it is a genuine bidi lane rather than a
forward-only diagnostic.

The diagram is an architectural proof aid, not a physical certificate. The
forward floor remains conditional until an actual same-family estimate inhabits
it.
