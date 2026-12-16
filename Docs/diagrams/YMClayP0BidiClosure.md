# P.408 P0 bidi closure diagram

The accompanying [PlantUML source](YMClayP0BidiClosure.puml) shows the
route-neutral intermediate introduced by
[`BalabanBidiPhysicalTransferGapExact.agda`](../../DASHI/Physics/YangMills/BalabanBidiPhysicalTransferGapExact.agda).

It is intentionally plain-language: the forward route may vary, but the
physical witness, cutoff family, marks, normalization, and common floor must
remain the same when entering the intermediate. The intermediate then exposes
both the forward floor consumed by the mass-gap master and the backward
pullback obligations consumed by the transfer receiver.

The diagram is an architectural proof aid, not a physical certificate. The
forward floor remains conditional until an actual same-family estimate inhabits
it.
