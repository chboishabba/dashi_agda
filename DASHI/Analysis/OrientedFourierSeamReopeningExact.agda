module DASHI.Analysis.OrientedFourierSeamReopeningExact where

-- Source reuse: HalfChartNineRingQuotientExact and CoarseFineRelativeFibreExact.
-- The seam receipt is necessary only at the glued endpoint. This is a
-- carrier reopening theorem, not a physical Hamiltonian or Monster action.
open import DASHI.Core.Prelude
import DASHI.Biology.HalfChartNineRingQuotientExact as H
import DASHI.Core.CoarseFineRelativeFibreExact as F

receipt : H.Unfolded10 → H.Orientation2
receipt H.d0 = H.direct
receipt H.d1 = H.direct
receipt H.d2 = H.direct
receipt H.d3 = H.direct
receipt H.d4 = H.direct
receipt H.r0 = H.reflected
receipt H.r1 = H.direct
receipt H.r2 = H.direct
receipt H.r3 = H.direct
receipt H.r4 = H.direct

reopen : H.Quotient9 → H.Orientation2 → H.Unfolded10
reopen H.glued0 H.direct = H.d0
reopen H.glued0 H.reflected = H.r0
reopen H.direct1 _ = H.d1
reopen H.direct2 _ = H.d2
reopen H.direct3 _ = H.d3
reopen H.direct4 _ = H.d4
reopen H.reflected1 _ = H.r1
reopen H.reflected2 _ = H.r2
reopen H.reflected3 _ = H.r3
reopen H.reflected4 _ = H.r4

reopenExact : (x : H.Unfolded10) → reopen (H.quotient x) (receipt x) ≡ x
reopenExact H.d0 = refl
reopenExact H.d1 = refl
reopenExact H.d2 = refl
reopenExact H.d3 = refl
reopenExact H.d4 = refl
reopenExact H.r0 = refl
reopenExact H.r1 = refl
reopenExact H.r2 = refl
reopenExact H.r3 = refl
reopenExact H.r4 = refl

seamReopening : F.CoarseFineReopening H.Unfolded10
seamReopening = F.coarseFineReopening H.Quotient9 H.Orientation2 H.quotient receipt reopen reopenExact

seamNotInjective : H.d0 ≡ H.r0 → ⊥
seamNotInjective ()
