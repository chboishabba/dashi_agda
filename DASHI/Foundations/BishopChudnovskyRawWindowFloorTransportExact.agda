module DASHI.Foundations.BishopChudnovskyRawWindowFloorTransportExact where

-- SOURCE-WRITTEN / KERNEL PENDING.
-- Transport the original native raw rational windows to Machin pi
-- using the actual same-real theorem. A strict decimal bucket is then
-- an exact rational check, not a decimal hash or a floating comparison.
-- This does NOT identify arbitrary GMP cutoffs/root scales with rawWindow.
open import Agda.Builtin.Nat using (Nat)
open import Data.Integer.Base as Z using (ℤ; +_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
import Data.Rational.Unnormalised as Q
import Real as R
import RealProperties as P
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyRawCoordinateWeldExact as Raw
import DASHI.Foundations.BishopChudnovskyNativeRealExact as Native
import DASHI.Foundations.BishopMachinArctanConstructionExact as Machin

lower upper : Nat → Q.ℚᵘ
lower k = CH.lower (Raw.rawWindow k)
upper k = CH.upper (Raw.rawWindow k)

module From (sameReal : R._≃_ Native.chudnovskyReal Machin.bishopMachinPi) where
  lowerMember : ∀ k → R._≤_ (R._⋆ (lower k)) Machin.bishopMachinPi
  lowerMember k = P.≤-respʳ-≃ sameReal
    (P.≤-respˡ-≃ (P.≃-symm (P.⋆-cong (Raw.lowerCorrect k))) (Native.lowerMember k))

  upperMember : ∀ k → R._≤_ Machin.bishopMachinPi (R._⋆ (upper k))
  upperMember k = P.≤-respˡ-≃ sameReal
    (P.≤-respʳ-≃ (P.≃-symm (P.⋆-cong (Raw.upperCorrect k))) (Native.upperMember k))

  -- With scale = 10^digits this is exactly the strict decimal bucket.
  -- The upper endpoint must be STRICT, including the touching case.
  Bucket : Q.ℚᵘ → ℤ → Set
  Bucket scale x =
    R._≤_ (R._⋆ (x Q./ 1)) (R._*_ (R._⋆ scale) Machin.bishopMachinPi)
    × R._<_ (R._*_ (R._⋆ scale) Machin.bishopMachinPi)
             (R._⋆ (Z._+_ x (+ 1) Q./ 1))

  bucketFromRaw : ∀ k scale x → Q._<_ Q.0ℚᵘ scale →
    Q._≤_ (x Q./ 1) (scale Q.* lower k) →
    Q._<_ (scale Q.* upper k) (Z._+_ x (+ 1) Q./ 1) →
    Bucket scale x
  bucketFromRaw k scale x positive lo hi =
    let pos = P.p<q⇒p⋆<q⋆ Q.0ℚᵘ scale positive
        nn = P.0≤x⇒nonNegx (P.<⇒≤ pos)
    in P.≤-trans
      (P.≤-respʳ-≃ (P.⋆-distrib-* scale (lower k))
        (P.p≤q⇒p⋆≤q⋆ (x Q./ 1) (scale Q.* lower k) lo))
      (P.*-monoˡ-≤-nonNeg (lowerMember k) nn) ,
      P.≤-<-trans
        (P.*-monoˡ-≤-nonNeg (upperMember k) nn)
        (P.<-respˡ-≃ (P.⋆-distrib-* scale (upper k))
          (P.p<q⇒p⋆<q⋆ (scale Q.* upper k) (Z._+_ x (+ 1) Q./ 1) hi))
