module DASHI.Mathematics.CrossPollination.PleccativeRawConvolutionDivisionExact where

-- Same 27 raw directional triples, ORIGINAL Griess F3 arithmetic.
-- This is group-ring convolution, not the selected GF27 field product.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥; ⊥-elim)
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as C
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F

Point : Set
Point = C.Ternary27Point

one : Point
one = C.ternary27Point S.sspPosOne S.sspZero S.sspZero

sum3 : S.SSPTrit → S.SSPTrit → S.SSPTrit → S.SSPTrit
sum3 a b c = F.add3 (F.add3 a b) c

augmentation : Point → S.SSPTrit
augmentation (C.ternary27Point a b c) = sum3 a b c

conv : Point → Point → Point
conv (C.ternary27Point a b c) (C.ternary27Point d e f) =
  C.ternary27Point
    (sum3 (F.mul3 a d) (F.mul3 b f) (F.mul3 c e))
    (sum3 (F.mul3 a e) (F.mul3 b d) (F.mul3 c f))
    (sum3 (F.mul3 a f) (F.mul3 b e) (F.mul3 c d))

scale : S.SSPTrit → Point → Point
scale s (C.ternary27Point a b c) =
  C.ternary27Point (F.mul3 s a) (F.mul3 s b) (F.mul3 s c)

cubeAugmentation : ∀ x → conv x (conv x x) ≡ scale (augmentation x) one
cubeAugmentation (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
cubeAugmentation (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

UnitGuard : Point → Set
UnitGuard x = augmentation x ≡ S.sspZero → ⊥

inverse : Point → Point
inverse x = scale (augmentation x) (conv x x)

inverseRight : ∀ x → UnitGuard x → conv x (inverse x) ≡ one
inverseRight (C.ternary27Point S.sspZero S.sspZero S.sspZero) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) nz = refl
inverseRight (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) nz = refl
inverseRight (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) nz = refl
inverseRight (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) nz = refl
inverseRight (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) nz = refl
inverseRight (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) nz = refl
inverseRight (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) nz = refl
inverseRight (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) nz = refl
inverseRight (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) nz = refl
inverseRight (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) nz = refl
inverseRight (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) nz = refl
inverseRight (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) nz = refl
inverseRight (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) nz = refl
inverseRight (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) nz = refl
inverseRight (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) nz = ⊥-elim (nz refl)
inverseRight (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) nz = refl
inverseRight (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) nz = refl
inverseRight (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) nz = refl
inverseRight (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) nz = refl
inverseRight (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) nz = ⊥-elim (nz refl)

inverseLeft : ∀ x → UnitGuard x → conv (inverse x) x ≡ one
inverseLeft (C.ternary27Point S.sspZero S.sspZero S.sspZero) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) nz = refl
inverseLeft (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) nz = refl
inverseLeft (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) nz = refl
inverseLeft (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) nz = refl
inverseLeft (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) nz = refl
inverseLeft (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) nz = refl
inverseLeft (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) nz = refl
inverseLeft (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) nz = refl
inverseLeft (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) nz = refl
inverseLeft (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) nz = refl
inverseLeft (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) nz = refl
inverseLeft (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) nz = refl
inverseLeft (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) nz = refl
inverseLeft (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) nz = refl
inverseLeft (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) nz = ⊥-elim (nz refl)
inverseLeft (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) nz = refl
inverseLeft (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) nz = refl
inverseLeft (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) nz = refl
inverseLeft (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) nz = refl
inverseLeft (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) nz = ⊥-elim (nz refl)

-- The cyclic syntheses and all three nonzero-constant examples are
-- kept separate from GF27 multiplicative units.
