module DASHI.Mathematics.CrossPollination.PleccativeIntegralSourceBridgeExact where

-- JMD/DASHI: the natural parity reflection uses the actual selected
-- rational Basrak/PolySign operation, not an unrelated magnitude model.
-- Source-written; kernel pending.
open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+N_; _*_ to _*N_)
open import DASHI.Core.Prelude using (_≡_; refl; cong; cong₂; sym; trans; subst; ⊥-elim; _×_; _,_)
open import Data.Product using (proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
open import Data.Rational.Properties using (_≤?_)
import Data.Rational.Properties as P
import Data.Rational.Tactic.RingSolver as Q
open import Relation.Nullary using (yes; no)
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Biology.EisensteinThreeSixSymmetryExact as Ph
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as B
import DASHI.Mathematics.CrossPollination.PleccativeIntegralParityReflectionExact as I

embed : Nat → ℚ
embed zero = 0ℚ
embed (suc n) = embed n + 1ℚ

addStep : ∀ (a b : ℚ) → (a + b) + 1ℚ ≡ (a + 1ℚ) + b
addStep = Q.solve-∀

embedAdd : ∀ m n → embed (m +N n) ≡ embed m + embed n
embedAdd zero n = sym (P.+-identityˡ (embed n))
embedAdd (suc m) n =
  trans (cong (λ x → x + 1ℚ) (embedAdd m n)) (addStep (embed m) (embed n))

mulStep : ∀ (a b : ℚ) → b + a * b ≡ (a + 1ℚ) * b
mulStep = Q.solve-∀

embedMul : ∀ m n → embed (m *N n) ≡ embed m * embed n
embedMul zero n = sym (P.*-zeroˡ (embed n))
embedMul (suc m) n =
  trans (embedAdd n (m *N n))
    (trans (cong (embed n +_) (embedMul m n)) (mulStep (embed m) (embed n)))

zeroLEOne : 0ℚ ≤ 1ℚ
zeroLEOne with 0ℚ ≤? 1ℚ
... | yes proof = proof

embedNonnegative : ∀ n → 0ℚ ≤ embed n
embedNonnegative zero = P.≤-refl
embedNonnegative (suc n) =
  subst (λ x → x ≤ embed n + 1ℚ) (P.+-identityˡ 0ℚ)
    (P.+-mono-≤ (embedNonnegative n) zeroLEOne)

zeroRay : ∀ p → B.ray p 0ℚ ≡ D.zero
zeroRay Ph.phaseOne = refl
zeroRay Ph.phaseOmega = refl
zeroRay Ph.phaseOmegaSquared = refl

shiftCancel : ∀ (a : ℚ) → (a + 1ℚ) - 1ℚ ≡ a
shiftCancel = Q.solve-∀

shiftLEBack : ∀ a b → a + 1ℚ ≤ b + 1ℚ → a ≤ b
shiftLEBack a b ab =
  subst (λ x → x ≤ b)
    (shiftCancel a)
    (subst (λ x → (a + 1ℚ) - 1ℚ ≤ x) (shiftCancel b)
      (B.minusMono 1ℚ ab))

-- Simultaneously cancelling one unit from both magnitudes does not
-- change the actual rational directional operation, including ties.
differentShift : ∀ p q a b →
  B.different p q (a + 1ℚ) (b + 1ℚ) ≡ B.different p q a b
differentShift p q a b with a ≤? b | (a + 1ℚ) ≤? (b + 1ℚ)
... | yes ab | yes _ = cong (B.ray q) (B.shiftScalar b a 1ℚ)
... | yes ab | no bad = ⊥-elim (bad (P.+-monoˡ-≤ 1ℚ ab))
... | no bad | yes ab = ⊥-elim (bad (shiftLEBack a b ab))
... | no _ | no _ = cong (B.ray p) (B.shiftScalar a b 1ℚ)

differentZeroLeft : ∀ p q b → 0ℚ ≤ b → B.different p q 0ℚ b ≡ B.ray q b
differentZeroLeft p q b zb with 0ℚ ≤? b
... | yes _ = cong (B.ray q) (B.minusZero b)
... | no bad = ⊥-elim (bad zb)

differentZeroRight : ∀ p q a → 0ℚ ≤ a → B.different p q a 0ℚ ≡ B.ray p a
differentZeroRight p q a za with a ≤? 0ℚ
... | yes az rewrite P.≤-antisym az za =
  trans (zeroRay q) (sym (zeroRay p))
... | no _ = cong (B.ray p) (B.minusZero a)

RayNat : Set
RayNat = Ph.TernaryPhase × Nat

readRay : RayNat → E.Eisenstein
readRay (p , n) = B.ray p (embed n)

differentNat : Ph.TernaryPhase → Ph.TernaryPhase → Nat → Nat → RayNat
differentNat p q zero n = q , n
differentNat p q (suc m) zero = p , suc m
differentNat p q (suc m) (suc n) = differentNat p q m n

differentMagnitude : ∀ p q m n → proj₂ (differentNat p q m n) ≡ I.gap m n
differentMagnitude p q zero n = refl
differentMagnitude p q (suc m) zero = refl
differentMagnitude p q (suc m) (suc n) = differentMagnitude p q m n

differentRead : ∀ p q m n →
  B.different p q (embed m) (embed n) ≡ readRay (differentNat p q m n)
differentRead p q zero n = differentZeroLeft p q (embed n) (embedNonnegative n)
differentRead p q (suc m) zero =
  differentZeroRight p q (embed (suc m)) (embedNonnegative (suc m))
differentRead p q (suc m) (suc n) =
  trans (differentShift p q (embed m) (embed n)) (differentRead p q m n)

addNat : Ph.TernaryPhase → Ph.TernaryPhase → Nat → Nat → RayNat
addNat Ph.phaseOne Ph.phaseOne m n = Ph.phaseOne , m +N n
addNat Ph.phaseOmega Ph.phaseOmega m n = Ph.phaseOmega , m +N n
addNat Ph.phaseOmegaSquared Ph.phaseOmegaSquared m n = Ph.phaseOmegaSquared , m +N n
addNat Ph.phaseOne Ph.phaseOmega = differentNat Ph.phaseOne Ph.phaseOmega
addNat Ph.phaseOne Ph.phaseOmegaSquared = differentNat Ph.phaseOne Ph.phaseOmegaSquared
addNat Ph.phaseOmega Ph.phaseOne = differentNat Ph.phaseOmega Ph.phaseOne
addNat Ph.phaseOmega Ph.phaseOmegaSquared = differentNat Ph.phaseOmega Ph.phaseOmegaSquared
addNat Ph.phaseOmegaSquared Ph.phaseOne = differentNat Ph.phaseOmegaSquared Ph.phaseOne
addNat Ph.phaseOmegaSquared Ph.phaseOmega = differentNat Ph.phaseOmegaSquared Ph.phaseOmega

addRead : ∀ p q m n → B.spiderAdd p q (embed m) (embed n) ≡ readRay (addNat p q m n)
addRead Ph.phaseOne Ph.phaseOne m n = cong (B.ray Ph.phaseOne) (sym (embedAdd m n))
addRead Ph.phaseOne Ph.phaseOmega = differentRead Ph.phaseOne Ph.phaseOmega
addRead Ph.phaseOne Ph.phaseOmegaSquared = differentRead Ph.phaseOne Ph.phaseOmegaSquared
addRead Ph.phaseOmega Ph.phaseOne = differentRead Ph.phaseOmega Ph.phaseOne
addRead Ph.phaseOmega Ph.phaseOmega m n = cong (B.ray Ph.phaseOmega) (sym (embedAdd m n))
addRead Ph.phaseOmega Ph.phaseOmegaSquared = differentRead Ph.phaseOmega Ph.phaseOmegaSquared
addRead Ph.phaseOmegaSquared Ph.phaseOne = differentRead Ph.phaseOmegaSquared Ph.phaseOne
addRead Ph.phaseOmegaSquared Ph.phaseOmega = differentRead Ph.phaseOmegaSquared Ph.phaseOmega
addRead Ph.phaseOmegaSquared Ph.phaseOmegaSquared m n = cong (B.ray Ph.phaseOmegaSquared) (sym (embedAdd m n))

addMagnitudeExact : ∀ p q m n → proj₂ (addNat p q m n) ≡ I.addMagnitude p q m n
addMagnitudeExact Ph.phaseOne Ph.phaseOne m n = refl
addMagnitudeExact Ph.phaseOne Ph.phaseOmega = differentMagnitude Ph.phaseOne Ph.phaseOmega
addMagnitudeExact Ph.phaseOne Ph.phaseOmegaSquared = differentMagnitude Ph.phaseOne Ph.phaseOmegaSquared
addMagnitudeExact Ph.phaseOmega Ph.phaseOne = differentMagnitude Ph.phaseOmega Ph.phaseOne
addMagnitudeExact Ph.phaseOmega Ph.phaseOmega m n = refl
addMagnitudeExact Ph.phaseOmega Ph.phaseOmegaSquared = differentMagnitude Ph.phaseOmega Ph.phaseOmegaSquared
addMagnitudeExact Ph.phaseOmegaSquared Ph.phaseOne = differentMagnitude Ph.phaseOmegaSquared Ph.phaseOne
addMagnitudeExact Ph.phaseOmegaSquared Ph.phaseOmega = differentMagnitude Ph.phaseOmegaSquared Ph.phaseOmega
addMagnitudeExact Ph.phaseOmegaSquared Ph.phaseOmegaSquared m n = refl

addParity : ∀ p q m n →
  I.parity (proj₂ (addNat p q m n)) ≡ I.xor (I.parity m) (I.parity n)
addParity p q m n =
  trans (cong I.parity (addMagnitudeExact p q m n)) (I.sourceAddParity p q m n)

mulNat : Ph.TernaryPhase → Ph.TernaryPhase → Nat → Nat → RayNat
mulNat p q m n = B.phaseProduct p q , m *N n

mulRead : ∀ p q m n → B.spiderMul p q (embed m) (embed n) ≡ readRay (mulNat p q m n)
mulRead p q m n = cong (B.ray (B.phaseProduct p q)) (sym (embedMul m n))

mulParity : ∀ p q m n →
  I.parity (proj₂ (mulNat p q m n)) ≡ I.and (I.parity m) (I.parity n)
mulParity p q = I.sourceMulParity
