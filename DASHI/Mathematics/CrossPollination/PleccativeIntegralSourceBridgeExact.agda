module DASHI.Mathematics.CrossPollination.PleccativeIntegralSourceBridgeExact where

-- JMD/DASHI: the natural parity reflection uses the actual selected
-- rational Basrak/PolySign operation, not an unrelated magnitude model.
-- Source-written; kernel pending.
open import Agda.Builtin.Nat using (Nat; zero; suc) renaming (_+_ to _+N_; _*_ to _*N_)
open import DASHI.Core.Prelude using (_≡_; refl; cong; cong₂; sym; trans; subst; ⊥; ⊥-elim; _×_; _,_)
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
zeroLEOne = P.0≤1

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
addNat Ph.phaseOne Ph.phaseOmega m n = differentNat Ph.phaseOne Ph.phaseOmega m n
addNat Ph.phaseOne Ph.phaseOmegaSquared m n = differentNat Ph.phaseOne Ph.phaseOmegaSquared m n
addNat Ph.phaseOmega Ph.phaseOne m n = differentNat Ph.phaseOmega Ph.phaseOne m n
addNat Ph.phaseOmega Ph.phaseOmegaSquared m n = differentNat Ph.phaseOmega Ph.phaseOmegaSquared m n
addNat Ph.phaseOmegaSquared Ph.phaseOne m n = differentNat Ph.phaseOmegaSquared Ph.phaseOne m n
addNat Ph.phaseOmegaSquared Ph.phaseOmega m n = differentNat Ph.phaseOmegaSquared Ph.phaseOmega m n

addRead : ∀ p q m n → B.spiderAdd p q (embed m) (embed n) ≡ readRay (addNat p q m n)
addRead Ph.phaseOne Ph.phaseOne m n = cong (B.ray Ph.phaseOne) (sym (embedAdd m n))
addRead Ph.phaseOne Ph.phaseOmega m n = differentRead Ph.phaseOne Ph.phaseOmega m n
addRead Ph.phaseOne Ph.phaseOmegaSquared m n = differentRead Ph.phaseOne Ph.phaseOmegaSquared m n
addRead Ph.phaseOmega Ph.phaseOne m n = differentRead Ph.phaseOmega Ph.phaseOne m n
addRead Ph.phaseOmega Ph.phaseOmega m n = cong (B.ray Ph.phaseOmega) (sym (embedAdd m n))
addRead Ph.phaseOmega Ph.phaseOmegaSquared m n = differentRead Ph.phaseOmega Ph.phaseOmegaSquared m n
addRead Ph.phaseOmegaSquared Ph.phaseOne m n = differentRead Ph.phaseOmegaSquared Ph.phaseOne m n
addRead Ph.phaseOmegaSquared Ph.phaseOmega m n = differentRead Ph.phaseOmegaSquared Ph.phaseOmega m n
addRead Ph.phaseOmegaSquared Ph.phaseOmegaSquared m n = cong (B.ray Ph.phaseOmegaSquared) (sym (embedAdd m n))

addMagnitudeExact : ∀ p q m n → proj₂ (addNat p q m n) ≡ I.addMagnitude p q m n
addMagnitudeExact Ph.phaseOne Ph.phaseOne m n = refl
addMagnitudeExact Ph.phaseOne Ph.phaseOmega m n = differentMagnitude Ph.phaseOne Ph.phaseOmega m n
addMagnitudeExact Ph.phaseOne Ph.phaseOmegaSquared m n = differentMagnitude Ph.phaseOne Ph.phaseOmegaSquared m n
addMagnitudeExact Ph.phaseOmega Ph.phaseOne m n = differentMagnitude Ph.phaseOmega Ph.phaseOne m n
addMagnitudeExact Ph.phaseOmega Ph.phaseOmega m n = refl
addMagnitudeExact Ph.phaseOmega Ph.phaseOmegaSquared m n = differentMagnitude Ph.phaseOmega Ph.phaseOmegaSquared m n
addMagnitudeExact Ph.phaseOmegaSquared Ph.phaseOne m n = differentMagnitude Ph.phaseOmegaSquared Ph.phaseOne m n
addMagnitudeExact Ph.phaseOmegaSquared Ph.phaseOmega m n = differentMagnitude Ph.phaseOmegaSquared Ph.phaseOmega m n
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

-- Parity is well-defined even when zero has several phase labels.
zeroNotOne : 0ℚ ≡ 1ℚ → ⊥
zeroNotOne ()

embedSuccNonzero : ∀ n → embed (suc n) ≡ 0ℚ → ⊥
embedSuccNonzero n eq = zeroNotOne
  (P.≤-antisym P.0≤1
    (subst (λ t → 1ℚ ≤ t) eq
      (subst (λ t → t ≤ embed n + 1ℚ) (P.+-identityˡ 1ℚ)
        (P.+-monoˡ-≤ 1ℚ (embedNonnegative n)))))

embedInjective : ∀ m n → embed m ≡ embed n → m ≡ n
embedInjective zero zero eq = refl
embedInjective zero (suc n) eq = ⊥-elim (embedSuccNonzero n (sym eq))
embedInjective (suc m) zero eq = ⊥-elim (embedSuccNonzero m eq)
embedInjective (suc m) (suc n) eq = cong suc (embedInjective m n
  (trans (sym (shiftCancel (embed m)))
    (trans (cong (λ t → t - 1ℚ) eq) (shiftCancel (embed n)))))

doubleNeg : ∀ (a : ℚ) → 0ℚ - (0ℚ - a) ≡ a
doubleNeg = Q.solve-∀

negZero : ∀ (a : ℚ) → 0ℚ - a ≡ 0ℚ → a ≡ 0ℚ
negZero a eq = trans (sym (doubleNeg a))
  (trans (cong (0ℚ -_) eq) (B.minusSelf 0ℚ))

negInjective : ∀ (a b : ℚ) → 0ℚ - a ≡ 0ℚ - b → a ≡ b
negInjective a b eq = trans (sym (doubleNeg a))
  (trans (cong (0ℚ -_) eq) (doubleNeg b))

bothZero : ∀ m n → embed m ≡ 0ℚ → embed n ≡ 0ℚ → m ≡ n
bothZero m n mz nz = embedInjective m n (trans mz (sym nz))

rayMagnitudeUnique : ∀ p q m n → B.ray p (embed m) ≡ B.ray q (embed n) → m ≡ n
rayMagnitudeUnique Ph.phaseOne Ph.phaseOne m n eq = embedInjective m n (cong E.realCoordinate eq)
rayMagnitudeUnique Ph.phaseOmega Ph.phaseOmega m n eq = embedInjective m n (cong E.omegaCoordinate eq)
rayMagnitudeUnique Ph.phaseOmegaSquared Ph.phaseOmegaSquared m n eq =
  embedInjective m n (negInjective (embed m) (embed n) (cong E.realCoordinate eq))
rayMagnitudeUnique Ph.phaseOne Ph.phaseOmega m n eq =
  bothZero m n (cong E.realCoordinate eq) (sym (cong E.omegaCoordinate eq))
rayMagnitudeUnique Ph.phaseOmega Ph.phaseOne m n eq =
  bothZero m n (cong E.omegaCoordinate eq) (sym (cong E.realCoordinate eq))
rayMagnitudeUnique Ph.phaseOne Ph.phaseOmegaSquared m n eq =
  let nz = negZero (embed n) (sym (cong E.omegaCoordinate eq))
  in bothZero m n
    (trans (cong E.realCoordinate eq) (trans (cong (0ℚ -_) nz) (B.minusSelf 0ℚ))) nz
rayMagnitudeUnique Ph.phaseOmega Ph.phaseOmegaSquared m n eq =
  let nz = negZero (embed n) (sym (cong E.realCoordinate eq))
  in bothZero m n
    (trans (cong E.omegaCoordinate eq) (trans (cong (0ℚ -_) nz) (B.minusSelf 0ℚ))) nz
rayMagnitudeUnique Ph.phaseOmegaSquared Ph.phaseOne m n eq =
  let mz = negZero (embed m) (cong E.omegaCoordinate eq)
  in bothZero m n mz
    (trans (sym (cong E.realCoordinate eq)) (trans (cong (0ℚ -_) mz) (B.minusSelf 0ℚ)))
rayMagnitudeUnique Ph.phaseOmegaSquared Ph.phaseOmega m n eq =
  let mz = negZero (embed m) (cong E.realCoordinate eq)
  in bothZero m n mz
    (trans (sym (cong E.omegaCoordinate eq)) (trans (cong (0ℚ -_) mz) (B.minusSelf 0ℚ)))

readRayParityUnique : ∀ x y → readRay x ≡ readRay y → I.parity (proj₂ x) ≡ I.parity (proj₂ y)
readRayParityUnique (p , m) (q , n) eq = cong I.parity (rayMagnitudeUnique p q m n eq)

-- The universal factor is instantiated for a homomorphism of the actual
-- selected rational operations restricted to integral ray magnitudes.
module SourceReflection {A : Set}
  (z : A) (_⊕_ : A → A → A)
  (assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c))
  (leftId : ∀ a → z ⊕ a ≡ a)
  (rightId : ∀ a → a ⊕ z ≡ a)
  (h : E.Eisenstein → A)
  (zeroLaw : h D.zero ≡ z)
  (addLaw : ∀ p q m n →
    h (B.spiderAdd p q (embed m) (embed n)) ≡
    h (B.ray p (embed m)) ⊕ h (B.ray q (embed n)))
  where

  hRay : Ph.TernaryPhase → Nat → A
  hRay p n = h (B.ray p (embed n))

  rayZero : ∀ p → hRay p zero ≡ z
  rayZero p = trans (cong h (zeroRay p)) zeroLaw

  plusOne : ∀ n → n +N 1 ≡ suc n
  plusOne zero = refl
  plusOne (suc n) = cong suc (plusOne n)

  sameNat : ∀ p m n → addNat p p m n ≡ (p , m +N n)
  sameNat Ph.phaseOne m n = refl
  sameNat Ph.phaseOmega m n = refl
  sameNat Ph.phaseOmegaSquared m n = refl

  raySucc : ∀ p n → hRay p (suc n) ≡ hRay p n ⊕ hRay p 1
  raySucc p n =
    trans (cong (hRay p) (sym (plusOne n)))
      (trans (cong (λ t → h (readRay t)) (sym (sameNat p n 1)))
        (trans (cong h (sym (addRead p p n 1))) (addLaw p p n 1)))

  ab : hRay Ph.phaseOne 1 ⊕ hRay Ph.phaseOmega 1 ≡ z
  ab = trans (sym (addLaw Ph.phaseOne Ph.phaseOmega 1 1))
    (trans (cong h (addRead Ph.phaseOne Ph.phaseOmega 1 1)) (rayZero Ph.phaseOmega))

  bc : hRay Ph.phaseOmega 1 ⊕ hRay Ph.phaseOmegaSquared 1 ≡ z
  bc = trans (sym (addLaw Ph.phaseOmega Ph.phaseOmegaSquared 1 1))
    (trans (cong h (addRead Ph.phaseOmega Ph.phaseOmegaSquared 1 1)) (rayZero Ph.phaseOmegaSquared))

  ac : hRay Ph.phaseOne 1 ⊕ hRay Ph.phaseOmegaSquared 1 ≡ z
  ac = trans (sym (addLaw Ph.phaseOne Ph.phaseOmegaSquared 1 1))
    (trans (cong h (addRead Ph.phaseOne Ph.phaseOmegaSquared 1 1)) (rayZero Ph.phaseOmegaSquared))

  cb : hRay Ph.phaseOmegaSquared 1 ⊕ hRay Ph.phaseOmega 1 ≡ z
  cb = trans (sym (addLaw Ph.phaseOmegaSquared Ph.phaseOmega 1 1))
    (trans (cong h (addRead Ph.phaseOmegaSquared Ph.phaseOmega 1 1)) (rayZero Ph.phaseOmega))

  module Universal = I.Reflection z _⊕_ assoc leftId rightId hRay rayZero raySucc ab bc ac cb

  module SourceProduct (_⊗_ : A → A → A)
    (zeroLeft : ∀ a → z ⊗ a ≡ z)
    (zeroRight : ∀ a → a ⊗ z ≡ z)
    (mulLaw : ∀ p q m n →
      h (B.spiderMul p q (embed m) (embed n)) ≡ hRay p m ⊗ hRay q n)
    where

    unitSquare : Universal.u ⊗ Universal.u ≡ Universal.u
    unitSquare = trans (sym (mulLaw Ph.phaseOne Ph.phaseOne 1 1))
      (cong h (mulRead Ph.phaseOne Ph.phaseOne 1 1))

    module UniversalProduct = Universal.Product _⊗_ zeroLeft zeroRight unitSquare
