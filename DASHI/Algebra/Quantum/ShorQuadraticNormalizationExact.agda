module DASHI.Algebra.Quantum.ShorQuadraticNormalizationExact where

-- Rank-two normalization over the original cyclic phase coefficient
-- algebra, with beta = 1/Q supplied by the base. No field assumption.
-- All polynomial coordinate equalities below are explicit compositions of
-- the existing NS coefficient-polymorphic finite sum laws.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorCyclicCharacterCancellationExact as C41
import DASHI.Algebra.Quantum.ShorCyclicCharacterResolutionExact as R
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B

module Extension {C Q} (A : P.CyclicPhaseCoefficientAuthority C Q)
  (laws : B.FiniteSumAlgebra (M.ops A))
  (oneLeft : ∀ x → P.multiplyCoefficient A (P.oneCoefficient A) x ≡ x)
  (cancel : ∀ a b c → P.addCoefficient A a b ≡ P.addCoefficient A a c → b ≡ c)
  (beta : C) where

  infixl 6 _⊕_ _⊞_
  infixl 7 _⊗_ _⊠_
  _⊕_ = P.addCoefficient A
  _⊗_ = P.multiplyCoefficient A
  z = P.zeroCoefficient A
  u = P.oneCoefficient A
  aAssoc = B.FiniteSumAlgebra.sumAddAssoc laws
  aComm = B.FiniteSumAlgebra.sumAddComm laws
  aZeroL = B.FiniteSumAlgebra.sumAddZeroLeft laws
  mAssoc = B.FiniteSumAlgebra.sumMulAssociative laws
  mComm = B.FiniteSumAlgebra.sumMulCommutative laws
  mDistL = B.FiniteSumAlgebra.sumMulDistributesLeft laws
  mDistR = B.FiniteSumAlgebra.sumMulDistributesRight laws
  mZeroL = B.FiniteSumAlgebra.sumMulZeroLeft laws
  mZeroR = B.FiniteSumAlgebra.sumMulZeroRight laws

  aZeroR : ∀ x → x ⊕ z ≡ x
  aZeroR x = trans (aComm x z) (aZeroL x)

  oneRight : ∀ x → x ⊗ u ≡ x
  oneRight x = trans (mComm x u) (oneLeft x)

  aSwap : ∀ a b c → a ⊕ (b ⊕ c) ≡ b ⊕ (a ⊕ c)
  aSwap a b c = trans (sym (aAssoc a b c))
    (trans (cong (_⊕ c) (aComm a b)) (aAssoc b a c))

  mSwap : ∀ a b c → a ⊗ (b ⊗ c) ≡ b ⊗ (a ⊗ c)
  mSwap a b c = trans (sym (mAssoc a b c))
    (trans (cong (_⊗ c) (mComm a b)) (mAssoc b a c))

  record Pair : Set where
    constructor pair
    field
      low high : C
  open Pair

  pairExt : ∀ {x y : Pair} → low x ≡ low y → high x ≡ high y → x ≡ y
  pairExt {pair a b} {pair .a .b} refl refl = refl

  zeroPair onePair alpha : Pair
  zeroPair = pair z z
  onePair = pair u z
  alpha = pair z u

  embed : C → Pair
  embed a = pair a z

  _⊞_ _⊠_ : Pair → Pair → Pair
  pair a b ⊞ pair c d = pair (a ⊕ c) (b ⊕ d)
  pair a b ⊠ pair c d = pair (a ⊗ c ⊕ beta ⊗ (b ⊗ d)) (a ⊗ d ⊕ b ⊗ c)

  addAssoc : (x y v : Pair) → (x ⊞ y) ⊞ v ≡ x ⊞ (y ⊞ v)
  addAssoc (pair a b) (pair c d) (pair e f) = pairExt
    (aAssoc a c e)
    (aAssoc b d f)

  addComm : (x y : Pair) → x ⊞ y ≡ y ⊞ x
  addComm (pair a b) (pair c d) = pairExt
    (sym (aComm c a))
    (sym (aComm d b))

  addZero : (x : Pair) → zeroPair ⊞ x ≡ x
  addZero (pair a b) = pairExt
    (aZeroL a)
    (aZeroL b)

  mulAssoc : (x y v : Pair) → (x ⊠ y) ⊠ v ≡ x ⊠ (y ⊠ v)
  mulAssoc (pair a b) (pair c d) (pair e f) = pairExt
    (trans (trans (cong₂ _⊕_ (trans (cong₂ _⊗_ (cong₂ _⊕_ refl (mSwap beta b d)) refl) (trans (mDistR (a ⊗ c) (b ⊗ (beta ⊗ d)) e) (cong₂ _⊕_ (mAssoc a c e) (trans (mAssoc b (beta ⊗ d) e) (cong₂ _⊗_ refl (mAssoc beta d e)))))) (trans (cong₂ _⊗_ refl (trans (mDistR (a ⊗ d) (b ⊗ c) f) (cong₂ _⊕_ (mAssoc a d f) (mAssoc b c f)))) (trans (mDistL beta (a ⊗ (d ⊗ f)) (b ⊗ (c ⊗ f))) (cong₂ _⊕_ (mSwap beta a (d ⊗ f)) (mSwap beta b (c ⊗ f)))))) (trans (aAssoc (a ⊗ (c ⊗ e)) (b ⊗ (beta ⊗ (d ⊗ e))) ((a ⊗ (beta ⊗ (d ⊗ f))) ⊕ (b ⊗ (beta ⊗ (c ⊗ f))))) (trans (cong₂ _⊕_ refl (trans (aSwap (b ⊗ (beta ⊗ (d ⊗ e))) (a ⊗ (beta ⊗ (d ⊗ f))) (b ⊗ (beta ⊗ (c ⊗ f)))) (cong₂ _⊕_ refl (aComm (b ⊗ (beta ⊗ (d ⊗ e))) (b ⊗ (beta ⊗ (c ⊗ f))))))) (aSwap (a ⊗ (c ⊗ e)) (a ⊗ (beta ⊗ (d ⊗ f))) ((b ⊗ (beta ⊗ (c ⊗ f))) ⊕ (b ⊗ (beta ⊗ (d ⊗ e)))))))) (sym (trans (cong₂ _⊕_ (trans (cong₂ _⊗_ refl (aComm (c ⊗ e) (beta ⊗ (d ⊗ f)))) (mDistL a (beta ⊗ (d ⊗ f)) (c ⊗ e))) (trans (cong₂ _⊗_ refl (mDistL b (c ⊗ f) (d ⊗ e))) (trans (mDistL beta (b ⊗ (c ⊗ f)) (b ⊗ (d ⊗ e))) (cong₂ _⊕_ (mSwap beta b (c ⊗ f)) (mSwap beta b (d ⊗ e)))))) (aAssoc (a ⊗ (beta ⊗ (d ⊗ f))) (a ⊗ (c ⊗ e)) ((b ⊗ (beta ⊗ (c ⊗ f))) ⊕ (b ⊗ (beta ⊗ (d ⊗ e))))))))
    (trans (trans (cong₂ _⊕_ (trans (cong₂ _⊗_ (cong₂ _⊕_ refl (mSwap beta b d)) refl) (trans (mDistR (a ⊗ c) (b ⊗ (beta ⊗ d)) f) (cong₂ _⊕_ (mAssoc a c f) (trans (mAssoc b (beta ⊗ d) f) (cong₂ _⊗_ refl (mAssoc beta d f)))))) (trans (mDistR (a ⊗ d) (b ⊗ c) e) (cong₂ _⊕_ (mAssoc a d e) (mAssoc b c e)))) (trans (aAssoc (a ⊗ (c ⊗ f)) (b ⊗ (beta ⊗ (d ⊗ f))) ((a ⊗ (d ⊗ e)) ⊕ (b ⊗ (c ⊗ e)))) (cong₂ _⊕_ refl (aSwap (b ⊗ (beta ⊗ (d ⊗ f))) (a ⊗ (d ⊗ e)) (b ⊗ (c ⊗ e)))))) (sym (trans (cong₂ _⊕_ (mDistL a (c ⊗ f) (d ⊗ e)) (trans (cong₂ _⊗_ refl (aComm (c ⊗ e) (beta ⊗ (d ⊗ f)))) (mDistL b (beta ⊗ (d ⊗ f)) (c ⊗ e)))) (aAssoc (a ⊗ (c ⊗ f)) (a ⊗ (d ⊗ e)) ((b ⊗ (beta ⊗ (d ⊗ f))) ⊕ (b ⊗ (c ⊗ e)))))))

  mulComm : (x y : Pair) → x ⊠ y ≡ y ⊠ x
  mulComm (pair a b) (pair c d) = pairExt
    (trans (cong₂ _⊕_ refl (mSwap beta b d)) (sym (cong₂ _⊕_ (mComm c a) (trans (cong₂ _⊗_ refl (mComm d b)) (mSwap beta b d)))))
    (sym (trans (cong₂ _⊕_ (mComm c b) (mComm d a)) (aComm (b ⊗ c) (a ⊗ d))))

  mulDistL : (x y v : Pair) → x ⊠ (y ⊞ v) ≡ (x ⊠ y) ⊞ (x ⊠ v)
  mulDistL (pair a b) (pair c d) (pair e f) = pairExt
    (trans (trans (cong₂ _⊕_ (mDistL a c e) (trans (cong₂ _⊗_ refl (mDistL b d f)) (trans (mDistL beta (b ⊗ d) (b ⊗ f)) (cong₂ _⊕_ (mSwap beta b d) (mSwap beta b f))))) (aAssoc (a ⊗ c) (a ⊗ e) ((b ⊗ (beta ⊗ d)) ⊕ (b ⊗ (beta ⊗ f))))) (sym (trans (cong₂ _⊕_ (cong₂ _⊕_ refl (mSwap beta b d)) (cong₂ _⊕_ refl (mSwap beta b f))) (trans (aAssoc (a ⊗ c) (b ⊗ (beta ⊗ d)) ((a ⊗ e) ⊕ (b ⊗ (beta ⊗ f)))) (cong₂ _⊕_ refl (aSwap (b ⊗ (beta ⊗ d)) (a ⊗ e) (b ⊗ (beta ⊗ f))))))))
    (trans (trans (cong₂ _⊕_ (mDistL a d f) (mDistL b c e)) (aAssoc (a ⊗ d) (a ⊗ f) ((b ⊗ c) ⊕ (b ⊗ e)))) (sym (trans (aAssoc (a ⊗ d) (b ⊗ c) ((a ⊗ f) ⊕ (b ⊗ e))) (cong₂ _⊕_ refl (aSwap (b ⊗ c) (a ⊗ f) (b ⊗ e))))))

  mulDistR : (x y v : Pair) → (x ⊞ y) ⊠ v ≡ (x ⊠ v) ⊞ (y ⊠ v)
  mulDistR (pair a b) (pair c d) (pair e f) = pairExt
    (trans (trans (cong₂ _⊕_ (mDistR a c e) (trans (cong₂ _⊗_ refl (mDistR b d f)) (trans (mDistL beta (b ⊗ f) (d ⊗ f)) (cong₂ _⊕_ (mSwap beta b f) refl)))) (trans (aAssoc (a ⊗ e) (c ⊗ e) ((b ⊗ (beta ⊗ f)) ⊕ (beta ⊗ (d ⊗ f)))) (cong₂ _⊕_ refl (trans (aSwap (c ⊗ e) (b ⊗ (beta ⊗ f)) (beta ⊗ (d ⊗ f))) (cong₂ _⊕_ refl (aComm (c ⊗ e) (beta ⊗ (d ⊗ f)))))))) (sym (trans (cong₂ _⊕_ (cong₂ _⊕_ refl (mSwap beta b f)) (aComm (c ⊗ e) (beta ⊗ (d ⊗ f)))) (aAssoc (a ⊗ e) (b ⊗ (beta ⊗ f)) ((beta ⊗ (d ⊗ f)) ⊕ (c ⊗ e))))))
    (trans (trans (cong₂ _⊕_ (mDistR a c f) (mDistR b d e)) (trans (aAssoc (a ⊗ f) (c ⊗ f) ((b ⊗ e) ⊕ (d ⊗ e))) (cong₂ _⊕_ refl (aSwap (c ⊗ f) (b ⊗ e) (d ⊗ e))))) (sym (aAssoc (a ⊗ f) (b ⊗ e) ((c ⊗ f) ⊕ (d ⊗ e)))))

  mulZeroL : (x : Pair) → zeroPair ⊠ x ≡ zeroPair
  mulZeroL (pair a b) = pairExt
    (trans (cong₂ _⊕_ (mZeroL a) (trans (cong₂ _⊗_ refl (mZeroL b)) (mZeroR beta))) (aZeroL z))
    (trans (cong₂ _⊕_ (mZeroL b) (mZeroL a)) (aZeroL z))

  mulZeroR : (x : Pair) → x ⊠ zeroPair ≡ zeroPair
  mulZeroR (pair a b) = pairExt
    (trans (cong₂ _⊕_ (mZeroR a) (trans (cong₂ _⊗_ refl (mZeroR b)) (mZeroR beta))) (aZeroL z))
    (trans (cong₂ _⊕_ (mZeroR a) (mZeroR b)) (aZeroL z))

  mulOneL : (x : Pair) → onePair ⊠ x ≡ x
  mulOneL (pair a b) = pairExt
    (trans (cong₂ _⊕_ (oneLeft a) (trans (cong₂ _⊗_ refl (mZeroL b)) (mZeroR beta))) (aZeroR a))
    (trans (cong₂ _⊕_ (oneLeft b) (mZeroL a)) (aZeroR b))

  embedAdd : (a c : C) → embed (a ⊕ c) ≡ embed a ⊞ embed c
  embedAdd a c = pairExt
    refl
    (sym (aZeroL z))

  embedMul : (a c : C) → embed (a ⊗ c) ≡ embed a ⊠ embed c
  embedMul a c = pairExt
    (sym (trans (cong₂ _⊕_ refl (trans (cong₂ _⊗_ refl (mZeroL z)) (mZeroR beta))) (aZeroR (a ⊗ c))))
    (sym (trans (cong₂ _⊕_ (mZeroR a) (mZeroL c)) (aZeroL z)))

  alphaSquare : alpha ⊠ alpha ≡ embed beta
  alphaSquare = pairExt
    (trans (cong₂ _⊕_ (mZeroL z) (trans (cong₂ _⊗_ refl (oneLeft u)) (oneRight beta))) (aZeroL beta))
    (trans (cong₂ _⊕_ (mZeroL u) (mZeroR u)) (aZeroL z))

  pairCancel : ∀ a b c → a ⊞ b ≡ a ⊞ c → b ≡ c
  pairCancel (pair a b) (pair c d) (pair e f) eq = pairExt
    (cancel a c e (cong low eq))
    (cancel b d f (cong high eq))

  alphaNonzero : (u ≡ z → ⊥) → alpha ≡ zeroPair → ⊥
  alphaNonzero nz eq = nz (cong high eq)

  authority : P.CyclicPhaseCoefficientAuthority Pair Q
  authority = P.cyclicPhaseCoefficientAuthority zeroPair onePair _⊞_ _⊠_ alpha
    (λ i j → embed (P.phase A i j))
    (λ i j → embed (P.inversePhase A i j))

  pairLaws : B.FiniteSumAlgebra (M.ops authority)
  pairLaws = record
    { sumAddAssoc = addAssoc
    ; sumAddComm = addComm
    ; sumAddZeroLeft = addZero
    ; sumMulDistributesLeft = mulDistL
    ; sumMulDistributesRight = mulDistR
    ; sumMulZeroLeft = mulZeroL
    ; sumMulAssociative = mulAssoc
    ; sumMulCommutative = mulComm
    ; sumMulZeroRight = mulZeroR
    }

  module Base = C41.Algebra A laws oneLeft cancel
  module Lift = C41.Algebra authority pairLaws mulOneL pairCancel

  powerEmbed : ∀ x n → Lift.power (embed x) n ≡ embed (Base.power x n)
  powerEmbed x zero = refl
  powerEmbed x (suc n) = trans (cong (embed x ⊠_) (powerEmbed x n))
    (sym (embedMul x (Base.power x n)))

  sumEmbed : ∀ {J : Set} (xs : List J) (f : J → C) →
    Lift.K.sum xs (λ j → embed (f j)) ≡ embed (Base.K.sum xs f)
  sumEmbed [] f = refl
  sumEmbed (j ∷ js) f =
    trans (cong (embed (f j) ⊞_) (sumEmbed js f))
      (sym (embedAdd (f j) (Base.K.sum js f)))

  liftClosed : ∀ p q → (∀ k → q k ≡ embed (p k)) →
    Base.ClosedCharacter p → Lift.ClosedCharacter q
  liftClosed p q entry h = record
    { ratio = embed (Base.ClosedCharacter.ratio h)
    ; differenceInverse = embed (Base.ClosedCharacter.differenceInverse h)
    ; cycleCloses = trans (powerEmbed (Base.ClosedCharacter.ratio h) Q)
        (cong embed (Base.ClosedCharacter.cycleCloses h))
    ; inverseDifference =
        trans (sym (embedMul (Base.ClosedCharacter.differenceInverse h)
          (Base.ClosedCharacter.ratio h)))
          (trans (cong embed (Base.ClosedCharacter.inverseDifference h))
            (embedAdd (Base.ClosedCharacter.differenceInverse h) u))
    ; actualCharacter = λ k → trans (entry k)
        (trans (cong embed (Base.ClosedCharacter.actualCharacter h k))
          (sym (powerEmbed (Base.ClosedCharacter.ratio h) (Fin.toℕ k))))
    }

  liftGeometry : ∀ p q → (∀ i j k → q i j k ≡ embed (p i j k)) →
    Base.PairGeometry p → Lift.PairGeometry q
  liftGeometry p q entry h = record
    { diagonal = λ i k → trans (entry i i k) (cong embed (Base.PairGeometry.diagonal h i k))
    ; offDiagonal = λ i j neq →
        liftClosed (p i j) (q i j) (entry i j) (Base.PairGeometry.offDiagonal h i j neq)
    }

  leftGeometry : Base.PairGeometry Base.leftPair → Lift.PairGeometry Lift.leftPair
  leftGeometry = liftGeometry Base.leftPair Lift.leftPair (λ i j k →
    sym (embedMul (P.inversePhase A i k) (P.phase A k j)))

  rightGeometry : Base.PairGeometry Base.rightPair → Lift.PairGeometry Lift.rightPair
  rightGeometry = liftGeometry Base.rightPair Lift.rightPair (λ i j k →
    sym (embedMul (P.phase A i k) (P.inversePhase A k j)))

  normalized : beta ⊗ Base.K.sum (allFin Q) (λ _ → u) ≡ u →
    Lift.scale ⊠ Lift.K.sum (allFin Q) (λ _ → onePair) ≡ onePair
  normalized h =
    trans (cong₂ _⊠_ alphaSquare (sumEmbed (allFin Q) (λ _ → u)))
      (trans (sym (embedMul beta (Base.K.sum (allFin Q) (λ _ → u))))
        (cong embed h))

  resolution : Base.PairGeometry Base.leftPair → Base.PairGeometry Base.rightPair →
    beta ⊗ Base.K.sum (allFin Q) (λ _ → u) ≡ u →
    R.CyclicCharacterResolutionAuthority authority
  resolution left right h = Lift.resolution (leftGeometry left) (rightGeometry right) (normalized h)

  vectorInversion : Base.PairGeometry Base.leftPair → Base.PairGeometry Base.rightPair →
    beta ⊗ Base.K.sum (allFin Q) (λ _ → u) ≡ u →
    V.VectorCyclicPhaseInversionAuthority authority
  vectorInversion left right h = R.vectorInversionFromCharacterResolution authority
    (resolution left right h)


  -- The normalization coordinate is formally real. Only the original
  -- base conjugation and the reality of beta are required.
  module Conjugation (star : C → C)
    (starZero : star z ≡ z)
    (starOne : star u ≡ u)
    (starAdd : ∀ x y → star (x ⊕ y) ≡ star x ⊕ star y)
    (starMul : ∀ x y → star (x ⊗ y) ≡ star x ⊗ star y)
    (starBeta : star beta ≡ beta) where

    starPair : Pair → Pair
    starPair (pair a b) = pair (star a) (star b)

    zeroFixed : starPair zeroPair ≡ zeroPair
    zeroFixed = pairExt starZero starZero

    alphaFixed : starPair alpha ≡ alpha
    alphaFixed = pairExt starZero starOne

    starEmbed : ∀ x → starPair (embed x) ≡ embed (star x)
    starEmbed x = pairExt refl starZero

    pairStarAdd : ∀ x y → starPair (x ⊞ y) ≡ starPair x ⊞ starPair y
    pairStarAdd (pair a b) (pair c d) = pairExt (starAdd a c) (starAdd b d)

    pairStarMul : ∀ x y → starPair (x ⊠ y) ≡ starPair x ⊠ starPair y
    pairStarMul (pair a b) (pair c d) = pairExt
      (trans (starAdd (a ⊗ c) (beta ⊗ (b ⊗ d)))
        (cong₂ _⊕_ (starMul a c)
          (trans (starMul beta (b ⊗ d))
            (cong₂ _⊗_ starBeta (starMul b d)))))
      (trans (starAdd (a ⊗ d) (b ⊗ c))
        (cong₂ _⊕_ (starMul a d) (starMul b c)))

    adjointEntry : (∀ i k → star (P.phase A k i) ≡ P.inversePhase A i k) →
      ∀ i k → starPair (Lift.K.forward k i) ≡ Lift.K.inverse i k
    adjointEntry h i k =
      trans (pairStarMul alpha (embed (P.phase A k i)))
        (cong₂ _⊠_ alphaFixed
          (trans (starEmbed (P.phase A k i)) (cong embed (h i k))))

    mulOneR : ∀ x → x ⊠ onePair ≡ x
    mulOneR x = trans (mulComm x onePair) (mulOneL x)

    -- Unit mass of the uniform clean preparation follows from the SAME
    -- scalar normalization, not another independent norm-one premise.
    scalarUniformMass : beta ⊗ Base.K.sum (allFin Q) (λ _ → u) ≡ u →
      Lift.K.sum (allFin Q) (λ _ → starPair alpha ⊠ alpha) ≡ onePair
    scalarUniformMass h =
      trans (Lift.K.sumCong (allFin Q) _ _ (λ _ →
        trans (cong (_⊠ alpha) alphaFixed)
          (sym (mulOneR (alpha ⊠ alpha)))))
        (trans (B.sumAllScaleLeft (M.ops authority) pairLaws
          (alpha ⊠ alpha) (allFin Q) (λ _ → onePair))
          (normalized h))
