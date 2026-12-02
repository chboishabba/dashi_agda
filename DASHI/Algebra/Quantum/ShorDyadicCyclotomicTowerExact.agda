module DASHI.Algebra.Quantum.ShorDyadicCyclotomicTowerExact where

-- Reuse the rank-two multiplication of Cut44 as a successive root tower:
-- Q(-1) = Q, adjoining a square root doubles the cyclic order.
-- The coefficient frame has a dummy singleton phase index; actual
-- Fin Q characters are constructed separately from powers of the root.
open import DASHI.Core.Prelude
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; normalize)
import Data.Rational.Base as Rat
import Data.Rational.Properties as RP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Nullary using (Dec; yes; no)
import DASHI.Algebra.Quantum.ShorCyclicPhaseAmplitudeQFTExact as P
import DASHI.Algebra.Quantum.ShorNormalizedCharacterMatrixExact as M
import DASHI.Algebra.Quantum.ShorCyclicCharacterCancellationExact as C41
import DASHI.Algebra.Quantum.ShorQuadraticNormalizationExact as QN
import DASHI.Physics.Closure.R2P227729BilinearCyclotomicPadCutExact as B

twice : Nat → Nat
twice zero = zero
twice (suc n) = suc (suc (twice n))

halfOrder : Nat → Nat
halfOrder zero = 1
halfOrder (suc n) = twice (halfOrder n)

order : Nat → Nat
order n = twice (halfOrder n)

record Frame : Set₁ where
  field
    C : Set
    A : P.CyclicPhaseCoefficientAuthority C 1
    laws : B.FiniteSumAlgebra (M.ops A)
    oneLeft : ∀ x → P.multiplyCoefficient A (P.oneCoefficient A) x ≡ x
    cancel : ∀ a b c → P.addCoefficient A a b ≡ P.addCoefficient A a c → b ≡ c
    decEq : (a b : C) → Dec (a ≡ b)
    minusOne minusHalf : C
    oneApart : P.oneCoefficient A ≡ P.zeroCoefficient A → ⊥
    minusOneSquare : P.multiplyCoefficient A minusOne minusOne ≡ P.oneCoefficient A
    halfWitness : P.multiplyCoefficient A minusHalf minusOne ≡
      P.addCoefficient A minusHalf (P.oneCoefficient A)

module Calc (F : Frame) where
  open Frame F
  module K = C41.Algebra A laws oneLeft cancel
  infixl 6 _⊕_
  infixl 7 _⊗_
  _⊕_ = P.addCoefficient A
  _⊗_ = P.multiplyCoefficient A
  z = P.zeroCoefficient A
  u = P.oneCoefficient A
  pow = K.power

  oneRight : ∀ x → x ⊗ u ≡ x
  oneRight x = trans (B.FiniteSumAlgebra.sumMulCommutative laws x u) (oneLeft x)

  powAdd : ∀ r n m → pow r (n + m) ≡ pow r n ⊗ pow r m
  powAdd r zero m = sym (oneLeft (pow r m))
  powAdd r (suc n) m =
    trans (cong (r ⊗_) (powAdd r n m))
      (sym (B.FiniteSumAlgebra.sumMulAssociative laws r (pow r n) (pow r m)))

  twiceAdd : ∀ n → twice n ≡ n + n
  twiceAdd zero = refl
  twiceAdd (suc n) = cong suc
    (trans (cong suc (twiceAdd n)) (sym (+-suc n n)))

  powTwice : ∀ r n → pow r (twice n) ≡ pow r n ⊗ pow r n
  powTwice r n = trans (cong (pow r) (twiceAdd n)) (powAdd r n n)

rationalAuthority : P.CyclicPhaseCoefficientAuthority ℚ 1
rationalAuthority = P.cyclicPhaseCoefficientAuthority
  0ℚ 1ℚ Rat._+_ Rat._*_ 1ℚ (λ _ _ → 1ℚ) (λ _ _ → 1ℚ)

rationalLaws : B.FiniteSumAlgebra (M.ops rationalAuthority)
rationalLaws = record
  { sumAddAssoc = RP.+-assoc
  ; sumAddComm = RP.+-comm
  ; sumAddZeroLeft = RP.+-identityˡ
  ; sumMulDistributesLeft = RP.*-distribˡ-+
  ; sumMulDistributesRight = RP.*-distribʳ-+
  ; sumMulZeroLeft = RP.*-zeroˡ
  ; sumMulAssociative = RP.*-assoc
  ; sumMulCommutative = RP.*-comm
  ; sumMulZeroRight = RP.*-zeroʳ
  }

rationalCancel : ∀ a b c → Rat._+_ a b ≡ Rat._+_ a c → b ≡ c
rationalCancel a b c eq =
  trans (sym (cancelTerm a b))
    (trans (cong (Rat._+_ (Rat.- a)) eq) (cancelTerm a c))
  where
    cancelTerm : ∀ x y → Rat._+_ (Rat.- x) (Rat._+_ x y) ≡ y
    cancelTerm x y = solve-∀

rationalFrame : Frame
rationalFrame = record
  { C = ℚ
  ; A = rationalAuthority
  ; laws = rationalLaws
  ; oneLeft = RP.*-identityˡ
  ; cancel = rationalCancel
  ; decEq = RP._≟_
  ; minusOne = Rat.- 1ℚ
  ; minusHalf = Rat.- (normalize 1 2)
  ; oneApart = λ ()
  ; minusOneSquare = solve-∀
  ; halfWitness = solve-∀
  }

module Step (F : Frame) (root : Frame.C F) where
  open Frame F
  module E = QN.Extension A laws oneLeft cancel root
  open E.Pair

  eqPair : (a b : E.Pair) → Dec (a ≡ b)
  eqPair (E.pair a b) (E.pair c d) with decEq a c | decEq b d
  ... | yes refl | yes refl = yes refl
  ... | no neq | _ = no (λ eq → neq (cong low eq))
  ... | _ | no neq = no (λ eq → neq (cong high eq))

  frame : Frame
  frame = record
    { C = E.Pair
    ; A = E.authority
    ; laws = E.pairLaws
    ; oneLeft = E.mulOneL
    ; cancel = E.pairCancel
    ; decEq = eqPair
    ; minusOne = E.embed minusOne
    ; minusHalf = E.embed minusHalf
    ; oneApart = λ eq → oneApart (cong low eq)
    ; minusOneSquare = trans (sym (E.embedMul minusOne minusOne))
        (cong E.embed minusOneSquare)
    ; halfWitness = trans (sym (E.embedMul minusHalf minusOne))
        (trans (cong E.embed halfWitness) (E.embedAdd minusHalf (P.oneCoefficient A)))
    }

  module Old = Calc F
  module New = Calc frame

  rootPowerDouble : ∀ n → New.pow E.alpha (twice n) ≡ E.embed (Old.pow root n)
  rootPowerDouble zero = refl
  rootPowerDouble (suc n) =
    trans (sym (E.mulAssoc E.alpha E.alpha (New.pow E.alpha (twice n))))
      (trans (cong₂ E._⊠_ E.alphaSquare (rootPowerDouble n))
        (sym (E.embedMul root (Old.pow root n))))

record Stage (n : Nat) : Set₁ where
  field
    frame : Frame
    root : Frame.C frame
    halfPower : Calc.pow frame root (halfOrder n) ≡ Frame.minusOne frame
open Stage public

initial : Stage zero
initial = record
  { frame = rationalFrame
  ; root = Frame.minusOne rationalFrame
  ; halfPower = Calc.oneRight rationalFrame (Frame.minusOne rationalFrame)
  }

extend : ∀ {n} → Stage n → Stage (suc n)
extend {n} s = record
  { frame = S.frame
  ; root = S.E.alpha
  ; halfPower = trans (S.rootPowerDouble (halfOrder n)) (cong S.E.embed (halfPower s))
  }
  where module S = Step (frame s) (root s)

stage : (n : Nat) → Stage n
stage zero = initial
stage (suc n) = extend (stage n)

fullPower : ∀ {n} (s : Stage n) →
  Calc.pow (frame s) (root s) (order n) ≡ P.oneCoefficient (Frame.A (frame s))
fullPower {n} s =
  trans (Calc.powTwice (frame s) (root s) (halfOrder n))
    (trans (cong₂ (P.multiplyCoefficient (Frame.A (frame s))) (halfPower s) (halfPower s))
      (Frame.minusOneSquare (frame s)))

-- Every depth is an actual, decidable finite-coordinate algebra.
-- No field irreducibility or faithful complex embedding has been asserted.
dyadicRoot : (n : Nat) → Frame.C (frame (stage n))
dyadicRoot n = root (stage n)

dyadicHalfPower : ∀ n → Calc.pow (frame (stage n)) (dyadicRoot n) (halfOrder n)
  ≡ Frame.minusOne (frame (stage n))
dyadicHalfPower n = halfPower (stage n)

dyadicFullPower : ∀ n → Calc.pow (frame (stage n)) (dyadicRoot n) (order n)
  ≡ P.oneCoefficient (Frame.A (frame (stage n)))
dyadicFullPower n = fullPower (stage n)
