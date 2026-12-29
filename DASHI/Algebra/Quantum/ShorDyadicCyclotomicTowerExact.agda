module DASHI.Algebra.Quantum.ShorDyadicCyclotomicTowerExact where

-- Reuse the rank-two multiplication of Cut44 as a successive root tower:
-- Q(-1) = Q, adjoining a square root doubles the cyclic order.
-- The coefficient frame has a dummy singleton phase index; actual
-- Fin Q characters are constructed separately from powers of the root.
open import DASHI.Core.Prelude
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; normalize)
import Data.Rational.Base as Rat
import Data.Fin.Base as Fin
open import Data.List.Base using (allFin)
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
    minusOne minusHalf positiveHalf : C
    halfAdd : P.addCoefficient A positiveHalf positiveHalf ≡ P.oneCoefficient A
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

  powOfPow : ∀ r n m → pow (pow r n) m ≡ pow r (m * n)
  powOfPow r n zero = refl
  powOfPow r n (suc m) =
    trans (cong (pow r n ⊗_) (powOfPow r n m))
      (sym (powAdd r n (m * n)))

  powCommute : ∀ r n m → pow (pow r n) m ≡ pow (pow r m) n
  powCommute r n m =
    trans (powOfPow r n m)
      (trans (cong (pow r) (*-comm m n)) (sym (powOfPow r m n)))

  evenMinusOne : ∀ n → pow minusOne (twice n) ≡ u
  evenMinusOne zero = refl
  evenMinusOne (suc n) =
    trans (sym (B.FiniteSumAlgebra.sumMulAssociative laws minusOne minusOne
      (pow minusOne (twice n))))
      (trans (cong₂ _⊗_ minusOneSquare (evenMinusOne n)) (oneLeft u))

  oddMinusOne : ∀ n → pow minusOne (suc (twice n)) ≡ minusOne
  oddMinusOne n = trans (cong (minusOne ⊗_) (evenMinusOne n)) (oneRight minusOne)


  count : Nat → C
  count zero = z
  count (suc k) = u ⊕ count k

  countAdd : ∀ a b → count (a + b) ≡ count a ⊕ count b
  countAdd zero b = sym (B.FiniteSumAlgebra.sumAddZeroLeft laws (count b))
  countAdd (suc a) b = trans (cong (u ⊕_) (countAdd a b))
    (sym (B.FiniteSumAlgebra.sumAddAssoc laws u (count a) (count b)))

  countTwice : ∀ k → count (twice k) ≡ count k ⊕ count k
  countTwice k = trans (cong count (twiceAdd k)) (countAdd k k)

  countSum : ∀ k → K.prefix k (λ _ → u) ≡ count k
  countSum zero = refl
  countSum (suc k) = trans (K.front k (λ _ → u))
    (cong (u ⊕_) (countSum k))

  scaleDouble : ∀ beta k → beta ⊗ count k ≡ u →
    (positiveHalf ⊗ beta) ⊗ count (twice k) ≡ u
  scaleDouble beta k h =
    trans (B.FiniteSumAlgebra.sumMulAssociative laws positiveHalf beta (count (twice k)))
      (trans (cong (λ x → positiveHalf ⊗ (beta ⊗ x)) (countTwice k))
        (trans (cong (positiveHalf ⊗_) (B.FiniteSumAlgebra.sumMulDistributesLeft laws beta (count k) (count k)))
          (trans (cong (positiveHalf ⊗_) (cong₂ _⊕_ h h))
            (trans (B.FiniteSumAlgebra.sumMulDistributesLeft laws positiveHalf u u)
              (trans (cong₂ _⊕_ (oneRight positiveHalf) (oneRight positiveHalf)) halfAdd)))))

  sumPower : C → Nat → C
  sumPower r n = K.prefix n (pow r)

  shiftEquation : ∀ r n → (r ⊗ sumPower r n) ⊕ u ≡ sumPower r n ⊕ pow r n
  shiftEquation r n =
    trans (B.FiniteSumAlgebra.sumAddComm laws (r ⊗ sumPower r n) u)
      (trans (cong (u ⊕_)
        (sym (B.sumAllScaleLeft (M.ops A) laws r (allFin n)
          (λ i → pow r (Fin.toℕ i)))))
        (trans (sym (K.front n (pow r))) (K.end n (pow r))))

  differenceInverse : C → Nat → C
  differenceInverse r n = minusHalf ⊗ sumPower r n

  -- Telescope first, then multiply by -1/2. The only division
  -- required is already in the original rational base.
  differenceExact : ∀ r n → pow r n ≡ minusOne →
    differenceInverse r n ⊗ r ≡ differenceInverse r n ⊕ u
  differenceExact r n hit =
    let w = differenceInverse r n
        S = sumPower r n
        m = minusHalf
        assoc = B.FiniteSumAlgebra.sumMulAssociative laws
        comm = B.FiniteSumAlgebra.sumMulCommutative laws
        dist = B.FiniteSumAlgebra.sumMulDistributesLeft laws
        addComm = B.FiniteSumAlgebra.sumAddComm laws
        addAssoc = B.FiniteSumAlgebra.sumAddAssoc laws
    in cancel m (w ⊗ r) (w ⊕ u)
      (trans (addComm m (w ⊗ r))
        (trans (cong (_⊕ m) (trans (assoc m S r)
          (cong (m ⊗_) (comm S r))))
          (trans (cong ((m ⊗ (r ⊗ S)) ⊕_) (sym (oneRight m)))
            (trans (sym (dist m (r ⊗ S) u))
              (trans (cong (m ⊗_) (shiftEquation r n))
                (trans (dist m S (pow r n))
                  (trans (cong (w ⊕_) (trans (cong (m ⊗_) hit) halfWitness))
                    (trans (sym (addAssoc w m u))
                      (trans (cong (_⊕ u) (addComm w m)) (addAssoc m w u))))))))))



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
  ; positiveHalf = normalize 1 2
  ; halfAdd = solve-∀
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
    ; positiveHalf = E.embed positiveHalf
    ; halfAdd = trans (sym (E.embedAdd positiveHalf positiveHalf)) (cong E.embed halfAdd)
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


  countEmbed : ∀ k → New.count k ≡ E.embed (Old.count k)
  countEmbed zero = refl
  countEmbed (suc k) =
    trans (cong (E.onePair E.⊞_) (countEmbed k))
      (sym (E.embedAdd (P.oneCoefficient A) (Old.count k)))

  scaleEmbed : ∀ beta k → Old._⊗_ beta (Old.count k) ≡ Old.u →
    New._⊗_ (E.embed beta) (New.count k) ≡ New.u
  scaleEmbed beta k h =
    trans (cong (E.embed beta E.⊠_) (countEmbed k))
      (trans (sym (E.embedMul beta (Old.count k))) (cong E.embed h))

record Stage (n : Nat) : Set₁ where
  field
    frame : Frame
    root beta : Frame.C frame
    scaleLaw : P.multiplyCoefficient (Frame.A frame) beta (Calc.count frame (order n)) ≡ P.oneCoefficient (Frame.A frame)
    halfPower : Calc.pow frame root (halfOrder n) ≡ Frame.minusOne frame
open Stage public

initial : Stage zero
initial = record
  { frame = rationalFrame
  ; root = Frame.minusOne rationalFrame
  ; beta = Frame.positiveHalf rationalFrame
  ; scaleLaw = solve-∀
  ; halfPower = Calc.oneRight rationalFrame (Frame.minusOne rationalFrame)
  }

extend : ∀ {n} → Stage n → Stage (suc n)
extend {n} s = record
  { frame = S.frame
  ; root = S.E.alpha
  ; beta = S.New._⊗_ (Frame.positiveHalf S.frame) (S.E.embed (beta s))
  ; scaleLaw = S.New.scaleDouble (S.E.embed (beta s)) (order n)
      (S.scaleEmbed (beta s) (order n) (scaleLaw s))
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


-- Every positive exponent strictly below the full order reaches -1
-- at some positive power. This pays the dyadic primitive-difference
-- witness without invoking irreducibility or a general field inverse.
parity : (d : Nat) → (Σ Nat (λ k → d ≡ twice k)) ⊎
  (Σ Nat (λ k → d ≡ suc (twice k)))
parity zero = inj₁ (zero , refl)
parity (suc zero) = inj₂ (zero , refl)
parity (suc (suc d)) with parity d
... | inj₁ (k , eq) = inj₁ (suc k , cong suc (cong suc eq))
... | inj₂ (k , eq) = inj₂ (suc k , cong suc (cong suc eq))

twiceReflect : ∀ a b → twice a < twice b → a < b
twiceReflect zero zero ()
twiceReflect zero (suc b) _ = s≤s z≤n
twiceReflect (suc a) zero ()
twiceReflect (suc a) (suc b) (s≤s (s≤s h)) =
  s≤s (twiceReflect a b h)

HalfHit : ∀ {n} (s : Stage n) → Nat → Set
HalfHit s d = Σ Nat λ h → Calc.pow (frame s)
  (Calc.pow (frame s) (root s) d) (suc h) ≡ Frame.minusOne (frame s)

halfOrderPositive : ∀ n → Σ Nat (λ k → halfOrder n ≡ suc k)
halfOrderPositive zero = zero , refl
halfOrderPositive (suc n) with halfOrderPositive n
... | k , eq = suc (twice k) , cong twice eq

oddHit : ∀ {n} (s : Stage n) k → HalfHit s (suc (twice k))
oddHit {n} s k with halfOrderPositive n
... | h , eq = h ,
  trans (cong (C.pow (C.pow (root s) (suc (twice k)))) (sym eq))
    (trans (C.powCommute (root s) (suc (twice k)) (halfOrder n))
      (trans (cong (λ x → C.pow x (suc (twice k))) (halfPower s))
        (C.oddMinusOne k)))
  where module C = Calc (frame s)

halfHit : ∀ n d → (d ≡ zero → ⊥) → d < order n → HalfHit (stage n) d
halfHit zero zero nz bound = ⊥-elim (nz refl)
halfHit zero (suc zero) nz bound = oddHit initial zero
halfHit zero (suc (suc d)) nz (s≤s (s≤s ()))
halfHit (suc n) d nz bound with parity d
... | inj₂ (k , refl) = oddHit (stage (suc n)) k
... | inj₁ (k , refl) with halfHit n k
  (λ eq → nz (cong twice eq)) (twiceReflect k (order n) bound)
...   | h , proof = h ,
  trans (cong (λ x → S.New.pow x (suc h)) (S.rootPowerDouble k))
    (trans (S.E.powerEmbed (S.Old.pow (root (stage n)) k) (suc h))
      (cong S.E.embed proof))
  where module S = Step (frame (stage n)) (root (stage n))

-- Explicit witness for (zeta^d - 1)^(-1) at each nontrivial
-- character. No arbitrary inversion of coefficient elements.
characterDifference : ∀ n d → (d ≡ zero → ⊥) → d < order n →
  Σ (Frame.C (frame (stage n))) (λ w →
    P.multiplyCoefficient (Frame.A (frame (stage n))) w
      (Calc.pow (frame (stage n)) (dyadicRoot n) d)
      ≡ P.addCoefficient (Frame.A (frame (stage n))) w
        (P.oneCoefficient (Frame.A (frame (stage n)))))
characterDifference n d nz bound with halfHit n d nz bound
... | h , hit = C.differenceInverse (C.pow (dyadicRoot n) d) (suc h) ,
  C.differenceExact (C.pow (dyadicRoot n) d) (suc h) hit
  where module C = Calc (frame (stage n))
