module DASHI.Analysis.BishopOriginalFiniteCauchyWeightedExact where

-- Johl Brown / DASHI: all-degree finite convolution algebra on the
-- original Bishop setoid. Classical Cauchy products and formal derivative
-- retain prior art. No infinite rearrangement, quotient or new reals.
-- This is the finite chain-rule engine for the original Machin series.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Rational.Unnormalised using (0ℚᵘ; 1ℚᵘ)
import Real as R
import RealProperties as RP
import DASHI.Foundations.BishopFiniteDegreeOneGeometricIdentityExact as N

open R using (_+_; _*_; _≃_; 0ℝ; 1ℝ)
open RP using (≃-refl; ≃-symm; ≃-trans; +-cong; *-cong)
infix 4 _≈_
Series : Set
Series = Nat → R.ℝ

_≈_ : Series → Series → Set
a ≈ b = ∀ n → a n ≃ b n

shift : Series → Series
shift a n = a (suc n)

add : Series → Series → Series
add a b n = a n + b n

scale : R.ℝ → Series → Series
scale r a n = r * a n

nil : Series
nil n = 0ℝ

unit : Series
unit zero = 1ℝ
unit (suc n) = 0ℝ

-- Recursion is on the requested finite degree, not on a stream.
conv : Series → Series → Nat → R.ℝ
conv a b zero = a zero * b zero
conv a b (suc n) = a zero * b (suc n) + conv (shift a) b n

convCong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → conv a b ≈ conv a′ b′
convCong ea eb zero = *-cong (ea zero) (eb zero)
convCong ea eb (suc n) = +-cong (*-cong (ea zero) (eb (suc n))) (convCong (λ j → ea (suc j)) eb n)

addCong : ∀ {a a′ b b′} → a ≈ a′ → b ≈ b′ → add a b ≈ add a′ b′
addCong ea eb n = +-cong (ea n) (eb n)

scaleCong : ∀ {r s} {a b : Series} → r ≃ s → a ≈ b → scale r a ≈ scale s b
scaleCong er ea n = *-cong er (ea n)

addLeftBase : ∀ a b c → (a + b) * c ≃ (a * c) + (b * c)
addLeftBase a b c = let open RP.ℝ-Solver in
  solve 3 (λ a b c → (a ⊕ b) ⊗ c ⊜ (a ⊗ c) ⊕ (b ⊗ c)) ≃-refl a b c

addRightBase : ∀ a b c → a * (b + c) ≃ (a * b) + (a * c)
addRightBase a b c = let open RP.ℝ-Solver in
  solve 3 (λ a b c → a ⊗ (b ⊕ c) ⊜ (a ⊗ b) ⊕ (a ⊗ c)) ≃-refl a b c

shuffle : ∀ a b c d → (a + b) + (c + d) ≃ (a + c) + (b + d)
shuffle a b c d = let open RP.ℝ-Solver in
  solve 4 (λ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ⊜ (a ⊕ c) ⊕ (b ⊕ d)) ≃-refl a b c d

scaleLeftBase : ∀ r a b → (r * a) * b ≃ r * (a * b)
scaleLeftBase r a b = let open RP.ℝ-Solver in
  solve 3 (λ r a b → (r ⊗ a) ⊗ b ⊜ r ⊗ (a ⊗ b)) ≃-refl r a b

scaleRightBase : ∀ r a b → a * (r * b) ≃ r * (a * b)
scaleRightBase r a b = let open RP.ℝ-Solver in
  solve 3 (λ r a b → a ⊗ (r ⊗ b) ⊜ r ⊗ (a ⊗ b)) ≃-refl r a b

scaleSum : ∀ r a b → (r * a) + (r * b) ≃ r * (a + b)
scaleSum r a b = let open RP.ℝ-Solver in
  solve 3 (λ r a b → (r ⊗ a) ⊕ (r ⊗ b) ⊜ r ⊗ (a ⊕ b)) ≃-refl r a b

assocFinish : ∀ a b c d e → ((a * b) * c) + ((a * d) + e) ≃ (a * ((b * c) + d)) + e
assocFinish a b c d e = let open RP.ℝ-Solver in
  solve 5 (λ a b c d e → ((a ⊗ b) ⊗ c) ⊕ ((a ⊗ d) ⊕ e) ⊜ (a ⊗ ((b ⊗ c) ⊕ d)) ⊕ e) ≃-refl a b c d e

weightShiftRing : ∀ k a → (k + 1ℝ) * a ≃ (k * a) + a
weightShiftRing k a = let open RP.ℝ-Solver in
  solve 2 (λ k a → (k ⊕ Κ 1ℚᵘ) ⊗ a ⊜ (k ⊗ a) ⊕ a) ≃-refl k a

weightedHead : ∀ k a b → k * (a * b) ≃ a * (k * b)
weightedHead k a b = let open RP.ℝ-Solver in
  solve 3 (λ k a b → k ⊗ (a ⊗ b) ⊜ a ⊗ (k ⊗ b)) ≃-refl k a b

convAddL : ∀ a b c → conv (add a b) c ≈ add (conv a c) (conv b c)
convAddL a b c zero = addLeftBase (a zero) (b zero) (c zero)
convAddL a b c (suc n) =
  ≃-trans (+-cong (addLeftBase (a zero) (b zero) (c (suc n))) (convAddL (shift a) (shift b) c n))
    (shuffle (a zero * c (suc n)) (b zero * c (suc n)) (conv (shift a) c n) (conv (shift b) c n))

convAddR : ∀ a b c → conv a (add b c) ≈ add (conv a b) (conv a c)
convAddR a b c zero = addRightBase (a zero) (b zero) (c zero)
convAddR a b c (suc n) =
  ≃-trans (+-cong (addRightBase (a zero) (b (suc n)) (c (suc n))) (convAddR (shift a) b c n))
    (shuffle (a zero * b (suc n)) (a zero * c (suc n)) (conv (shift a) b n) (conv (shift a) c n))

convScaleL : ∀ r a b → conv (scale r a) b ≈ scale r (conv a b)
convScaleL r a b zero = scaleLeftBase r (a zero) (b zero)
convScaleL r a b (suc n) =
  ≃-trans (+-cong (scaleLeftBase r (a zero) (b (suc n))) (convScaleL r (shift a) b n))
    (scaleSum r (a zero * b (suc n)) (conv (shift a) b n))

convScaleR : ∀ r a b → conv a (scale r b) ≈ scale r (conv a b)
convScaleR r a b zero = scaleRightBase r (a zero) (b zero)
convScaleR r a b (suc n) =
  ≃-trans (+-cong (scaleRightBase r (a zero) (b (suc n))) (convScaleR r (shift a) b n))
    (scaleSum r (a zero * b (suc n)) (conv (shift a) b n))

convZeroL : ∀ a → conv nil a ≈ nil
convZeroL a zero = RP.*-zeroˡ (a zero)
convZeroL a (suc n) =
  ≃-trans (+-cong (RP.*-zeroˡ (a (suc n))) (convZeroL a n)) (RP.+-identityˡ 0ℝ)

convZeroR : ∀ a → conv a nil ≈ nil
convZeroR a zero = RP.*-zeroʳ (a zero)
convZeroR a (suc n) =
  ≃-trans (+-cong (RP.*-zeroʳ (a zero)) (convZeroR (shift a) n)) (RP.+-identityˡ 0ℝ)

convUnitL : ∀ a → conv unit a ≈ a
convUnitL a zero = RP.*-identityˡ (a zero)
convUnitL a (suc n) =
  ≃-trans (+-cong (RP.*-identityˡ (a (suc n))) (convZeroL a n)) (RP.+-identityʳ (a (suc n)))

convUnitR : ∀ a → conv a unit ≈ a
convUnitR a zero = RP.*-identityʳ (a zero)
convUnitR a (suc n) =
  ≃-trans (+-cong (RP.*-zeroʳ (a zero)) (convUnitR (shift a) n)) (RP.+-identityˡ (a (suc n)))

shiftConv : ∀ a b → shift (conv a b) ≈ add (scale (a zero) (shift b)) (conv (shift a) b)
shiftConv a b n = ≃-refl

convAssoc : ∀ a b c → conv (conv a b) c ≈ conv a (conv b c)
convAssoc a b c zero = scaleLeftBase (a zero) (b zero) (c zero)
convAssoc a b c (suc n) =
  ≃-trans (+-cong ≃-refl (convCong (shiftConv a b) (λ _ → ≃-refl) n))
  (≃-trans (+-cong ≃-refl (convAddL (scale (a zero) (shift b)) (conv (shift a) b) c n))
  (≃-trans (+-cong ≃-refl (+-cong (convScaleL (a zero) (shift b) c n) (convAssoc (shift a) b c n)))
    (assocFinish (a zero) (b zero) (c (suc n)) (conv (shift b) c n) (conv (shift a) (conv b c) n))))

weight : Series → Series
weight a n = N.natReal n * a n

weightShift : ∀ a → shift (weight a) ≈ add (weight (shift a)) (shift a)
weightShift a n = ≃-trans (*-cong (N.natRealSuccessor n) ≃-refl) (weightShiftRing (N.natReal n) (a (suc n)))

weightZero : ∀ a → weight a zero ≃ 0ℝ
weightZero a = RP.*-zeroˡ (a zero)

weightConv : ∀ a b → weight (conv a b) ≈ add (conv (weight a) b) (conv a (weight b))
weightConv a b zero =
  ≃-trans (weightZero (conv a b))
    (≃-symm (≃-trans (+-cong (*-cong (weightZero a) ≃-refl) (*-cong ≃-refl (weightZero b)))
      (≃-trans (+-cong (RP.*-zeroˡ (b zero)) (RP.*-zeroʳ (a zero))) (RP.+-identityˡ 0ℝ))))
weightConv a b (suc n) =
  let
    k = N.natReal (suc n)
    head = a zero * b (suc n)
    tail = conv (shift a) b n
    l = conv (weight (shift a)) b n
    r = conv (shift a) (weight b) n
    open RP.ℝ-Solver
    lhs : k * (head + tail) ≃ (a zero * weight b (suc n)) + ((l + r) + tail)
    lhs =
      ≃-trans (addRightBase k head tail)
        (+-cong (weightedHead k (a zero) (b (suc n)))
          (≃-trans (*-cong (N.natRealSuccessor n) ≃-refl)
            (≃-trans (weightShiftRing (N.natReal n) tail)
              (+-cong (weightConv (shift a) b n) ≃-refl))))
    rhs : add (conv (weight a) b) (conv a (weight b)) (suc n)
      ≃ (l + tail) + (a zero * weight b (suc n) + r)
    rhs = +-cong
      (≃-trans (+-cong (*-cong (weightZero a) ≃-refl)
        (≃-trans (convCong (weightShift a) (λ _ → ≃-refl) n)
          (convAddL (weight (shift a)) (shift a) b n)))
        (≃-trans (+-cong (RP.*-zeroˡ (b (suc n))) ≃-refl) (RP.+-identityˡ (l + tail))))
      ≃-refl
  in ≃-trans lhs
    (≃-trans (solve 4 (λ h l r t → h ⊕ ((l ⊕ r) ⊕ t) ⊜ (l ⊕ t) ⊕ (h ⊕ r))
      ≃-refl (a zero * weight b (suc n)) l r tail) (≃-symm rhs))

-- A finite outer sum, not an infinite formal sum.
sum : (Nat → Series) → Nat → Series
sum a zero = nil
sum a (suc m) = add (sum a m) (a m)

sumCong : ∀ a b m → (∀ j → a j ≈ b j) → sum a m ≈ sum b m
sumCong a b zero eq n = ≃-refl
sumCong a b (suc m) eq n = +-cong (sumCong a b m eq n) (eq m n)

convSumR : ∀ a b m → conv a (sum b m) ≈ sum (λ j → conv a (b j)) m
convSumR a b zero = convZeroR a
convSumR a b (suc m) n =
  ≃-trans (convAddR a (sum b m) (b m) n) (+-cong (convSumR a b m n) ≃-refl)

weightAdd : ∀ a b → weight (add a b) ≈ add (weight a) (weight b)
weightAdd a b n = addRightBase (N.natReal n) (a n) (b n)

weightSum : ∀ a m → weight (sum a m) ≈ sum (λ j → weight (a j)) m
weightSum a zero n = RP.*-zeroʳ (N.natReal n)
weightSum a (suc m) n = ≃-trans (weightAdd (sum a m) (a m) n)
  (+-cong (weightSum a m n) ≃-refl)

-- Prefix locality for an arbitrary actual coefficient stream.
-- The finite convolution at degree n cannot inspect larger indices.
data _≤_ : Nat → Nat → Set where
  z≤ : ∀ {n} → zero ≤ n
  s≤ : ∀ {a b} → a ≤ b → suc a ≤ suc b

leRefl : ∀ n → n ≤ n
leRefl zero = z≤
leRefl (suc n) = s≤ (leRefl n)

leStep : ∀ {a b} → a ≤ b → a ≤ suc b
leStep z≤ = z≤
leStep (s≤ p) = s≤ (leStep p)

convLocal : ∀ a a′ b b′ n →
  (∀ j → j ≤ n → a j ≃ a′ j) →
  (∀ j → j ≤ n → b j ≃ b′ j) →
  conv a b n ≃ conv a′ b′ n
convLocal a a′ b b′ zero ea eb = *-cong (ea zero z≤) (eb zero z≤)
convLocal a a′ b b′ (suc n) ea eb =
  +-cong (*-cong (ea zero z≤) (eb (suc n) (leRefl (suc n))))
    (convLocal (shift a) (shift a′) b b′ n (λ j p → ea (suc j) (s≤ p)) (λ j p → eb j (leStep p)))

-- The second-head form is derived, rather than a second convolution.
lastHead : ∀ a b n → conv a b (suc n) ≃ a (suc n) * b zero + conv a (shift b) n
lastHead a b zero =
  let open RP.ℝ-Solver in solve 4
    (λ a b c d → a ⊗ d ⊕ b ⊗ c ⊜ b ⊗ c ⊕ a ⊗ d)
    ≃-refl (a zero) (a 1) (b zero) (b 1)
lastHead a b (suc n) =
  ≃-trans (+-cong ≃-refl (lastHead (shift a) b n))
    (let open RP.ℝ-Solver in solve 3
      (λ x y z → x ⊕ (y ⊕ z) ⊜ y ⊕ (x ⊕ z))
      ≃-refl (a zero * b (suc (suc n))) (a (suc (suc n)) * b zero)
      (conv (shift a) (shift b) n))

convComm : ∀ a b → conv a b ≈ conv b a
convComm a b zero = RP.*-comm (a zero) (b zero)
convComm a b (suc n) =
  ≃-trans (+-cong (RP.*-comm (a zero) (b (suc n))) (convComm (shift a) b n))
    (≃-symm (lastHead b a n))

weightScale : ∀ r a → weight (scale r a) ≈ scale r (weight a)
weightScale r a n = let open RP.ℝ-Solver in solve 3
  (λ k r a → k ⊗ (r ⊗ a) ⊜ r ⊗ (k ⊗ a))
  ≃-refl (N.natReal n) r (a n)

weightUnit : weight unit ≈ nil
weightUnit zero = weightZero unit
weightUnit (suc n) = RP.*-zeroʳ (N.natReal (suc n))

scaleZero : ∀ a → scale 0ℝ a ≈ nil
scaleZero a n = RP.*-zeroˡ (a n)

scaleOne : ∀ a → scale 1ℝ a ≈ a
scaleOne a n = RP.*-identityˡ (a n)

scaleScale : ∀ r s a → scale r (scale s a) ≈ scale (r * s) a
scaleScale r s a n = let open RP.ℝ-Solver in solve 3
  (λ r s x → r ⊗ (s ⊗ x) ⊜ (r ⊗ s) ⊗ x) ≃-refl r s (a n)

-- Zero below the given degree. A positive-degree input cannot
-- contribute to an outer power beyond the requested degree.
BelowZero : Nat → Series → Set
BelowZero k a = ∀ j → suc j ≤ k → a j ≃ 0ℝ

convRaise : ∀ a b k → a zero ≃ 0ℝ → BelowZero k b → BelowZero (suc k) (conv a b)
convRaise a b k a0 bz zero proof =
  ≃-trans (*-cong a0 ≃-refl) (RP.*-zeroˡ (b zero))
convRaise a b zero a0 bz (suc j) (s≤ ())
convRaise a b (suc k) a0 bz (suc j) (s≤ (s≤ p)) =
  ≃-trans (+-cong (*-cong a0 ≃-refl)
    (convLocal (shift a) (shift a) b nil j
      (λ _ _ → ≃-refl) (λ l l≤j → bz l (s≤ (leTrans l≤j p)))))
    (≃-trans (+-cong (RP.*-zeroˡ (b (suc j))) (convZeroR (shift a) j))
      (RP.+-identityˡ 0ℝ))
  where
  leTrans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
  leTrans z≤ q = z≤
  leTrans (s≤ p) (s≤ q) = s≤ (leTrans p q)
