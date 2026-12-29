module DASHI.Analysis.RationalFiniteDegreeCauchyDerivativeExact where

-- Johl Brown / DASHI: finite-degree Cauchy coefficient algebra over the
-- existing stdlib rational carrier. Each coefficient only uses a finite
-- convolution. This is not analytic differentiation or a limit exchange.
-- Classical formal power-series derivative and Cauchy product retained.
-- Source-written, not kernel checked.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)

Series : Set
Series = Nat → ℚ

natQ : Nat → ℚ
natQ zero = 0ℚ
natQ (suc n) = natQ n + 1ℚ

shift : Series → Series
shift f n = f (suc n)

sum : Series → Series → Series
sum f g n = f n + g n

scale : ℚ → Series → Series
scale a f n = a * f n

zeroS unitS : Series
zeroS n = 0ℚ
unitS zero = 1ℚ
unitS (suc n) = 0ℚ

conv : Series → Series → Series
conv f g zero = f zero * g zero
conv f g (suc n) = f zero * g (suc n) + conv (shift f) g n

D : Series → Series
D f n = natQ (suc n) * f (suc n)

convCong : ∀ {f f' g g'} → (∀ n → f n ≡ f' n) → (∀ n → g n ≡ g' n) →
  ∀ n → conv f g n ≡ conv f' g' n
convCong p q zero = cong₂ _*_ (p zero) (q zero)
convCong p q (suc n) =
  cong₂ _+_ (cong₂ _*_ (p zero) (q (suc n))) (convCong (λ j → p (suc j)) q n)

convAddL : ∀ f g h n → conv (sum f g) h n ≡ conv f h n + conv g h n
convAddL f g h zero = let a = f zero; b = g zero; c = h zero in solve (a ∷ b ∷ c ∷ [])
convAddL f g h (suc n) =
  trans (cong (λ r → (f zero + g zero) * h (suc n) + r)
    (convAddL (shift f) (shift g) h n))
    (let a = f zero; b = g zero; c = h (suc n);
         u = conv (shift f) h n; v = conv (shift g) h n
     in solve (a ∷ b ∷ c ∷ u ∷ v ∷ []))

convAddR : ∀ f g h n → conv f (sum g h) n ≡ conv f g n + conv f h n
convAddR f g h zero = let a = f zero; b = g zero; c = h zero in solve (a ∷ b ∷ c ∷ [])
convAddR f g h (suc n) =
  trans (cong (λ r → f zero * (g (suc n) + h (suc n)) + r)
    (convAddR (shift f) g h n))
    (let a = f zero; b = g (suc n); c = h (suc n);
         u = conv (shift f) g n; v = conv (shift f) h n
     in solve (a ∷ b ∷ c ∷ u ∷ v ∷ []))

convScaleL : ∀ a f g n → conv (scale a f) g n ≡ a * conv f g n
convScaleL a f g zero = let b = f zero; c = g zero in solve (a ∷ b ∷ c ∷ [])
convScaleL a f g (suc n) =
  trans (cong (λ r → (a * f zero) * g (suc n) + r) (convScaleL a (shift f) g n))
    (let b = f zero; c = g (suc n); u = conv (shift f) g n in solve (a ∷ b ∷ c ∷ u ∷ []))

convScaleR : ∀ a f g n → conv f (scale a g) n ≡ a * conv f g n
convScaleR a f g zero = let b = f zero; c = g zero in solve (a ∷ b ∷ c ∷ [])
convScaleR a f g (suc n) =
  trans (cong (λ r → f zero * (a * g (suc n)) + r) (convScaleR a (shift f) g n))
    (let b = f zero; c = g (suc n); u = conv (shift f) g n in solve (a ∷ b ∷ c ∷ u ∷ []))

convZeroL : ∀ f n → conv zeroS f n ≡ 0ℚ
convZeroL f zero = let x = f zero in solve (x ∷ [])
convZeroL f (suc n) =
  trans (cong (λ r → 0ℚ * f (suc n) + r) (convZeroL f n))
    (let x = f (suc n) in solve (x ∷ []))

convZeroR : ∀ f n → conv f zeroS n ≡ 0ℚ
convZeroR f zero = let x = f zero in solve (x ∷ [])
convZeroR f (suc n) =
  trans (cong (λ r → f zero * 0ℚ + r) (convZeroR (shift f) n))
    (let x = f zero in solve (x ∷ []))

convUnitL : ∀ f n → conv unitS f n ≡ f n
convUnitL f zero = let x = f zero in solve (x ∷ [])
convUnitL f (suc n) =
  trans (cong (λ r → 1ℚ * f (suc n) + r) (convZeroL f n))
    (let x = f (suc n) in solve (x ∷ []))

-- The right-end recurrence is derived from the left-head recursion.
rightEnd : ∀ f g n → conv f g (suc n) ≡ f (suc n) * g zero + conv f (shift g) n
rightEnd f g zero = let a = f zero; b = f 1; c = g zero; d = g 1
  in solve (a ∷ b ∷ c ∷ d ∷ [])
rightEnd f g (suc n) =
  trans (cong (λ r → f zero * g (suc (suc n)) + r) (rightEnd (shift f) g n))
    (let a = f zero; b = g (suc (suc n)); c = f (suc (suc n)); d = g zero;
         u = conv (shift f) (shift g) n
     in solve (a ∷ b ∷ c ∷ d ∷ u ∷ []))

convComm : ∀ f g n → conv f g n ≡ conv g f n
convComm f g zero = let a = f zero; b = g zero in solve (a ∷ b ∷ [])
convComm f g (suc n) =
  trans (rightEnd f g n)
    (trans (cong (λ r → f (suc n) * g zero + r) (convComm f (shift g) n))
      (let a = f (suc n); b = g zero; u = conv (shift g) f n in solve (a ∷ b ∷ u ∷ [])))

convUnitR : ∀ f n → conv f unitS n ≡ f n
convUnitR f n = trans (convComm f unitS n) (convUnitL f n)

convAssoc : ∀ f g h n → conv (conv f g) h n ≡ conv f (conv g h) n
convAssoc f g h zero = let a = f zero; b = g zero; c = h zero in solve (a ∷ b ∷ c ∷ [])
convAssoc f g h (suc n) =
  trans (cong (λ r → (f zero * g zero) * h (suc n) + r)
    (convAddL (scale (f zero) (shift g)) (conv (shift f) g) h n))
    (trans (cong (λ r → (f zero * g zero) * h (suc n) + r)
      (cong₂ _+_ (convScaleL (f zero) (shift g) h n) (convAssoc (shift f) g h n)))
      (let a = f zero; b = g zero; c = h (suc n);
           u = conv (shift g) h n; v = conv (shift f) (conv g h) n
       in solve (a ∷ b ∷ c ∷ u ∷ v ∷ [])))

shiftD : ∀ f n → shift (D f) n ≡ sum (D (shift f)) (shift (shift f)) n
shiftD f n = let r = natQ (suc n); x = f (suc (suc n)) in solve (r ∷ x ∷ [])

-- All-degree formal product rule. Proof is finite induction on degree.
-- The term split is exactly (n+2) = (n+1) + 1, rather than a derivative
-- of a limit or an imported chain-rule premise.
derivativeProduct : ∀ f g n → D (conv f g) n ≡ sum (conv (D f) g) (conv f (D g)) n
derivativeProduct f g zero =
  let a = f zero; b = f 1; c = g zero; d = g 1 in solve (a ∷ b ∷ c ∷ d ∷ [])
derivativeProduct f g (suc n) =
  trans first
    (trans
      (cong (λ q → u + q + a * ((r + 1ℚ) * b))
        (derivativeProduct (shift f) g n))
      (trans second
        (trans (cong (λ q → f 1 * g (suc n) + q + (a * ((r + 1ℚ) * b) + conv (shift f) (D g) n))
          (trans (sym (convAddL (D (shift f)) (shift (shift f)) g n))
            (convCong (λ j → sym (shiftD f j)) (λ _ → refl) n)))
          (let c = f 1; d = g (suc n); e = conv (shift (D f)) g n;
               w = conv (shift f) (D g) n
           in solve (r ∷ a ∷ b ∷ c ∷ d ∷ e ∷ w ∷ [])))))
  where
  r = natQ (suc n)
  a = f zero
  b = g (suc (suc n))
  u = conv (shift f) g (suc n)
  first : (r + 1ℚ) * (a * b + u) ≡ u + r * u + a * ((r + 1ℚ) * b)
  first = solve (r ∷ a ∷ b ∷ u ∷ [])
  second :
    u + (conv (D (shift f)) g n + conv (shift f) (D g) n) + a * ((r + 1ℚ) * b)
    ≡ f 1 * g (suc n) + (conv (D (shift f)) g n + conv (shift (shift f)) g n)
        + (a * ((r + 1ℚ) * b) + conv (shift f) (D g) n)
  second = let c = f 1; d = g (suc n); e = conv (shift (shift f)) g n;
               v = conv (D (shift f)) g n; w = conv (shift f) (D g) n
           in solve (r ∷ a ∷ b ∷ c ∷ d ∷ e ∷ v ∷ w ∷ [])

Dadd : ∀ f g n → D (sum f g) n ≡ sum (D f) (D g) n
Dadd f g n = let a = natQ (suc n); b = f (suc n); c = g (suc n)
  in solve (a ∷ b ∷ c ∷ [])

Dscale : ∀ a f n → D (scale a f) n ≡ scale a (D f) n
Dscale a f n = let b = natQ (suc n); c = f (suc n) in solve (a ∷ b ∷ c ∷ [])

pow : Series → Nat → Series
pow f zero = unitS
pow f (suc n) = conv f (pow f n)

Dunit : ∀ n → D unitS n ≡ 0ℚ
Dunit n = let a = natQ (suc n) in solve (a ∷ [])

-- The exact finite power chain rule; exponent one base uses the actual
-- unit and zero convolution laws. No assumed formal derivative structure.
powerDerivative : ∀ f m n → D (pow f (suc m)) n ≡
  scale (natQ (suc m)) (conv (D f) (pow f m)) n
powerDerivative f zero n =
  trans (derivativeProduct f unitS n)
    (trans (cong (conv (D f) unitS n +_)
      (trans (convCong (λ _ → refl) Dunit n) (convZeroR f n)))
      (let a = conv (D f) unitS n in solve (a ∷ [])))
powerDerivative f (suc m) n =
  trans (derivativeProduct f (pow f (suc m)) n)
    (trans (cong (conv (D f) (pow f (suc m)) n +_)
      (trans (convCong (λ _ → refl) (powerDerivative f m) n)
        (trans (convScaleR (natQ (suc m)) f (conv (D f) (pow f m)) n)
          (cong (natQ (suc m) *_) swap))))
      (let r = natQ (suc m); a = conv (D f) (pow f (suc m)) n in solve (r ∷ a ∷ [])))
  where
  swap : conv f (conv (D f) (pow f m)) n ≡ conv (D f) (pow f (suc m)) n
  swap = trans (sym (convAssoc f (D f) (pow f m) n))
    (trans (convCong (convComm f (D f)) (λ _ → refl) n)
      (convAssoc (D f) f (pow f m) n))
