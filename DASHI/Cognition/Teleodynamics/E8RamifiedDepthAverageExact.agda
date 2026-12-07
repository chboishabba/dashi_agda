module DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact where

-- JMD/DASHI, ChatGPT-assisted. Classical ramified digits and Haar averages
-- retain separate mathematical provenance. Reuses the original E8 U,R
-- section and the existing prefix/inverse-limit owners. The digit address
-- is a set chart, not a coordinatewise additive group isomorphism.
-- Source-written; kernel acceptance pending.

open import DASHI.Core.Prelude using (Nat; zero; suc; _≡_; refl; cong; cong₂; sym; trans)
open import Data.Vec.Base using (Vec; []; _∷_)
open import DASHI.Algebra.Trit using (zer)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; _/_)
open import Data.Integer using (+_)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Cognition.Teleodynamics.E8RamifiedWaveRefinementExact as W
import DASHI.Mathematics.Topology.AlexanderHornedNativeBalancedTernaryEndTowerExact as End
import DASHI.Core.MultiscaleMDL as MDL
import DASHI.Foundations.InverseLimitClopenRefinement as Limit
import DASHI.Biology.EisensteinNineRingInterferenceExact as E

Digit : Set
Digit = W.Word 4

Address : Nat → Set
Address n = Vec Digit n

zeroDigit : Digit
zeroDigit = zer ∷ zer ∷ zer ∷ zer ∷ []

lastDigit : ∀ {n} → Address (suc n) → Digit
lastDigit (a ∷ []) = a
lastDigit (a ∷ b ∷ xs) = lastDigit (b ∷ xs)

rejoin : ∀ {n} (xs : Address (suc n)) →
  End.snoc (End.dropLast xs) (lastDigit xs) ≡ xs
rejoin (a ∷ []) = refl
rejoin (a ∷ b ∷ xs) = cong (a ∷_) (rejoin (b ∷ xs))

addressCarrier : MDL.MultiscaleCarrier
addressCarrier = record
  { Carrier = Address
  ; project = End.dropLast
  ; lift = λ xs → End.snoc xs zeroDigit
  ; project-lift = λ xs → End.dropLastSnoc xs zeroDigit
  }

addressResidual : MDL.ResidualCodec addressCarrier
addressResidual = record
  { Residual = λ _ → Digit
  ; residual = lastDigit
  ; reconstruct = End.snoc
  ; reconstruct-project-residual = rejoin
  }

addressTower : Limit.RefinementTower
addressTower = record { State = Address ; project = λ _ → End.dropLast }

prefix : (Nat → Digit) → (n : Nat) → Address n
prefix f zero = []
prefix f (suc n) = End.snoc (prefix f n) (f n)

history : (Nat → Digit) → Limit.InverseLimit addressTower
history f = record
  { atDepth = prefix f
  ; compatible = λ n → End.dropLastSnoc (prefix f n) (f n)
  }

-- Average along one ternary coordinate, then group four such coordinates
-- into one ramified digit. A scalar field uses rational amplitudes;
-- a complex/Eisenstein field is two such fields, averaged componentwise.

data Field : Nat → Set where
  scalar : ℚ → Field zero
  branch : ∀ {n} → Field n → Field n → Field n → Field (suc n)

zip : ∀ {n} → (ℚ → ℚ → ℚ) → Field n → Field n → Field n
zip op (scalar a) (scalar b) = scalar (op a b)
zip op (branch a b c) (branch d e f) =
  branch (zip op a d) (zip op b e) (zip op c f)

qThird : ℚ
qThird = (+ 1) / 3

mean : ℚ → ℚ → ℚ → ℚ
mean a b c = qThird * (a + b + c)

meanConstant : (a : ℚ) → mean a a a ≡ a
meanConstant = Ring.solve-∀

meanDifference : (a b c d e f : ℚ) →
  mean (a - d) (b - e) (c - f) ≡ mean a b c - mean d e f
meanDifference = Ring.solve-∀

meanLast : ∀ {n} → Field (suc n) → Field n
meanLast {zero} (branch (scalar a) (scalar b) (scalar c)) =
  scalar (mean a b c)
meanLast {suc n} (branch a b c) =
  branch (meanLast a) (meanLast b) (meanLast c)

liftLast : ∀ {n} → Field n → Field (suc n)
liftLast (scalar a) = branch (scalar a) (scalar a) (scalar a)
liftLast (branch a b c) = branch (liftLast a) (liftLast b) (liftLast c)

meanLift : ∀ {n} (f : Field n) → meanLast (liftLast f) ≡ f
meanLift (scalar a) = cong scalar (meanConstant a)
meanLift (branch a b c)
  rewrite meanLift a | meanLift b | meanLift c = refl

meanSub : ∀ {n} (f g : Field (suc n)) →
  meanLast (zip _-_ f g) ≡ zip _-_ (meanLast f) (meanLast g)
meanSub {zero} (branch (scalar a) (scalar b) (scalar c))
               (branch (scalar d) (scalar e) (scalar f)) =
  cong scalar (meanDifference a b c d e f)
meanSub {suc n} (branch a b c) (branch d e f)
  rewrite meanSub a d | meanSub b e | meanSub c f = refl

zeroField : (n : Nat) → Field n
zeroField zero = scalar 0ℚ
zeroField (suc n) = branch (zeroField n) (zeroField n) (zeroField n)

selfDifference : (a : ℚ) → a - a ≡ 0ℚ
selfDifference = Ring.solve-∀

zipSelfDifference : ∀ {n} (f : Field n) →
  zip _-_ f f ≡ zeroField n
zipSelfDifference (scalar a) = cong scalar (selfDifference a)
zipSelfDifference (branch a b c)
  rewrite zipSelfDifference a | zipSelfDifference b | zipSelfDifference c = refl

scalarReopen : (a b : ℚ) → b + (a - b) ≡ a
scalarReopen = Ring.solve-∀

zipReopen : ∀ {n} (f g : Field n) →
  zip _+_ g (zip _-_ f g) ≡ f
zipReopen (scalar a) (scalar b) = cong scalar (scalarReopen a b)
zipReopen (branch a b c) (branch d e f)
  rewrite zipReopen a d | zipReopen b e | zipReopen c f = refl

-- Group four ternary steps into one original 81-child ramified step.
depth4 : Nat → Nat
depth4 zero = zero
depth4 (suc n) = suc (suc (suc (suc (depth4 n))))

WaveLevel : Nat → Set
WaveLevel n = Field (depth4 n)

average : ∀ {n} → WaveLevel (suc n) → WaveLevel n
average f = meanLast (meanLast (meanLast (meanLast f)))

lift : ∀ {n} → WaveLevel n → WaveLevel (suc n)
lift f = liftLast (liftLast (liftLast (liftLast f)))

averageLift : ∀ {n} (f : WaveLevel n) → average {n} (lift {n} f) ≡ f
averageLift {n} f
  rewrite meanLift (liftLast (liftLast (liftLast f)))
        | meanLift (liftLast (liftLast f))
        | meanLift (liftLast f) | meanLift f = refl

averageSub : ∀ {n} (f g : WaveLevel (suc n)) →
  average {n} (zip _-_ f g) ≡ zip _-_ (average {n} f) (average {n} g)
averageSub f g
  rewrite meanSub f g | meanSub (meanLast f) (meanLast g)
        | meanSub (meanLast (meanLast f)) (meanLast (meanLast g))
        | meanSub (meanLast (meanLast (meanLast f)))
                  (meanLast (meanLast (meanLast g))) = refl

detail : ∀ {n} → WaveLevel (suc n) → WaveLevel (suc n)
detail {n} f = zip _-_ f (lift {n} (average {n} f))

detailZeroMean : ∀ {n} (f : WaveLevel (suc n)) →
  average {n} (detail {n} f) ≡ zeroField (depth4 n)
detailZeroMean {n} f =
  trans (averageSub {n} f (lift {n} (average {n} f)))
    (trans (cong (zip _-_ (average {n} f)) (averageLift {n} (average {n} f)))
           (zipSelfDifference (average {n} f)))

waveCarrier : MDL.MultiscaleCarrier
waveCarrier = record { Carrier = WaveLevel ; project = λ {n} → average {n}
                     ; lift = λ {n} → lift {n} ; project-lift = λ {n} → averageLift {n} }

waveResidual : MDL.ResidualCodec waveCarrier
waveResidual = record
  { Residual = λ n → WaveLevel (suc n)
  ; residual = λ {n} → detail {n}
  ; reconstruct = λ {n} c r → zip _+_ (lift {n} c) r
  ; reconstruct-project-residual = λ {n} f → zipReopen f (lift {n} (average {n} f))
  }

-- Local variance identity: normalization is by the uniform counting
-- probability. Applying this at every leaf gives the four-step /81 law.
triadVariance : (a b c : ℚ) →
  qThird * (a * a + b * b + c * c) ≡
    mean a b c * mean a b c +
    qThird * ((a - mean a b c) * (a - mean a b c) +
              (b - mean a b c) * (b - mean a b c) +
              (c - mean a b c) * (c - mean a b c))
triadVariance = Ring.solve-∀

-- A conjugated analytic flow has jet (lambda, c*(lambda-p)),
-- p=lambda^(m+1). Composition law is a polynomial identity. This
-- scalar lemma is NOT an analytic inverse-function theorem.
jetComposition : (a b p q c : ℚ) →
  a * (c * (b - q)) + (c * (a - p)) * q
  ≡ c * (a * b - p * q)
jetComposition = Ring.solve-∀
