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


------------------------------------------------------------------------
-- Exact normalized inner product on the ENTIRE finite field. The
-- adjoint law is proved recursively, not inferred from matching counts.
inner : ∀ {n} → Field n → Field n → ℚ
inner (scalar a) (scalar b) = a * b
inner (branch a b c) (branch d e f) =
  mean (inner a d) (inner b e) (inner c f)

energy : ∀ {n} → Field n → ℚ
energy f = inner f f

meanScale : (a b c d : ℚ) →
  mean (a * b) (a * c) (a * d) ≡ a * mean b c d
meanScale = Ring.solve-∀

adjoint : ∀ {n} (a : Field n) (b : Field (suc n)) →
  inner (liftLast a) b ≡ inner a (meanLast b)
adjoint (scalar a) (branch (scalar b) (scalar c) (scalar d)) =
  meanScale a b c d
adjoint (branch a b c) (branch d e f)
  rewrite adjoint a d | adjoint b e | adjoint c f = refl

adjoint81 : ∀ {n} (a : WaveLevel n) (b : WaveLevel (suc n)) →
  inner (lift {n} a) b ≡ inner a (average {n} b)
adjoint81 {n} a b =
  trans (adjoint (liftLast (liftLast (liftLast a))) b)
    (trans (adjoint (liftLast (liftLast a)) (meanLast b))
      (trans (adjoint (liftLast a) (meanLast (meanLast b)))
             (adjoint a (meanLast (meanLast (meanLast b))))))

isometricLift : ∀ {n} (a : WaveLevel n) →
  energy (lift {n} a) ≡ energy a
isometricLift {n} a =
  trans (adjoint81 {n} a (lift {n} a)) (cong (inner a) (averageLift {n} a))

mulZero : (a : ℚ) → a * 0ℚ ≡ 0ℚ
mulZero = Ring.solve-∀

innerZero : ∀ {n} (a : Field n) → inner a (zeroField n) ≡ 0ℚ
innerZero (scalar a) = mulZero a
innerZero (branch a b c)
  rewrite innerZero a | innerZero b | innerZero c = meanConstant 0ℚ

detailOrthogonal : ∀ {n} (a : WaveLevel n) (f : WaveLevel (suc n)) →
  inner (lift {n} a) (detail {n} f) ≡ 0ℚ
detailOrthogonal {n} a f =
  trans (adjoint81 {n} a (detail {n} f))
    (trans (cong (inner a) (detailZeroMean {n} f)) (innerZero a))

squareAdd : (a b : ℚ) →
  (a + b) * (a + b) ≡ a * a + b * b + (a * b + a * b)
squareAdd = Ring.solve-∀

meanEnergyAdd : (a b c d e f g h i : ℚ) →
  mean (a + d + (g + g)) (b + e + (h + h)) (c + f + (i + i))
  ≡ mean a b c + mean d e f + (mean g h i + mean g h i)
meanEnergyAdd = Ring.solve-∀

energyAdd : ∀ {n} (a b : Field n) →
  energy (zip _+_ a b) ≡ energy a + energy b + (inner a b + inner a b)
energyAdd (scalar a) (scalar b) = squareAdd a b
energyAdd (branch a b c) (branch d e f)
  rewrite energyAdd a d | energyAdd b e | energyAdd c f =
    meanEnergyAdd (energy a) (energy b) (energy c)
                  (energy d) (energy e) (energy f)
                  (inner a d) (inner b e) (inner c f)

zeroCross : (a b : ℚ) → a + b + (0ℚ + 0ℚ) ≡ a + b
zeroCross = Ring.solve-∀

-- The actual arbitrary-depth finite Pythagorean law.
wavePythagoras : ∀ {n} (f : WaveLevel (suc n)) →
  energy f ≡ energy (average {n} f) + energy (detail {n} f)
wavePythagoras {n} f =
  trans (cong energy (sym (zipReopen f (lift {n} (average {n} f)))))
    (trans (energyAdd (lift {n} (average {n} f)) (detail {n} f)) finish)
  where
  finish :
    energy (lift {n} (average {n} f)) + energy (detail {n} f) +
    (inner (lift {n} (average {n} f)) (detail {n} f) +
     inner (lift {n} (average {n} f)) (detail {n} f)) ≡
    energy (average {n} f) + energy (detail {n} f)
  finish rewrite isometricLift {n} (average {n} f)
               | detailOrthogonal {n} (average {n} f) f =
    zeroCross (energy (average {n} f)) (energy (detail {n} f))

------------------------------------------------------------------------
-- Consume the EXISTING C3 cyclotomic Fourier transform, not a new DFT.
-- On each actual order-three orbit, cyclic pullback becomes diagonal.
-- Fixed states are handled by the constant triple. No real-time
-- exponential is introduced into the finite Q(omega) coefficient ring.
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C3

OrbitWave : Set
OrbitWave = C3.Triple C3.Cyclotomic3

cycle : OrbitWave → OrbitWave
cycle (C3.triple a b c) = C3.triple b c a

spectralPhase : OrbitWave → OrbitWave
spectralPhase (C3.triple a b c) =
  C3.triple a (C3.omega C3.*C b) (C3.omega2 C3.*C c)

cycleFourier : (f : OrbitWave) →
  C3.forward1 (cycle f) ≡ spectralPhase (C3.forward1 f)
cycleFourier (C3.triple (C3.cyc a b) (C3.cyc c d) (C3.cyc e f)) =
  C3.triple-ext (C3.cyc-ext Ring.solve-∀ Ring.solve-∀)
                (C3.cyc-ext Ring.solve-∀ Ring.solve-∀)
                (C3.cyc-ext Ring.solve-∀ Ring.solve-∀)

spectralReopen : (f : OrbitWave) → C3.inverse1 (C3.forward1 f) ≡ f
spectralReopen = C3.oneDimensionalFourierInversion

-- The normalized orbit Parseval law, using the original cyclotomic
-- norm. The factor 1/3 applies to amplitudes rather than pruning.
normC : C3.Cyclotomic3 → ℚ
normC (C3.cyc a b) = a * a - a * b + b * b

orbitEnergy : OrbitWave → ℚ
orbitEnergy (C3.triple a b c) = mean (normC a) (normC b) (normC c)

spectralEnergy : OrbitWave → ℚ
spectralEnergy (C3.triple a b c) =
  qThird * qThird * (normC a + normC b + normC c)

orbitParseval : (f : OrbitWave) → orbitEnergy f ≡ spectralEnergy (C3.forward1 f)
orbitParseval (C3.triple (C3.cyc a b) (C3.cyc c d) (C3.cyc e f)) =
  Ring.solve-∀
