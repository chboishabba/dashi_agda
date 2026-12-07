module DASHI.Cognition.Teleodynamics.E8AmbientSpectralReopeningExact where

-- Johl Brown / DASHI, ChatGPT-assisted. Classical finite Fourier and
-- Parseval prior art. Original C3 transform/inverse reused unchanged.
-- Actual adjacent E8 kernel F3^4, not an independent-digit global FFT.
-- Source-written; kernel acceptance and integer chart attachment separate.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Core.CoarseFineRelativeFibreExact as Fibre
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent

Tensor : Nat → Set
Tensor zero = C.Cyclotomic3
Tensor (suc n) = C.Triple (Tensor n)

-- Move one axis through the nested tensor without flattening or changing
-- the actual original three-point transform.
outer : (n : Nat) → C.Triple (Tensor n) → C.Triple (Tensor n)
outer zero = C.forward1
outer (suc n) x = C.transpose2 (C.mapTriple (outer n) (C.transpose2 x))

unouter : (n : Nat) → C.Triple (Tensor n) → C.Triple (Tensor n)
unouter zero = C.inverse1
unouter (suc n) x = C.transpose2 (C.mapTriple (unouter n) (C.transpose2 x))

outerLeft : (n : Nat) (x : C.Triple (Tensor n)) → unouter n (outer n x) ≡ x
outerLeft zero = C.oneDimensionalFourierInversion
outerLeft (suc n) x
  rewrite C.transpose2Involutive (C.mapTriple (outer n) (C.transpose2 x))
        | C.mapTripleRoundTrip (outer n) (unouter n) (outerLeft n) (C.transpose2 x)
        | C.transpose2Involutive x = refl

outerRight : (n : Nat) (x : C.Triple (Tensor n)) → outer n (unouter n x) ≡ x
outerRight zero = C.oneDimensionalFourierForwardInverse
outerRight (suc n) x
  rewrite C.transpose2Involutive (C.mapTriple (unouter n) (C.transpose2 x))
        | C.mapTripleRoundTrip (unouter n) (outer n) (outerRight n) (C.transpose2 x)
        | C.transpose2Involutive x = refl

transform : (n : Nat) → Tensor n → Tensor n
transform zero x = x
transform (suc n) x = outer n (C.mapTriple (transform n) x)

inverse : (n : Nat) → Tensor n → Tensor n
inverse zero x = x
inverse (suc n) x = C.mapTriple (inverse n) (unouter n x)

leftInverse : (n : Nat) (x : Tensor n) → inverse n (transform n x) ≡ x
leftInverse zero x = refl
leftInverse (suc n) x
  rewrite outerLeft n (C.mapTriple (transform n) x)
        | C.mapTripleRoundTrip (transform n) (inverse n) (leftInverse n) x = refl

rightInverse : (n : Nat) (x : Tensor n) → transform n (inverse n x) ≡ x
rightInverse zero x = refl
rightInverse (suc n) x
  rewrite C.mapTripleRoundTrip (inverse n) (transform n) (rightInverse n) (unouter n x)
        | outerRight n x = refl

-- Exact one zero mode and all other modes; no duplicated zero slot.
Tail : Nat → Set
Tail zero = ⊤
Tail (suc n) = Tail n × (Tensor n × Tensor n)

head : (n : Nat) → Tensor n → C.Cyclotomic3
head zero x = x
head (suc n) (C.triple a b c) = head n a

tail : (n : Nat) → Tensor n → Tail n
tail zero x = tt
tail (suc n) (C.triple a b c) = tail n a , (b , c)

join : (n : Nat) → C.Cyclotomic3 → Tail n → Tensor n
join zero x tt = x
join (suc n) x (a , (b , c)) = C.triple (join n x a) b c

joinSplit : (n : Nat) (x : Tensor n) → join n (head n x) (tail n x) ≡ x
joinSplit zero x = refl
joinSplit (suc n) (C.triple a b c) rewrite joinSplit n a = refl

coarse : (n : Nat) → Tensor n → C.Cyclotomic3
coarse n x = head n (transform n x)

residual : (n : Nat) → Tensor n → Tail n
residual n x = tail n (transform n x)

reopen : (n : Nat) → C.Cyclotomic3 → Tail n → Tensor n
reopen n c r = inverse n (join n c r)

reopenExact : (n : Nat) (x : Tensor n) → reopen n (coarse n x) (residual n x) ≡ x
reopenExact n x = trans (cong (inverse n) (joinSplit n (transform n x))) (leftInverse n x)

geometry : (n : Nat) → Fibre.CoarseFineReopening (Tensor n)
geometry n = Fibre.coarseFineReopening
  C.Cyclotomic3 (Tail n) (coarse n) (residual n) (reopen n) (reopenExact n)

completeSufficient : ∀ {Y : Set} (n : Nat) (q : Tensor n → Y) →
  Descent.ConsumerSufficient (Fibre.coarseFineObserver (geometry n)) q
completeSufficient n q x y eq =
  cong q (Fibre.coarseFineObserverSeparating (geometry n) x y eq)

-- Show the actual retained coefficient is the sum, not an unrelated
-- distinguished scalar. Normalize by 3^n externally for the mean.
sum : (n : Nat) → Tensor n → C.Cyclotomic3
sum zero x = x
sum (suc n) (C.triple a b c) = sum n a C.+C sum n b C.+C sum n c

outerHead : (n : Nat) (a b c : Tensor n) →
  head (suc n) (outer n (C.triple a b c)) ≡
  head n a C.+C head n b C.+C head n c
outerHead zero a b c = refl
outerHead (suc n) (C.triple a b c) (C.triple d e f) (C.triple g h i) =
  outerHead n a d g

zeroModeSum : (n : Nat) (x : Tensor n) → coarse n x ≡ sum n x
zeroModeSum zero x = refl
zeroModeSum (suc n) (C.triple a b c)
  rewrite outerHead n (transform n a) (transform n b) (transform n c)
        | zeroModeSum n a | zeroModeSum n b | zeroModeSum n c = refl

-- Norm in the original rational Eisenstein scalar ring.
norm : C.Cyclotomic3 → ℚ
norm (C.cyc a b) = a * a - a * b + b * b

energy : (n : Nat) → Tensor n → ℚ
energy zero x = norm x
energy (suc n) (C.triple a b c) = energy n a + energy n b + energy n c

three : ℚ
three = 3

tripleParseval : (x : Tensor 1) → energy 1 (C.forward1 x) ≡ three * energy 1 x
tripleParseval (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) = Ring.solve-∀

transposeEnergy : (n : Nat) (x : Tensor (suc (suc n))) →
  energy (suc (suc n)) (C.transpose2 x) ≡ energy (suc (suc n)) x
transposeEnergy n (C.triple (C.triple a b c) (C.triple d e f) (C.triple g h i)) =
  rearrange (energy n a) (energy n b) (energy n c)
            (energy n d) (energy n e) (energy n f)
            (energy n g) (energy n h) (energy n i)
  where
  rearrange : (a b c d e f g h i : ℚ) →
    (a + d + g) + (b + e + h) + (c + f + i) ≡
    (a + b + c) + (d + e + f) + (g + h + i)
  rearrange = Ring.solve-∀

scaleSum : (k a b c : ℚ) → k * a + k * b + k * c ≡ k * (a + b + c)
scaleSum = Ring.solve-∀

mapEnergy : (n : Nat) (F : Tensor n → Tensor n) (k : ℚ) →
  ((x : Tensor n) → energy n (F x) ≡ k * energy n x) →
  (x : Tensor (suc n)) → energy (suc n) (C.mapTriple F x) ≡ k * energy (suc n) x
mapEnergy n F k p (C.triple a b c) rewrite p a | p b | p c =
  scaleSum k (energy n a) (energy n b) (energy n c)

outerEnergy : (n : Nat) (x : Tensor (suc n)) →
  energy (suc n) (outer n x) ≡ three * energy (suc n) x
outerEnergy zero = tripleParseval
outerEnergy (suc n) x =
  trans (transposeEnergy n (C.mapTriple (outer n) (C.transpose2 x)))
    (trans (mapEnergy (suc n) (outer n) three (outerEnergy n) (C.transpose2 x))
           (cong (three *_) (transposeEnergy n x)))

sizeQ : Nat → ℚ
sizeQ zero = 1ℚ
sizeQ (suc n) = three * sizeQ n

oneScale : (a : ℚ) → a ≡ 1ℚ * a
oneScale = Ring.solve-∀

mulAssoc : (a b c : ℚ) → a * (b * c) ≡ (a * b) * c
mulAssoc = Ring.solve-∀

parseval : (n : Nat) (x : Tensor n) → energy n (transform n x) ≡ sizeQ n * energy n x
parseval zero x = oneScale (norm x)
parseval (suc n) x =
  trans (outerEnergy n (C.mapTriple (transform n) x))
    (trans (cong (three *_) (mapEnergy n (transform n) (sizeQ n) (parseval n) x))
           (mulAssoc three (sizeQ n) (energy (suc n) x)))

tailEnergy : (n : Nat) → Tail n → ℚ
tailEnergy zero tt = 0ℚ
tailEnergy (suc n) (a , (b , c)) = tailEnergy n a + energy n b + energy n c

addZero : (a : ℚ) → a ≡ a + 0ℚ
addZero = Ring.solve-∀

regroup : (a b c d : ℚ) → (a + b) + c + d ≡ a + (b + c + d)
regroup = Ring.solve-∀

energySplit : (n : Nat) (x : Tensor n) →
  energy n x ≡ norm (head n x) + tailEnergy n (tail n x)
energySplit zero x = addZero (norm x)
energySplit (suc n) (C.triple a b c) rewrite energySplit n a =
  regroup (norm (head n a)) (tailEnergy n (tail n a)) (energy n b) (energy n c)

-- A declared quadratic consumer needs only the DC and detail energy.
-- This is a sufficiency proof for the spectral energy, not a claim that
-- acquiring detail energy is free or that the raw wave is reconstructible.
energyObservation : (n : Nat) → Tensor n → C.Cyclotomic3 × ℚ
energyObservation n x = coarse n x , tailEnergy n (residual n x)

spectralEnergy : (n : Nat) → Tensor n → ℚ
spectralEnergy n x = energy n (transform n x)

decodeEnergy : C.Cyclotomic3 × ℚ → ℚ
decodeEnergy (a , b) = norm a + b

energySufficient : (n : Nat) →
  Descent.ConsumerSufficient (energyObservation n) (spectralEnergy n)
energySufficient n x y eq =
  trans (energySplit n (transform n x))
    (trans (cong decodeEnergy eq) (sym (energySplit n (transform n y))))

Ambient : Set
Ambient = Tensor 4

ambientGeometry : Fibre.CoarseFineReopening Ambient
ambientGeometry = geometry 4
