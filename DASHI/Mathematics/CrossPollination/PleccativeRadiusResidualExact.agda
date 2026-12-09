module DASHI.Mathematics.CrossPollination.PleccativeRadiusResidualExact where

-- JMD/DASHI: actual original six chambers, with their ordered gap
-- magnitudes and distinct ray labels. No fresh coarse observer.
-- The radius supplies the opposed magnitude; only its ray label
-- needs to be acquired when radius is known. Kernel pending.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
import Data.Rational.Properties as R
import Data.Rational.Tactic.RingSolver as Ring
open import Data.Sum using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Agda.Builtin.Bool using (Bool; true; false)
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Biology.EisensteinThreeSixSymmetryExact as Ph
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as P

open Ph using (TernaryPhase; phaseOne; phaseOmega; phaseOmegaSquared)

ray : TernaryPhase → ℚ → E.Eisenstein
ray phaseOne = D.rayOne
ray phaseOmega = D.rayOmega
ray phaseOmegaSquared = D.rayOmegaSquared

negZero : (- 0ℚ) ≡ 0ℚ
negZero = Ring.solve-∀

negNonneg : ∀ {a} → a ≤ 0ℚ → 0ℚ ≤ (- a)
negNonneg {a} e = subst (λ t → t ≤ (- a)) negZero (P.negLE e)

negNonpos : ∀ {a} → 0ℚ ≤ a → (- a) ≤ 0ℚ
negNonpos {a} e = subst (λ t → (- a) ≤ t) negZero (P.negLE e)

normGap : (i j : TernaryPhase) → (i ≡ j → ⊥) → (m n : ℚ) →
  E.norm (D.sub (ray i m) (ray j n)) ≡ m * m + m * n + n * n
normGap phaseOne phaseOne neq m n = ⊥-elim (neq refl)
normGap phaseOne phaseOmega neq m n = Ring.solve-∀ m n
normGap phaseOne phaseOmegaSquared neq m n = Ring.solve-∀ m n
normGap phaseOmega phaseOne neq m n = Ring.solve-∀ m n
normGap phaseOmega phaseOmega neq m n = ⊥-elim (neq refl)
normGap phaseOmega phaseOmegaSquared neq m n = Ring.solve-∀ m n
normGap phaseOmegaSquared phaseOne neq m n = Ring.solve-∀ m n
normGap phaseOmegaSquared phaseOmega neq m n = Ring.solve-∀ m n
normGap phaseOmegaSquared phaseOmegaSquared neq m n = ⊥-elim (neq refl)

record GapCode (z : E.Eisenstein) : Set where
  constructor gapCode
  field
    winner loser : TernaryPhase
    different : winner ≡ loser → ⊥
    upper lower : ℚ
    upperNonneg : 0ℚ ≤ upper
    lowerNonneg : 0ℚ ≤ lower
    upperExact : D.coarse z ≡ ray winner upper
    lowerExact : D.coarse (P.anti z) ≡ ray loser lower
    normExact : E.norm z ≡ upper * upper + upper * lower + lower * lower
open GapCode public

make : (z : E.Eisenstein) (i j : TernaryPhase) →
  (neq : i ≡ j → ⊥) → (m n : ℚ) →
  0ℚ ≤ m → 0ℚ ≤ n →
  D.coarse z ≡ ray i m → D.coarse (P.anti z) ≡ ray j n →
  GapCode z
make z i j neq m n mp np e f =
  gapCode i j neq m n mp np e f
    (trans (cong E.norm (sym (P.antipodalExact z)))
      (trans (cong E.norm (cong₂ D.sub e f)) (normGap i j neq m n)))

-- Ties are included by the original weak-order chamber laws. When a
-- gap vanishes its label is irrelevant, but the two selected labels
-- are still distinct because they refer to separate sorted positions.
gaps : (z : E.Eisenstein) → GapCode z
gaps (E.eisenstein a b)
  with R.≤-total a b | R.≤-total b 0ℚ | R.≤-total a 0ℚ
... | inj₁ ab | inj₁ bz | _ =
  make (E.eisenstein a b) phaseOmegaSquared phaseOne (λ ()) (0ℚ - b) ((- a) - (- b))
    (P.minusNonneg bz) (P.minusNonneg (P.negLE ab))
    (P.coarseAB0 a b ab bz)
    (P.coarse0BA (- a) (- b) (negNonneg bz) (P.negLE ab))
... | inj₁ ab | inj₂ zb | inj₁ az =
  make (E.eisenstein a b) phaseOmega phaseOne (λ ()) b (- a)
    zb (negNonneg az) (P.coarseA0B a b az zb)
    (P.coarseB0A (- a) (- b) (negNonpos zb) (negNonneg az))
... | inj₁ ab | inj₂ zb | inj₂ za =
  make (E.eisenstein a b) phaseOmega phaseOmegaSquared (λ ()) (b - a) (0ℚ - (- a))
    (P.minusNonneg ab) (P.minusNonneg (negNonpos za))
    (P.coarse0AB a b za ab)
    (P.coarseBA0 (- a) (- b) (P.negLE ab) (negNonpos za))
... | inj₂ ba | _ | inj₁ az =
  make (E.eisenstein a b) phaseOmegaSquared phaseOmega (λ ()) (0ℚ - a) ((- b) - (- a))
    (P.minusNonneg az) (P.minusNonneg (P.negLE ba))
    (P.coarseBA0 a b ba az)
    (P.coarse0AB (- a) (- b) (negNonneg az) (P.negLE ba))
... | inj₂ ba | inj₁ bz | inj₂ za =
  make (E.eisenstein a b) phaseOne phaseOmega (λ ()) a (- b)
    za (negNonneg bz) (P.coarseB0A a b bz za)
    (P.coarseA0B (- a) (- b) (negNonpos za) (negNonneg bz))
... | inj₂ ba | inj₂ zb | inj₂ za =
  make (E.eisenstein a b) phaseOne phaseOmegaSquared (λ ()) (a - b) (0ℚ - (- b))
    (P.minusNonneg ba) (P.minusNonneg (negNonpos zb))
    (P.coarse0BA a b zb ba)
    (P.coarseAB0 (- a) (- b) (P.negLE ba) (negNonpos zb))

readWithLower : (z : E.Eisenstein) → (g : GapCode z) →
  D.sub (D.coarse z) (ray (loser g) (lower g)) ≡ z
readWithLower z g =
  trans (cong (D.sub (D.coarse z)) (sym (lowerExact g))) (P.antipodalExact z)

a b c : E.Eisenstein
a = P.anti E.one
b = P.anti E.omega
c = P.anti E.omegaSquared

-- All three negative unit rays share one coarse observation and radius.
sameAB : D.coarse a ≡ D.coarse b
sameAB = refl
sameAC : D.coarse a ≡ D.coarse c
sameAC = refl
sameBC : D.coarse b ≡ D.coarse c
sameBC = refl
normAB : E.norm a ≡ E.norm b
normAB = refl
normAC : E.norm a ≡ E.norm c
normAC = refl
normBC : E.norm b ≡ E.norm c
normBC = refl

distinctAB : a ≡ b → ⊥
distinctAB ()
distinctAC : a ≡ c → ⊥
distinctAC ()
distinctBC : b ≡ c → ⊥
distinctBC ()

-- No binary residual can separate the full normalized phase circle
-- after observing the norm and the original pleccative value.
noBinaryResidual : (f : E.Eisenstein → Bool) →
  (∀ x y → D.coarse x ≡ D.coarse y → E.norm x ≡ E.norm y →
    f x ≡ f y → x ≡ y) → ⊥
noBinaryResidual f sep with f a in ea | f b in eb | f c in ec
... | true  | true  | _ = distinctAB (sep a b sameAB normAB (trans ea (sym eb)))
... | false | false | _ = distinctAB (sep a b sameAB normAB (trans ea (sym eb)))
... | true  | false | true = distinctAC (sep a c sameAC normAC (trans ea (sym ec)))
... | true  | false | false = distinctBC (sep b c sameBC normBC (trans eb (sym ec)))
... | false | true  | true = distinctBC (sep b c sameBC normBC (trans eb (sym ec)))
... | false | true  | false = distinctAC (sep a c sameAC normAC (trans ea (sym ec)))
