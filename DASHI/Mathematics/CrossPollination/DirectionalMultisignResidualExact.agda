module DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact where

-- Source: Aliaga-Rojas, Landero-Sepulveda, Inostroza-Ponta,
-- arXiv:2512.05421v1, Definitions 3.12 and 3.16, restricted to
-- three signs and nonnegative rational magnitudes.
-- Classical Eisenstein arithmetic remains with the original ring owner.
-- This module is a directional observation consumer, not a second ring.
-- Source-written only; kernel acceptance and general ordered-rule parity
-- are not claimed by the concrete controls below.

open import DASHI.Core.Prelude using (_≡_; refl; cong; trans; sym; ⊥; _×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_)
open import Data.Rational.Properties using (_≤?_)
open import Relation.Nullary using (yes; no)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Biology.EisensteinThreeSixSymmetryExact as Phase
import DASHI.Core.CoarseFineRelativeFibreExact as F

zero : E.Eisenstein
zero = E.eisenstein 0ℚ 0ℚ

rayOne rayOmega rayOmegaSquared : ℚ → E.Eisenstein
rayOne m = E.eisenstein m 0ℚ
rayOmega m = E.eisenstein 0ℚ m
rayOmegaSquared m = E.eisenstein (0ℚ - m) (0ℚ - m)

-- Sort the representative (a,b,0), keep maximal minus middle.
-- A tie for the maximum gives the same zero in either direction.
upperB : ℚ → ℚ → E.Eisenstein
upperB a b with b ≤? 0ℚ
... | yes _ = rayOmegaSquared (0ℚ - b)
... | no _ with a ≤? 0ℚ
...   | yes _ = rayOmega b
...   | no _ = rayOmega (b - a)

upperA : ℚ → ℚ → E.Eisenstein
upperA a b with a ≤? 0ℚ
... | yes _ = rayOmegaSquared (0ℚ - a)
... | no _ with b ≤? 0ℚ
...   | yes _ = rayOne a
...   | no _ = rayOne (a - b)

coarse : E.Eisenstein → E.Eisenstein
coarse (E.eisenstein a b) with a ≤? b
... | yes _ = upperB a b
... | no _ = upperA a b

sub : E.Eisenstein → E.Eisenstein → E.Eisenstein
sub (E.eisenstein a b) (E.eisenstein c d) =
  E.eisenstein (a - c) (b - d)

residual : E.Eisenstein → E.Eisenstein
residual x = sub x (coarse x)

ext : ∀ {x y : E.Eisenstein} →
  E.realCoordinate x ≡ E.realCoordinate y →
  E.omegaCoordinate x ≡ E.omegaCoordinate y → x ≡ y
ext {E.eisenstein _ _} {E.eisenstein _ _} refl refl = refl

reopenScalar : ∀ (a c : ℚ) → c + (a - c) ≡ a
reopenScalar = Q.solve-∀

reopenSub : ∀ x y → E.add y (sub x y) ≡ x
reopenSub (E.eisenstein a b) (E.eisenstein c d) =
  ext (reopenScalar a c) (reopenScalar b d)

reopening : F.CoarseFineReopening E.Eisenstein
reopening = F.coarseFineReopening
  E.Eisenstein E.Eisenstein coarse residual E.add
  (λ x → reopenSub x (coarse x))

Encoded : Set
Encoded = E.Eisenstein × E.Eisenstein

encode : E.Eisenstein → Encoded
encode = F.coarseFineObserver reopening

decode : Encoded → E.Eisenstein
decode (c , r) = E.add c r

decodeEncode : ∀ x → decode (encode x) ≡ x
decodeEncode = F.reopenExact reopening

encodeSeparates : ∀ x y → encode x ≡ encode y → x ≡ y
encodeSeparates = F.coarseFineObserverSeparating reopening

lift : (E.Eisenstein → E.Eisenstein → E.Eisenstein) →
  Encoded → Encoded → Encoded
lift op x y = encode (op (decode x) (decode y))

finePlus fineTimes : Encoded → Encoded → Encoded
finePlus = lift E.add
fineTimes = lift E.multiply

-- Reuse the same rational coefficient ring, not a parallel multiplication.
addAssocQ : ∀ (a b c : ℚ) → (a + b) + c ≡ a + (b + c)
addAssocQ = Q.solve-∀

addAssoc : ∀ x y z → E.add (E.add x y) z ≡ E.add x (E.add y z)
addAssoc (E.eisenstein a b) (E.eisenstein c d) (E.eisenstein e f) =
  ext (addAssocQ a c e) (addAssocQ b d f)

mulAssocR : ∀ (a b c d e f : ℚ) →
  E.realCoordinate (E.multiply (E.multiply (E.eisenstein a b) (E.eisenstein c d)) (E.eisenstein e f))
  ≡ E.realCoordinate (E.multiply (E.eisenstein a b) (E.multiply (E.eisenstein c d) (E.eisenstein e f)))
mulAssocR = Q.solve-∀

mulAssocW : ∀ (a b c d e f : ℚ) →
  E.omegaCoordinate (E.multiply (E.multiply (E.eisenstein a b) (E.eisenstein c d)) (E.eisenstein e f))
  ≡ E.omegaCoordinate (E.multiply (E.eisenstein a b) (E.multiply (E.eisenstein c d) (E.eisenstein e f)))
mulAssocW = Q.solve-∀

mulAssoc : ∀ x y z → E.multiply (E.multiply x y) z ≡ E.multiply x (E.multiply y z)
mulAssoc (E.eisenstein a b) (E.eisenstein c d) (E.eisenstein e f) =
  ext (mulAssocR a b c d e f) (mulAssocW a b c d e f)

distribR : ∀ (a b c d e f : ℚ) →
  E.realCoordinate (E.multiply (E.eisenstein a b) (E.add (E.eisenstein c d) (E.eisenstein e f)))
  ≡ E.realCoordinate (E.add (E.multiply (E.eisenstein a b) (E.eisenstein c d)) (E.multiply (E.eisenstein a b) (E.eisenstein e f)))
distribR = Q.solve-∀

distribW : ∀ (a b c d e f : ℚ) →
  E.omegaCoordinate (E.multiply (E.eisenstein a b) (E.add (E.eisenstein c d) (E.eisenstein e f)))
  ≡ E.omegaCoordinate (E.add (E.multiply (E.eisenstein a b) (E.eisenstein c d)) (E.multiply (E.eisenstein a b) (E.eisenstein e f)))
distribW = Q.solve-∀

distrib : ∀ x y z → E.multiply x (E.add y z) ≡ E.add (E.multiply x y) (E.multiply x z)
distrib (E.eisenstein a b) (E.eisenstein c d) (E.eisenstein e f) =
  ext (distribR a b c d e f) (distribW a b c d e f)

liftAssoc : ∀ op →
  (∀ x y z → op (op x y) z ≡ op x (op y z)) →
  ∀ x y z → lift op (lift op x y) z ≡ lift op x (lift op y z)
liftAssoc op law x y z
  rewrite decodeEncode (op (decode x) (decode y))
        | decodeEncode (op (decode y) (decode z))
        | law (decode x) (decode y) (decode z) = refl

finePlusAssoc : ∀ x y z → finePlus (finePlus x y) z ≡ finePlus x (finePlus y z)
finePlusAssoc = liftAssoc E.add addAssoc

fineTimesAssoc : ∀ x y z → fineTimes (fineTimes x y) z ≡ fineTimes x (fineTimes y z)
fineTimesAssoc = liftAssoc E.multiply mulAssoc

fineDistrib : ∀ x y z →
  fineTimes x (finePlus y z) ≡ finePlus (fineTimes x y) (fineTimes x z)
fineDistrib x y z
  rewrite decodeEncode (E.add (decode y) (decode z))
        | decodeEncode (E.multiply (decode x) (decode y))
        | decodeEncode (E.multiply (decode x) (decode z))
        | distrib (decode x) (decode y) (decode z) = refl

coarsePlus : E.Eisenstein → E.Eisenstein → E.Eisenstein
coarsePlus x y = coarse (E.add x y)

mixed : E.Eisenstein
mixed = E.add E.one E.omega

coarseCollision : coarse mixed ≡ coarse zero
coarseCollision = refl

mixedTranslation : coarse (E.add mixed E.omegaSquared) ≡ zero
mixedTranslation = refl

zeroTranslation : coarse (E.add zero E.omegaSquared) ≡ E.omegaSquared
zeroTranslation = refl

zeroNotOmegaSquared : zero ≡ E.omegaSquared → ⊥
zeroNotOmegaSquared ()

-- A single fixed translation defeats every proposed coarse-only action.
noCoarseTranslation : (step : E.Eisenstein → E.Eisenstein) →
  (∀ x → step (coarse x) ≡ coarse (E.add x E.omegaSquared)) → ⊥
noCoarseTranslation step law = zeroNotOmegaSquared
  (trans (sym mixedTranslation)
    (trans (sym (law mixed))
      (trans (cong step coarseCollision)
        (trans (law zero) zeroTranslation))))

coarseLeft : coarsePlus (coarsePlus E.one E.omega) E.omegaSquared ≡ E.omegaSquared
coarseLeft = refl

coarseRight : coarsePlus E.one (coarsePlus E.omega E.omegaSquared) ≡ E.one
coarseRight = refl

fineThreeCancels : E.add (E.add E.one E.omega) E.omegaSquared ≡ zero
fineThreeCancels = refl

threePhaseCycle = Phase.threePhaseCycleCloses
