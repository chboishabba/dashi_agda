module DASHI.Arithmetic.SignedSSPOrientedZeroRetractionExact where

-- Local source-owner attachment. A nonempty signed move word loses only
-- the oriented-zero constructor at ingress, not the integer valuation
-- (given its displacement). This module pays the canonicality and zero
-- collision components; arithmetic displacement/retraction is separate.
-- Source-written; kernel acceptance pending.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
import DASHI.Biology.SignedSSPFRACTRANWeaveExact as S
import DASHI.Biology.SignedSSPWeaveSemanticCoreReplayExact as C

data Move : Set where
  up down : Move

step : Move → S.SignedMultiplicity → S.SignedMultiplicity
step up = C.incrementMultiplicity
step down = C.decrementMultiplicity

run : List Move → S.SignedMultiplicity → S.SignedMultiplicity
run [] x = x
run (m ∷ ms) x = run ms (step m x)

data Canonical : S.SignedMultiplicity → Set where
  neutral : Canonical S.zeroMultiplicity
  positive : (n : Nat) → Canonical (S.positiveMultiplicity (suc n))
  negative : (n : Nat) → Canonical (S.negativeMultiplicity (suc n))

stepCanonical : (m : Move) (x : S.SignedMultiplicity) → Canonical (step m x)
stepCanonical up S.zeroMultiplicity = positive zero
stepCanonical up (S.positiveMultiplicity n) = positive n
stepCanonical up (S.negativeMultiplicity zero) = positive zero
stepCanonical up (S.negativeMultiplicity (suc zero)) = neutral
stepCanonical up (S.negativeMultiplicity (suc (suc n))) = negative n
stepCanonical down S.zeroMultiplicity = negative zero
stepCanonical down (S.negativeMultiplicity n) = negative n
stepCanonical down (S.positiveMultiplicity zero) = negative zero
stepCanonical down (S.positiveMultiplicity (suc zero)) = neutral
stepCanonical down (S.positiveMultiplicity (suc (suc n))) = positive n

preserveCanonical : (ms : List Move) (x : S.SignedMultiplicity) →
  Canonical x → Canonical (run ms x)
preserveCanonical [] x c = c
preserveCanonical (m ∷ ms) x c =
  preserveCanonical ms (step m x) (stepCanonical m x)

nonemptyCanonical : (m : Move) (ms : List Move) (x : S.SignedMultiplicity) →
  Canonical (run (m ∷ ms) x)
nonemptyCanonical m ms x =
  preserveCanonical ms (step m x) (stepCanonical m x)

data ZeroTag : Set where
  forward mediated inverse : ZeroTag

zeroAt : ZeroTag → S.SignedMultiplicity
zeroAt forward = S.positiveMultiplicity zero
zeroAt mediated = S.zeroMultiplicity
zeroAt inverse = S.negativeMultiplicity zero

-- The exact same word and endpoint cannot distinguish these constructors.
zeroCollapse : (m : Move) (ms : List Move) (z : ZeroTag) →
  run (m ∷ ms) (zeroAt z) ≡ run (m ∷ ms) S.zeroMultiplicity
zeroCollapse up ms forward = refl
zeroCollapse up ms mediated = refl
zeroCollapse up ms inverse = refl
zeroCollapse down ms forward = refl
zeroCollapse down ms mediated = refl
zeroCollapse down ms inverse = refl
