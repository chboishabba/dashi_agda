module DASHI.Biology.SpectralMemoryClosedLoopPrefixExact where

open import DASHI.Core.Prelude

-- Reuse same-revision finite replay and consumer margin discipline.
-- State-dependent drives are NOT identified. The supplied one-step
-- relation must pay both drive variation and each numerical defect.
module Coupled (S Z E U A B : Set)
  (observe : E → U)
  (sourceStep : S → U → S)
  (hotStep : Z → U → Z)
  (sourceAction : S → A)
  (hotAction : Z → A)
  (worldStep : E → A → E)
  (advance : B → S → Z → U → B)
  (Within : S → Z → B → Set)
  (one : ∀ s z b u → Within s z b →
    Within (sourceStep s u) (hotStep z u) (advance b s z u)) where

  -- A paid prefix keeps the same world only after proving the
  -- action equality at the successor. A refused step has no constructor.
  data Paid : E → S → Z → B → Nat → Set where
    done : ∀ {e s z b} → Paid e s z b zero
    more : ∀ {e s z b n} →
      sourceAction (sourceStep s (observe e)) ≡
        hotAction (hotStep z (observe e)) →
      Paid (worldStep e (hotAction (hotStep z (observe e))))
        (sourceStep s (observe e)) (hotStep z (observe e))
        (advance b s z (observe e)) n →
      Paid e s z b (suc n)

  sourceWorld : E → S → Nat → E
  sourceWorld e s zero = e
  sourceWorld e s (suc n) =
    sourceWorld (worldStep e (sourceAction (sourceStep s (observe e))))
      (sourceStep s (observe e)) n

  hotWorld : E → Z → Nat → E
  hotWorld e z zero = e
  hotWorld e z (suc n) =
    hotWorld (worldStep e (hotAction (hotStep z (observe e))))
      (hotStep z (observe e)) n

  commonWorld : ∀ {e s z b n} → Paid e s z b n →
    sourceWorld e s n ≡ hotWorld e z n
  commonWorld done = refl
  commonWorld (more eq rest) rewrite eq = commonWorld rest

  sourceFinal : E → S → Nat → S
  sourceFinal e s zero = s
  sourceFinal e s (suc n) =
    sourceFinal (worldStep e (sourceAction (sourceStep s (observe e))))
      (sourceStep s (observe e)) n

  hotFinal : E → Z → Nat → Z
  hotFinal e z zero = z
  hotFinal e z (suc n) =
    hotFinal (worldStep e (hotAction (hotStep z (observe e))))
      (hotStep z (observe e)) n

  finalBound : ∀ {e s z b n} → Paid e s z b n → B
  finalBound {b = b} done = b
  finalBound (more eq rest) = finalBound rest

  sound : ∀ {e s z b n} (p : Paid e s z b n) →
    Within s z b →
    Within (sourceFinal e s n) (hotFinal e z n) (finalBound p)
  sound done w = w
  sound {e} {s} {z} {b} (more eq rest) w rewrite eq =
    sound rest (one s z b (observe e) w)

-- Instantiation must supply actual feedback/activation enclosure and
-- motor margin evidence. This is not a theorem of arbitrary LILA
-- routing, source reduction, numerical GPU execution or maze learning.
