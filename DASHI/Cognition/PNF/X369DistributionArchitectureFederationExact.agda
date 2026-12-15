module DASHI.Cognition.PNF.X369DistributionArchitectureFederationExact where

-- Original Leech-LILA: Anatolii Kornienko, DOI 10.5281/zenodo.18784424.
-- DASHI categorical architecture federation. This is a structural
-- composition result, not fitted neural or GPU semantic equivalence.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as F

-- One retained consumer exposes both readouts and their gate.
-- Neither output equality nor a shared code number implies that
-- the gate or the successor state factors through the same code.
module Federation (Input State Code Target : Set)
  (step : Input → State → State)
  (encode : State → Code)
  (old new : Input → State → Target)
  (enabled : Input → State → Bool)
  where

  select : Bool → Target → Target → Target
  select true a b = b
  select false a b = a

  observe : Input → State → Target
  observe u s = select (enabled u s) (old u s) (new u s)

  preserveOld : (u : Input) (s : State) →
    enabled u s ≡ false → observe u s ≡ old u s
  preserveOld u s eq rewrite eq = refl

  chosenStable :
    ((u : Input) (a b : State) → encode a ≡ encode b →
      enabled u a ≡ enabled u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      old u a ≡ old u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      new u a ≡ new u b) →
    (u : Input) (a b : State) → encode a ≡ encode b →
    observe u a ≡ observe u b
  chosenStable gateStable oldStable newStable u a b same
    rewrite gateStable u a b same | oldStable u a b same |
            newStable u a b same = refl

  -- BIDI receipt: the forward update and each backward readout,
  -- including the routing decision, must descend on the SAME code.
  futureFederation :
    ((u : Input) (a b : State) → encode a ≡ encode b →
      enabled u a ≡ enabled u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      old u a ≡ old u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      new u a ≡ new u b) →
    ((u : Input) (a b : State) → encode a ≡ encode b →
      encode (step u a) ≡ encode (step u b)) →
    (inputs : List Input) (a b : State) → encode a ≡ encode b →
    F.trace step observe inputs a ≡ F.trace step observe inputs b
  futureFederation g o n t =
    F.inputIndexedTraceDescent step observe encode (chosenStable g o n) t

-- Finite witness: equal pooled observation does not establish equal
-- addressed memory or equal future output. Existing future-separation
-- theorem is reused, not replaced by a claim about model quality.
data Bit : Set where
  low high : Bit

data Unit : Set where
  tick : Unit

pooled : Bit → Unit
pooled _ = tick

readSlot : Unit → Bit → Bit
readSlot _ b = b

stepSlot : Unit → Bit → Bit
stepSlot _ b = b

distinct : low ≡ high → ⊥
distinct ()

collision : pooled low ≡ pooled high
collision = refl

separation : F.trace stepSlot readSlot (tick ∷ []) low ≡
             F.trace stepSlot readSlot (tick ∷ []) high → ⊥
separation equal = distinct (F.consHead equal)

pooledNotFutureSufficient :
  ((a b : Bit) → pooled a ≡ pooled b →
    F.TraceEquivalent stepSlot readSlot a b) → ⊥
pooledNotFutureSufficient =
  F.futureSeparationRefutesCodec stepSlot readSlot pooled low high
    collision (tick ∷ []) separation
