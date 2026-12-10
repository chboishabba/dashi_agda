module DASHI.Moonshine.JMDMonsterAcquisitionTraceExact where

-- Actual bounded prime-coordinate specimen; no group normalizer claim.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)
import DASHI.Core.CoarseFineFabricCalculusExact as Fabric
import DASHI.Codec.TriadicPAdicCylinderExact as Cylinder
import DASHI.Algebra.Trit as Trit

data Prime : Set where
  two three : Prime

record Residual : Set where
  constructor remaining
  field r2 r3 : Nat

step : Prime → Residual → Maybe Residual
step two (remaining zero b) = nothing
step two (remaining (suc a) b) = just (remaining a b)
step three (remaining a zero) = nothing
step three (remaining a (suc b)) = just (remaining a b)

run : List Prime → Residual → Maybe Residual
run [] r = just r
run (p ∷ ps) r with step p r
... | nothing = nothing
... | just s = run ps s

record History : Set where
  constructor history
  field residual : Residual
        reversedTrace : List Prime
open History

stepHistory : Prime → History → Maybe History
stepHistory p (history r t) with step p r
... | nothing = nothing
... | just s = just (history s (p ∷ t))

runHistory : List Prime → History → Maybe History
runHistory [] h = just h
runHistory (p ∷ ps) h with stepHistory p h
... | nothing = nothing
... | just k = runHistory ps k

forget : Maybe History → Maybe Residual
forget nothing = nothing
forget (just h) = just (residual h)

-- Actual recursive execution, not an assumed compatibility certificate.
replayProjection : (ps : List Prime) (r : Residual) (t : List Prime) →
  forget (runHistory ps (history r t)) ≡ run ps r
replayProjection [] r t = refl
replayProjection (p ∷ ps) r t with step p r
... | nothing = refl
... | just s = replayProjection ps s (p ∷ t)

-- Both admitted orders commute, for every positive pair of residuals.
commutingSquare : (a b : Nat) →
  run (two ∷ three ∷ []) (remaining (suc a) (suc b)) ≡
  run (three ∷ two ∷ []) (remaining (suc a) (suc b))
commutingSquare a b = refl

-- Same residual, distinct observable trace: canonical static collision.
traceCollision : Fabric.ProjectionCollision residual reversedTrace
traceCollision = Fabric.projectionCollision
  (history (remaining 0 0) (three ∷ two ∷ []))
  (history (remaining 0 0) (two ∷ three ∷ []))
  refl (λ ())

-- The low-order triadic cylinder is likewise only an observation.
leftStream rightStream : Cylinder.ResidualStream
leftStream zero = Trit.zer
leftStream (suc n) = Trit.neg
rightStream zero = Trit.zer
rightStream (suc n) = Trit.pos

firstDigitCollision :
  Fabric.ProjectionCollision (Cylinder.projectStream 1) (λ s → s 1)
firstDigitCollision = Fabric.projectionCollision leftStream rightStream refl (λ ())
