module DASHI.Mathematics.CrossPollination.PleccativeDivisionWeilTraceExact where

-- The selected finite ramified digit chart (parent, child) and the
-- ORIGINAL finite Weil/Heisenberg half-alternating cocycle.
-- No identification with intrinsic elliptic or Monster pairing.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_,_)
open import Data.Empty using (⊥)
import DASHI.Moonshine.OggSSPEllipticNineWeilHeisenbergFiniteActionExact as H
open H using (F3; z; p; m; _⊕_; _⊗_; neg; V; heis; hprod; centre)

rotateDigit : V → V
rotateDigit (y , t) = y , (t ⊕ neg y)

forwardTriangle : V → H.H3
forwardTriangle v = hprod
  (hprod (heis z v) (heis z (rotateDigit v)))
  (heis z (rotateDigit (rotateDigit v)))

reverseTriangle : V → H.H3
reverseTriangle v = hprod
  (hprod (heis z v) (heis z (rotateDigit (rotateDigit v))))
  (heis z (rotateDigit v))

forwardTrace : ∀ y t → forwardTriangle (y , t) ≡ centre (y ⊗ y)
forwardTrace z z = refl
forwardTrace z p = refl
forwardTrace z m = refl
forwardTrace p z = refl
forwardTrace p p = refl
forwardTrace p m = refl
forwardTrace m z = refl
forwardTrace m p = refl
forwardTrace m m = refl

reverseTrace : ∀ y t → reverseTriangle (y , t) ≡ centre (neg (y ⊗ y))
reverseTrace z z = refl
reverseTrace z p = refl
reverseTrace z m = refl
reverseTrace p z = refl
reverseTrace p p = refl
reverseTrace p m = refl
reverseTrace m z = refl
reverseTrace m p = refl
reverseTrace m m = refl

-- Same vector endpoint, opposite nontrivial central residues.
oppositeTriangleWitness : forwardTriangle (p , z) ≡ reverseTriangle (p , z) → ⊥
oppositeTriangleWitness ()
