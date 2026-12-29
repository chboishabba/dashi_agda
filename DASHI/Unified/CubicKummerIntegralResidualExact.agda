module DASHI.Unified.CubicKummerIntegralResidualExact where

-- Classical S3 standard integral lattice; Portfolio90. Reuse original
-- C3 coordinates as additive F3. Coordinates are (q,h)=(x+y,x).
-- Rotation in e1=(1,-1,0),e2=(0,1,-1) gives (q,h-q):
-- x'=-y=x-q, hence h'=h-q. Reflection fixing coordinate 0 gives
-- (q',h')=(-q,h). This is the actual mod3 lattice coordinate change.
-- Formal scope: finite coordinate obstruction, not the number-field
-- construction, ramification theorem or full group cohomology.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Data.Empty using (⊥)
import DASHI.Algebra.TriadicDepthOneCharacters as P
open P using (C3Phase; phase0; phase1; phase2; multiplyPhase; conjugatePhase)

Carrier : Set
Carrier = Σ C3Phase (λ _ → C3Phase)

rotate : Carrier → Carrier
rotate (q , h) = q , multiplyPhase h (conjugatePhase q)

reflect : Carrier → Carrier
reflect (q , h) = conjugatePhase q , h

observe : Carrier → C3Phase
observe (q , h) = q

rotationPreservesObservation : (v : Carrier) → observe (rotate v) ≡ observe v
rotationPreservesObservation (q , h) = refl

private
  cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
  cong f refl = refl

nonzeroQuotientNoFixedLift :
  (h : C3Phase) → rotate (phase1 , h) ≡ (phase1 , h) → ⊥
nonzeroQuotientNoFixedLift phase0 ()
nonzeroQuotientNoFixedLift phase1 ()
nonzeroQuotientNoFixedLift phase2 ()

noEquivariantSection :
  (section : C3Phase → Carrier) →
  ((q : C3Phase) → observe (section q) ≡ q) →
  ((q : C3Phase) → rotate (section q) ≡ section q) → ⊥
noEquivariantSection section rightInverse fixed =
  obstruction (section phase1) (rightInverse phase1) (fixed phase1)
  where
    obstruction : (v : Carrier) → observe v ≡ phase1 →
      rotate v ≡ v → ⊥
    obstruction (phase0 , h) () _
    obstruction (phase1 , h) refl p = nonzeroQuotientNoFixedLift h p
    obstruction (phase2 , h) () _
