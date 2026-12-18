module DASHI.Programmes.DashifinePolynomialReflectionTransportExact where

-- Source: chboishabba/dashifine, main blobs:
-- 7db6b5eccaff8cb6e25667533aa7edf5118f7b24
-- 26_hepdata_BCD_iterated_contraction_dashi_native_project_to_field_first.py
-- (fit_poly_centered_logx: GLS/WLS in centered log-x powers);
-- 228c7e2a017817a426a57cecdd58e04ad9aa941c
-- 26_hepdata_mdl_fejer_closestpoint_signature.py (P_mask_b1_b3).
-- Exact rational model of recorded decimal coefficients, not a proof
-- of the floating-point optimizer or an identification of fitted beta
-- with the trialectic AC/CA semantic roles. The common action is reflection.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)

record Beta5 : Set where
  constructor beta
  field
    b0 b1 b2 b3 b4 : ℚ
open Beta5

evaluate : Beta5 → ℚ → ℚ
evaluate (beta a b c d e) x = a + x * (b + x * (c + x * (d + x * e)))

record Even3 : Set where
  constructor even
  field
    c0 c2 c4 : ℚ
open Even3

record Odd2 : Set where
  constructor odd
  field
    c1 c3 : ℚ
open Odd2

split : Beta5 → Even3 × Odd2
split (beta a b c d e) = even a c e , odd b d

join : Even3 × Odd2 → Beta5
join (even a c e , odd b d) = beta a b c d e

joinSplit : (p : Beta5) → join (split p) ≡ p
joinSplit (beta a b c d e) = refl

splitJoin : (p : Even3 × Odd2) → split (join p) ≡ p
splitJoin (even a c e , odd b d) = refl

reflect : Beta5 → Beta5
reflect (beta a b c d e) = beta a (- b) c (- d) e

reflectSplit : (p : Beta5) →
  split (reflect p) ≡ (even (b0 p) (b2 p) (b4 p) , odd (- b1 p) (- b3 p))
reflectSplit (beta a b c d e) = refl

evaluateReflect : (p : Beta5) (x : ℚ) → evaluate (reflect p) x ≡ evaluate p (- x)
evaluateReflect (beta a b c d e) x = solve (a ∷ b ∷ c ∷ d ∷ e ∷ x ∷ [])

project : Beta5 → Beta5
project (beta a b c d e) = beta a 0ℚ c 0ℚ e

projectIdempotent : (p : Beta5) → project (project p) ≡ project p
projectIdempotent (beta a b c d e) = refl

projectReflect : (p : Beta5) → project (reflect p) ≡ project p
projectReflect (beta a b c d e) = refl

oddPart : Beta5 → ℚ → ℚ
oddPart (beta a b c d e) x = x * (b + x * x * d)

evaluateSplit : (p : Beta5) (x : ℚ) →
  evaluate p x ≡ evaluate (project p) x + oddPart p x
evaluateSplit (beta a b c d e) x = solve (a ∷ b ∷ c ∷ d ∷ e ∷ x ∷ [])

-- No division required. The actual projector is the Reynolds average
-- of x -> -x on polynomial evaluations.
reynolds : (p : Beta5) (x : ℚ) →
  evaluate p x + evaluate p (- x) ≡ evaluate (project p) x + evaluate (project p) x
reynolds (beta a b c d e) x = solve (a ∷ b ∷ c ∷ d ∷ e ∷ x ∷ [])

sq : ℚ → ℚ
sq x = x * x

distanceSquared : Beta5 → Beta5 → ℚ
distanceSquared (beta a b c d e) (beta A B C D E) =
  sq (a - A) + sq (b - B) + sq (c - C) + sq (d - D) + sq (e - E)

defectSquared : Beta5 → ℚ
defectSquared p = sq (b1 p) + sq (b3 p)

-- Exact closest-point/Pythagorean identity for EVERY even target.
-- This is the source of Fejer monotonicity for the projection itself;
-- the separately fitted optimization iterations need their own premise.
pythagoras : (p : Beta5) (a c e : ℚ) →
  distanceSquared p (beta a 0ℚ c 0ℚ e) ≡
  distanceSquared (project p) (beta a 0ℚ c 0ℚ e) + defectSquared p
pythagoras (beta p q r s t) a c e =
  solve (p ∷ q ∷ r ∷ s ∷ t ∷ a ∷ c ∷ e ∷ [])
