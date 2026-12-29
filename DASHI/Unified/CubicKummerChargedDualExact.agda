module DASHI.Unified.CubicKummerChargedDualExact where

-- Portfolio96: exact ramified reduction of the original integral A2 standard
-- lattice. Reuse original actual Kummer mod-3 carrier, no second C3 type.
-- Classical A2 discriminant, invariant forms and sign-valued determinant.
-- This module treats the original quotient (q,h)=(x+y,x) modulo 3.
-- Not an identification with the original characteristic-3 cyclotomic algebra,
-- nor a replacement for a positive physical Hilbert product.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_)
import DASHI.Algebra.TriadicDepthOneCharacters as P
import DASHI.Unified.CubicKummerIntegralResidualExact as K
open P using (C3Phase; phase0; phase1; phase2)

-- P.multiplyPhase is addition of the three original residue labels.
-- The field multiplication is NOT multiplication of symbolic roots of unity.
times : C3Phase → C3Phase → C3Phase
times phase0 _ = phase0
times phase1 x = x
times phase2 phase0 = phase0
times phase2 phase1 = phase2
times phase2 phase2 = phase1

minus : C3Phase → C3Phase
minus = P.conjugatePhase

plus : C3Phase → C3Phase → C3Phase
plus = P.multiplyPhase

chargePair : K.Carrier → K.Carrier → C3Phase
chargePair (q , h) (r , j) =
  plus (times h r) (minus (times q j))

-- The original A2 Gram form reduces to 2 q r modulo 3.
-- The missing h-direction is a genuine radical, not a missing coordinate.
gramMod3 : K.Carrier → K.Carrier → C3Phase
gramMod3 (q , h) (r , j) = minus (times q r)

radicalDirection : K.Carrier
radicalDirection = phase0 , phase1

gramRadical : (v : K.Carrier) →
  gramMod3 radicalDirection v ≡ phase0
gramRadical (q , h) = refl

basisQ basisH : K.Carrier
basisQ = phase1 , phase0
basisH = phase0 , phase1

-- Two charged probes reconstruct both original coordinates.
recoverCharge : C3Phase → C3Phase → K.Carrier
recoverCharge h minusQ = minus minusQ , h

chargeReadback : (v : K.Carrier) →
  recoverCharge (chargePair v basisQ) (chargePair v basisH) ≡ v
chargeReadback (phase0 , phase0) = refl
chargeReadback (phase0 , phase1) = refl
chargeReadback (phase0 , phase2) = refl
chargeReadback (phase1 , phase0) = refl
chargeReadback (phase1 , phase1) = refl
chargeReadback (phase1 , phase2) = refl
chargeReadback (phase2 , phase0) = refl
chargeReadback (phase2 , phase1) = refl
chargeReadback (phase2 , phase2) = refl

-- Threefold root rotation preserves the charge; original S3 reflection
-- reverses its sign. Exhaustive original 9x9 carrier proofs.
chargeUnderRotation : (u v : K.Carrier) →
  chargePair (K.rotate u) (K.rotate v) ≡ chargePair u v
chargeUnderRotation (phase0 , phase0) (phase0 , phase0) = refl
chargeUnderRotation (phase0 , phase0) (phase0 , phase1) = refl
chargeUnderRotation (phase0 , phase0) (phase0 , phase2) = refl
chargeUnderRotation (phase0 , phase0) (phase1 , phase0) = refl
chargeUnderRotation (phase0 , phase0) (phase1 , phase1) = refl
chargeUnderRotation (phase0 , phase0) (phase1 , phase2) = refl
chargeUnderRotation (phase0 , phase0) (phase2 , phase0) = refl
chargeUnderRotation (phase0 , phase0) (phase2 , phase1) = refl
chargeUnderRotation (phase0 , phase0) (phase2 , phase2) = refl
chargeUnderRotation (phase0 , phase1) (phase0 , phase0) = refl
chargeUnderRotation (phase0 , phase1) (phase0 , phase1) = refl
chargeUnderRotation (phase0 , phase1) (phase0 , phase2) = refl
chargeUnderRotation (phase0 , phase1) (phase1 , phase0) = refl
chargeUnderRotation (phase0 , phase1) (phase1 , phase1) = refl
chargeUnderRotation (phase0 , phase1) (phase1 , phase2) = refl
chargeUnderRotation (phase0 , phase1) (phase2 , phase0) = refl
chargeUnderRotation (phase0 , phase1) (phase2 , phase1) = refl
chargeUnderRotation (phase0 , phase1) (phase2 , phase2) = refl
chargeUnderRotation (phase0 , phase2) (phase0 , phase0) = refl
chargeUnderRotation (phase0 , phase2) (phase0 , phase1) = refl
chargeUnderRotation (phase0 , phase2) (phase0 , phase2) = refl
chargeUnderRotation (phase0 , phase2) (phase1 , phase0) = refl
chargeUnderRotation (phase0 , phase2) (phase1 , phase1) = refl
chargeUnderRotation (phase0 , phase2) (phase1 , phase2) = refl
chargeUnderRotation (phase0 , phase2) (phase2 , phase0) = refl
chargeUnderRotation (phase0 , phase2) (phase2 , phase1) = refl
chargeUnderRotation (phase0 , phase2) (phase2 , phase2) = refl
chargeUnderRotation (phase1 , phase0) (phase0 , phase0) = refl
chargeUnderRotation (phase1 , phase0) (phase0 , phase1) = refl
chargeUnderRotation (phase1 , phase0) (phase0 , phase2) = refl
chargeUnderRotation (phase1 , phase0) (phase1 , phase0) = refl
chargeUnderRotation (phase1 , phase0) (phase1 , phase1) = refl
chargeUnderRotation (phase1 , phase0) (phase1 , phase2) = refl
chargeUnderRotation (phase1 , phase0) (phase2 , phase0) = refl
chargeUnderRotation (phase1 , phase0) (phase2 , phase1) = refl
chargeUnderRotation (phase1 , phase0) (phase2 , phase2) = refl
chargeUnderRotation (phase1 , phase1) (phase0 , phase0) = refl
chargeUnderRotation (phase1 , phase1) (phase0 , phase1) = refl
chargeUnderRotation (phase1 , phase1) (phase0 , phase2) = refl
chargeUnderRotation (phase1 , phase1) (phase1 , phase0) = refl
chargeUnderRotation (phase1 , phase1) (phase1 , phase1) = refl
chargeUnderRotation (phase1 , phase1) (phase1 , phase2) = refl
chargeUnderRotation (phase1 , phase1) (phase2 , phase0) = refl
chargeUnderRotation (phase1 , phase1) (phase2 , phase1) = refl
chargeUnderRotation (phase1 , phase1) (phase2 , phase2) = refl
chargeUnderRotation (phase1 , phase2) (phase0 , phase0) = refl
chargeUnderRotation (phase1 , phase2) (phase0 , phase1) = refl
chargeUnderRotation (phase1 , phase2) (phase0 , phase2) = refl
chargeUnderRotation (phase1 , phase2) (phase1 , phase0) = refl
chargeUnderRotation (phase1 , phase2) (phase1 , phase1) = refl
chargeUnderRotation (phase1 , phase2) (phase1 , phase2) = refl
chargeUnderRotation (phase1 , phase2) (phase2 , phase0) = refl
chargeUnderRotation (phase1 , phase2) (phase2 , phase1) = refl
chargeUnderRotation (phase1 , phase2) (phase2 , phase2) = refl
chargeUnderRotation (phase2 , phase0) (phase0 , phase0) = refl
chargeUnderRotation (phase2 , phase0) (phase0 , phase1) = refl
chargeUnderRotation (phase2 , phase0) (phase0 , phase2) = refl
chargeUnderRotation (phase2 , phase0) (phase1 , phase0) = refl
chargeUnderRotation (phase2 , phase0) (phase1 , phase1) = refl
chargeUnderRotation (phase2 , phase0) (phase1 , phase2) = refl
chargeUnderRotation (phase2 , phase0) (phase2 , phase0) = refl
chargeUnderRotation (phase2 , phase0) (phase2 , phase1) = refl
chargeUnderRotation (phase2 , phase0) (phase2 , phase2) = refl
chargeUnderRotation (phase2 , phase1) (phase0 , phase0) = refl
chargeUnderRotation (phase2 , phase1) (phase0 , phase1) = refl
chargeUnderRotation (phase2 , phase1) (phase0 , phase2) = refl
chargeUnderRotation (phase2 , phase1) (phase1 , phase0) = refl
chargeUnderRotation (phase2 , phase1) (phase1 , phase1) = refl
chargeUnderRotation (phase2 , phase1) (phase1 , phase2) = refl
chargeUnderRotation (phase2 , phase1) (phase2 , phase0) = refl
chargeUnderRotation (phase2 , phase1) (phase2 , phase1) = refl
chargeUnderRotation (phase2 , phase1) (phase2 , phase2) = refl
chargeUnderRotation (phase2 , phase2) (phase0 , phase0) = refl
chargeUnderRotation (phase2 , phase2) (phase0 , phase1) = refl
chargeUnderRotation (phase2 , phase2) (phase0 , phase2) = refl
chargeUnderRotation (phase2 , phase2) (phase1 , phase0) = refl
chargeUnderRotation (phase2 , phase2) (phase1 , phase1) = refl
chargeUnderRotation (phase2 , phase2) (phase1 , phase2) = refl
chargeUnderRotation (phase2 , phase2) (phase2 , phase0) = refl
chargeUnderRotation (phase2 , phase2) (phase2 , phase1) = refl
chargeUnderRotation (phase2 , phase2) (phase2 , phase2) = refl

chargeUnderReflection : (u v : K.Carrier) →
  chargePair (K.reflect u) (K.reflect v) ≡ minus (chargePair u v)
chargeUnderReflection (phase0 , phase0) (phase0 , phase0) = refl
chargeUnderReflection (phase0 , phase0) (phase0 , phase1) = refl
chargeUnderReflection (phase0 , phase0) (phase0 , phase2) = refl
chargeUnderReflection (phase0 , phase0) (phase1 , phase0) = refl
chargeUnderReflection (phase0 , phase0) (phase1 , phase1) = refl
chargeUnderReflection (phase0 , phase0) (phase1 , phase2) = refl
chargeUnderReflection (phase0 , phase0) (phase2 , phase0) = refl
chargeUnderReflection (phase0 , phase0) (phase2 , phase1) = refl
chargeUnderReflection (phase0 , phase0) (phase2 , phase2) = refl
chargeUnderReflection (phase0 , phase1) (phase0 , phase0) = refl
chargeUnderReflection (phase0 , phase1) (phase0 , phase1) = refl
chargeUnderReflection (phase0 , phase1) (phase0 , phase2) = refl
chargeUnderReflection (phase0 , phase1) (phase1 , phase0) = refl
chargeUnderReflection (phase0 , phase1) (phase1 , phase1) = refl
chargeUnderReflection (phase0 , phase1) (phase1 , phase2) = refl
chargeUnderReflection (phase0 , phase1) (phase2 , phase0) = refl
chargeUnderReflection (phase0 , phase1) (phase2 , phase1) = refl
chargeUnderReflection (phase0 , phase1) (phase2 , phase2) = refl
chargeUnderReflection (phase0 , phase2) (phase0 , phase0) = refl
chargeUnderReflection (phase0 , phase2) (phase0 , phase1) = refl
chargeUnderReflection (phase0 , phase2) (phase0 , phase2) = refl
chargeUnderReflection (phase0 , phase2) (phase1 , phase0) = refl
chargeUnderReflection (phase0 , phase2) (phase1 , phase1) = refl
chargeUnderReflection (phase0 , phase2) (phase1 , phase2) = refl
chargeUnderReflection (phase0 , phase2) (phase2 , phase0) = refl
chargeUnderReflection (phase0 , phase2) (phase2 , phase1) = refl
chargeUnderReflection (phase0 , phase2) (phase2 , phase2) = refl
chargeUnderReflection (phase1 , phase0) (phase0 , phase0) = refl
chargeUnderReflection (phase1 , phase0) (phase0 , phase1) = refl
chargeUnderReflection (phase1 , phase0) (phase0 , phase2) = refl
chargeUnderReflection (phase1 , phase0) (phase1 , phase0) = refl
chargeUnderReflection (phase1 , phase0) (phase1 , phase1) = refl
chargeUnderReflection (phase1 , phase0) (phase1 , phase2) = refl
chargeUnderReflection (phase1 , phase0) (phase2 , phase0) = refl
chargeUnderReflection (phase1 , phase0) (phase2 , phase1) = refl
chargeUnderReflection (phase1 , phase0) (phase2 , phase2) = refl
chargeUnderReflection (phase1 , phase1) (phase0 , phase0) = refl
chargeUnderReflection (phase1 , phase1) (phase0 , phase1) = refl
chargeUnderReflection (phase1 , phase1) (phase0 , phase2) = refl
chargeUnderReflection (phase1 , phase1) (phase1 , phase0) = refl
chargeUnderReflection (phase1 , phase1) (phase1 , phase1) = refl
chargeUnderReflection (phase1 , phase1) (phase1 , phase2) = refl
chargeUnderReflection (phase1 , phase1) (phase2 , phase0) = refl
chargeUnderReflection (phase1 , phase1) (phase2 , phase1) = refl
chargeUnderReflection (phase1 , phase1) (phase2 , phase2) = refl
chargeUnderReflection (phase1 , phase2) (phase0 , phase0) = refl
chargeUnderReflection (phase1 , phase2) (phase0 , phase1) = refl
chargeUnderReflection (phase1 , phase2) (phase0 , phase2) = refl
chargeUnderReflection (phase1 , phase2) (phase1 , phase0) = refl
chargeUnderReflection (phase1 , phase2) (phase1 , phase1) = refl
chargeUnderReflection (phase1 , phase2) (phase1 , phase2) = refl
chargeUnderReflection (phase1 , phase2) (phase2 , phase0) = refl
chargeUnderReflection (phase1 , phase2) (phase2 , phase1) = refl
chargeUnderReflection (phase1 , phase2) (phase2 , phase2) = refl
chargeUnderReflection (phase2 , phase0) (phase0 , phase0) = refl
chargeUnderReflection (phase2 , phase0) (phase0 , phase1) = refl
chargeUnderReflection (phase2 , phase0) (phase0 , phase2) = refl
chargeUnderReflection (phase2 , phase0) (phase1 , phase0) = refl
chargeUnderReflection (phase2 , phase0) (phase1 , phase1) = refl
chargeUnderReflection (phase2 , phase0) (phase1 , phase2) = refl
chargeUnderReflection (phase2 , phase0) (phase2 , phase0) = refl
chargeUnderReflection (phase2 , phase0) (phase2 , phase1) = refl
chargeUnderReflection (phase2 , phase0) (phase2 , phase2) = refl
chargeUnderReflection (phase2 , phase1) (phase0 , phase0) = refl
chargeUnderReflection (phase2 , phase1) (phase0 , phase1) = refl
chargeUnderReflection (phase2 , phase1) (phase0 , phase2) = refl
chargeUnderReflection (phase2 , phase1) (phase1 , phase0) = refl
chargeUnderReflection (phase2 , phase1) (phase1 , phase1) = refl
chargeUnderReflection (phase2 , phase1) (phase1 , phase2) = refl
chargeUnderReflection (phase2 , phase1) (phase2 , phase0) = refl
chargeUnderReflection (phase2 , phase1) (phase2 , phase1) = refl
chargeUnderReflection (phase2 , phase1) (phase2 , phase2) = refl
chargeUnderReflection (phase2 , phase2) (phase0 , phase0) = refl
chargeUnderReflection (phase2 , phase2) (phase0 , phase1) = refl
chargeUnderReflection (phase2 , phase2) (phase0 , phase2) = refl
chargeUnderReflection (phase2 , phase2) (phase1 , phase0) = refl
chargeUnderReflection (phase2 , phase2) (phase1 , phase1) = refl
chargeUnderReflection (phase2 , phase2) (phase1 , phase2) = refl
chargeUnderReflection (phase2 , phase2) (phase2 , phase0) = refl
chargeUnderReflection (phase2 , phase2) (phase2 , phase1) = refl
chargeUnderReflection (phase2 , phase2) (phase2 , phase2) = refl

-- Radical witness: the scalar gram cannot observe h, but charged basisQ
-- reads h exactly. These witnesses are source-level finite theorems.
chargedRadicalReadback : chargePair radicalDirection basisQ ≡ phase1
chargedRadicalReadback = refl
