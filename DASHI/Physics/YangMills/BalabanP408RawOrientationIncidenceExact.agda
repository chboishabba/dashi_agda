module DASHI.Physics.YangMills.BalabanP408RawOrientationIncidenceExact where

-- Reuse the existing binary-to-antipodal codec. A nonconstant raw
-- orientation exchange necessarily mixes two adjacent plaquette edges.
-- This finite incidence fact does not assume a physical spectral gap.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import DASHI.ComputerScience.BinaryThreeBitTwoTritAntipodalCodecExact
  using (Bit3; bits3; complementBit3)

data Plane : Set where
  xy xz yz : Plane

different : Bool → Bool → Bool
different false false = false
different false true = true
different true false = true
different true true = false

nonconstant : Bit3 → Bool
nonconstant (bits3 false false false) = false
nonconstant (bits3 true true true) = false
nonconstant (bits3 false false true) = true
nonconstant (bits3 false true false) = true
nonconstant (bits3 false true true) = true
nonconstant (bits3 true false false) = true
nonconstant (bits3 true false true) = true
nonconstant (bits3 true true false) = true

mixed : Bit3 → Plane → Bool
mixed (bits3 a b c) xy = different a b
mixed (bits3 a b c) xz = different a c
mixed (bits3 a b c) yz = different b c

mixedPlane : Bit3 → Plane
mixedPlane (bits3 false false false) = xy
mixedPlane (bits3 false false true) = xz
mixedPlane (bits3 false true false) = xy
mixedPlane (bits3 false true true) = xy
mixedPlane (bits3 true false false) = xy
mixedPlane (bits3 true false true) = xy
mixedPlane (bits3 true true false) = xz
mixedPlane (bits3 true true true) = xy

mixedPlaneCorrect : (b : Bit3) → nonconstant b ≡ true → mixed b (mixedPlane b) ≡ true
mixedPlaneCorrect (bits3 false false false) ()
mixedPlaneCorrect (bits3 false false true) refl = refl
mixedPlaneCorrect (bits3 false true false) refl = refl
mixedPlaneCorrect (bits3 false true true) refl = refl
mixedPlaneCorrect (bits3 true false false) refl = refl
mixedPlaneCorrect (bits3 true false true) refl = refl
mixedPlaneCorrect (bits3 true true false) refl = refl
mixedPlaneCorrect (bits3 true true true) ()

antipodalPlane : (b : Bit3) → mixedPlane (complementBit3 b) ≡ mixedPlane b
antipodalPlane (bits3 false false false) = refl
antipodalPlane (bits3 false false true) = refl
antipodalPlane (bits3 false true false) = refl
antipodalPlane (bits3 false true true) = refl
antipodalPlane (bits3 true false false) = refl
antipodalPlane (bits3 true false true) = refl
antipodalPlane (bits3 true true false) = refl
antipodalPlane (bits3 true true true) = refl
