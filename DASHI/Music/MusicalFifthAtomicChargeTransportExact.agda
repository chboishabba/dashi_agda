module DASHI.Music.MusicalFifthAtomicChargeTransportExact where

-- Original musical MDL note: pitch classes Z/12, fifth +7, CRT C3×C4.
-- Uses the existing P13 cyclic exponent carrier as a selected chart;
-- a pitch is not physically a finite-field unit or an atomic orbital.
-- Atomic charge cycling is not spatial rotation.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_)
import DASHI.Foundations.P13UnitGroupC12Witness as P
import DASHI.Physics.Chemistry.AtomicPeriodicTable369MagneticC3PhysicalRealizationExact as A
import DASHI.Music.MusicalSymmetryDynamicsCore as Music

Pitch : Set
Pitch = P.P13UnitClass

data Quarter : Set where
  q0 q1 q2 q3 : Quarter

quarterPrev : Quarter → Quarter
quarterPrev q0 = q3
quarterPrev q1 = q0
quarterPrev q2 = q1
quarterPrev q3 = q2

crt : Pitch → A.MagneticState × Quarter
crt P.p13-unit0 = A.mZero , q0
crt P.p13-unit1 = A.mPosOne , q1
crt P.p13-unit2 = A.mNegOne , q2
crt P.p13-unit3 = A.mZero , q3
crt P.p13-unit4 = A.mPosOne , q0
crt P.p13-unit5 = A.mNegOne , q1
crt P.p13-unit6 = A.mZero , q2
crt P.p13-unit7 = A.mPosOne , q3
crt P.p13-unit8 = A.mNegOne , q0
crt P.p13-unit9 = A.mZero , q1
crt P.p13-unit10 = A.mPosOne , q2
crt P.p13-unit11 = A.mNegOne , q3

uncrt : A.MagneticState × Quarter → Pitch
uncrt (A.mZero , q0) = P.p13-unit0
uncrt (A.mPosOne , q1) = P.p13-unit1
uncrt (A.mNegOne , q2) = P.p13-unit2
uncrt (A.mZero , q3) = P.p13-unit3
uncrt (A.mPosOne , q0) = P.p13-unit4
uncrt (A.mNegOne , q1) = P.p13-unit5
uncrt (A.mZero , q2) = P.p13-unit6
uncrt (A.mPosOne , q3) = P.p13-unit7
uncrt (A.mNegOne , q0) = P.p13-unit8
uncrt (A.mZero , q1) = P.p13-unit9
uncrt (A.mPosOne , q2) = P.p13-unit10
uncrt (A.mNegOne , q3) = P.p13-unit11

uncrtCrt : (p : Pitch) → uncrt (crt p) ≡ p
uncrtCrt P.p13-unit0 = refl
uncrtCrt P.p13-unit1 = refl
uncrtCrt P.p13-unit2 = refl
uncrtCrt P.p13-unit3 = refl
uncrtCrt P.p13-unit4 = refl
uncrtCrt P.p13-unit5 = refl
uncrtCrt P.p13-unit6 = refl
uncrtCrt P.p13-unit7 = refl
uncrtCrt P.p13-unit8 = refl
uncrtCrt P.p13-unit9 = refl
uncrtCrt P.p13-unit10 = refl
uncrtCrt P.p13-unit11 = refl

crtUncrt : (p : A.MagneticState × Quarter) → crt (uncrt p) ≡ p
crtUncrt (A.mZero , q0) = refl
crtUncrt (A.mPosOne , q1) = refl
crtUncrt (A.mNegOne , q2) = refl
crtUncrt (A.mZero , q3) = refl
crtUncrt (A.mPosOne , q0) = refl
crtUncrt (A.mNegOne , q1) = refl
crtUncrt (A.mZero , q2) = refl
crtUncrt (A.mPosOne , q3) = refl
crtUncrt (A.mNegOne , q0) = refl
crtUncrt (A.mZero , q1) = refl
crtUncrt (A.mPosOne , q2) = refl
crtUncrt (A.mNegOne , q3) = refl

fifth : Pitch → Pitch
fifth = P.composeP13UnitClass P.p13-unit7

advance : A.MagneticState × Quarter → A.MagneticState × Quarter
advance (m , q) = A.chargePositiveStep m , quarterPrev q

fifthCRT : (p : Pitch) → crt (fifth p) ≡ advance (crt p)
fifthCRT P.p13-unit0 = refl
fifthCRT P.p13-unit1 = refl
fifthCRT P.p13-unit2 = refl
fifthCRT P.p13-unit3 = refl
fifthCRT P.p13-unit4 = refl
fifthCRT P.p13-unit5 = refl
fifthCRT P.p13-unit6 = refl
fifthCRT P.p13-unit7 = refl
fifthCRT P.p13-unit8 = refl
fifthCRT P.p13-unit9 = refl
fifthCRT P.p13-unit10 = refl
fifthCRT P.p13-unit11 = refl

-- Original pitch inversion, instantiated in the original repair core.
invert : Pitch → Pitch
invert = P.inverseP13UnitClass

invertTwice : (p : Pitch) → invert (invert p) ≡ p
invertTwice P.p13-unit0 = refl
invertTwice P.p13-unit1 = refl
invertTwice P.p13-unit2 = refl
invertTwice P.p13-unit3 = refl
invertTwice P.p13-unit4 = refl
invertTwice P.p13-unit5 = refl
invertTwice P.p13-unit6 = refl
invertTwice P.p13-unit7 = refl
invertTwice P.p13-unit8 = refl
invertTwice P.p13-unit9 = refl
invertTwice P.p13-unit10 = refl
invertTwice P.p13-unit11 = refl

pitchInversion : Music.InvolutiveSymmetry Pitch
pitchInversion = record { symmetry = invert ; involutive = invertTwice }

melodicInversion : List Pitch → List Pitch
melodicInversion [] = []
melodicInversion (p ∷ ps) = invert p ∷ melodicInversion ps

melodicTwice : (ps : List Pitch) → melodicInversion (melodicInversion ps) ≡ ps
melodicTwice [] = refl
melodicTwice (p ∷ ps) rewrite invertTwice p | melodicTwice ps = refl

melodySymmetry : Music.InvolutiveSymmetry (List Pitch)
melodySymmetry = record { symmetry = melodicInversion ; involutive = melodicTwice }

-- A selected five-step window in the order-12 orbit, not a C5 subgroup.
pentatonicWindow : Pitch → List Pitch
pentatonicWindow p = p ∷ fifth p ∷ fifth (fifth p) ∷
  fifth (fifth (fifth p)) ∷ fifth (fifth (fifth (fifth p))) ∷ []

cMajorPentatonic : pentatonicWindow P.p13-unit0 ≡
  (P.p13-unit0 ∷ P.p13-unit7 ∷ P.p13-unit2 ∷ P.p13-unit9 ∷ P.p13-unit4 ∷ [])
cMajorPentatonic = refl
