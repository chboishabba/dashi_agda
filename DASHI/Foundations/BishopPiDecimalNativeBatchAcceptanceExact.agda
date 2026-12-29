module DASHI.Foundations.BishopPiDecimalNativeBatchAcceptanceExact where

open import Agda.Builtin.Nat using (Nat; suc; _*_)
open import Data.Nat.Base using (_^_)
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable.Core using (from-yes)
import Data.Integer.Base as Z
import Data.Rational.Unnormalised as Q
import Data.Rational.Unnormalised.Properties as QP
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as W
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as Adapt
import DASHI.Moonshine.CM163BishopHecke41AdaptiveGMPAcceptanceExact as Accept

open import Agda.Builtin.Equality using (_≡_)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as Carry
import DASHI.Foundations.BishopPiDecimalSourceCylinderExact as Cylinder
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal

-- Original backend prefix coordinates; different common factors allowed.
index bits sp r : Nat
index = 2
bits = 118
sp = 332306998946228968225951765070086143
r = 33239006531396714581508355731399595671

left right : CH.PositiveSum
left = CH.positiveSum 62453333529599338638812793969417238785287 4595059535740592615694375321599999
right = CH.positiveSum 442701088082602201320475212957639745396918929879878717488319 32572126118977842526239778084695200002316697599999999

decimalScale : Q.ℚᵘ
decimalScale = Z.+_ (10 ^ 16) Q./ 1

digit : Z.ℤ
digit = Z.+_ 31415926535897932

prefixLeft : Adapt.SamePrefix left (W.v index)
prefixLeft = record { cross = from-yes
  ((CH.num left * CH.den (W.v index)) NP.≟ (CH.num (W.v index) * CH.den left)) }
prefixRight : Adapt.SamePrefix right (W.v (suc index))
prefixRight = record { cross = from-yes
  ((CH.num right * CH.den (W.v (suc index))) NP.≟ (CH.num (W.v (suc index)) * CH.den right)) }

-- One deepest native receipt; no supplied infinite prefix family.
deep : Cylinder.DeepReceipt 16
deep = record
  { n = index
  ; b = bits
  ; sp = sp
  ; r = r
  ; x = left
  ; y = right
  ; scaleEq = from-yes (Adapt.scale bits NP.≟ suc sp)
  ; rootLo = from-yes ((r * r) NP.≤? Adapt.target bits)
  ; rootHi = from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r))
  ; leftRatio = prefixLeft
  ; rightRatio = prefixRight
  ; upper = from-yes
      (Carry.scaleNumerator (Carry.lowerA (suc r) (Adapt.lowBackend left right)) 16
        NP.<? (suc (Carry.receiptPrefix sp r left right 16) *
          suc (Carry.lowerDPred sp (Adapt.lowBackend left right))))
  }

deepLiteral : Nat
deepLiteral = 31415926535897932

deepMatch : Cylinder.shadow deep 16 ≡ deepLiteral
deepMatch = from-yes (Cylinder.shadow deep 16 NP.≟ deepLiteral)

-- Coarsen the SAME authenticated deepest source, including zero depth.
match0 : Cylinder.shadow deep 0 ≡ 3
match0 = trans (sym (Carry.receiptDropPrefix sp r left right 0 16))
  (trans (cong (Carry.dropDecimal 16) deepMatch)
    (from-yes (Carry.dropDecimal 16 deepLiteral NP.≟ 3)))

floor0 : Normal.Floor.Bucket (Normal.decimalScale 0) (Z.+_ 3)
floor0 = subst (λ v → Normal.Floor.Bucket (Normal.decimalScale 0) (Z.+_ v))
  match0 (Cylinder.certifyShadow 0 16 deep)

-- Coarsen the SAME authenticated deepest source, including zero depth.
match1 : Cylinder.shadow deep 1 ≡ 31
match1 = trans (sym (Carry.receiptDropPrefix sp r left right 1 15))
  (trans (cong (Carry.dropDecimal 15) deepMatch)
    (from-yes (Carry.dropDecimal 15 deepLiteral NP.≟ 31)))

floor1 : Normal.Floor.Bucket (Normal.decimalScale 1) (Z.+_ 31)
floor1 = subst (λ v → Normal.Floor.Bucket (Normal.decimalScale 1) (Z.+_ v))
  match1 (Cylinder.certifyShadow 1 15 deep)

-- Coarsen the SAME authenticated deepest source, including zero depth.
match8 : Cylinder.shadow deep 8 ≡ 314159265
match8 = trans (sym (Carry.receiptDropPrefix sp r left right 8 8))
  (trans (cong (Carry.dropDecimal 8) deepMatch)
    (from-yes (Carry.dropDecimal 8 deepLiteral NP.≟ 314159265)))

floor8 : Normal.Floor.Bucket (Normal.decimalScale 8) (Z.+_ 314159265)
floor8 = subst (λ v → Normal.Floor.Bucket (Normal.decimalScale 8) (Z.+_ v))
  match8 (Cylinder.certifyShadow 8 8 deep)

-- Coarsen the SAME authenticated deepest source, including zero depth.
match16 : Cylinder.shadow deep 16 ≡ 31415926535897932
match16 = trans (sym (Carry.receiptDropPrefix sp r left right 16 0))
  (trans (cong (Carry.dropDecimal 0) deepMatch)
    (from-yes (Carry.dropDecimal 0 deepLiteral NP.≟ 31415926535897932)))

floor16 : Normal.Floor.Bucket (Normal.decimalScale 16) (Z.+_ 31415926535897932)
floor16 = subst (λ v → Normal.Floor.Bucket (Normal.decimalScale 16) (Z.+_ v))
  match16 (Cylinder.certifyShadow 16 0 deep)
