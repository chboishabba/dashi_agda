module DASHI.Foundations.BishopPiDecimalNativeLiteralBatchAcceptanceExact where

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

import DASHI.Foundations.BishopChudnovskyLiteralBatchCrossExact as Literal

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

-- Original deepest literal; check the two raw cross inequalities.
-- The existing positive source and root witnesses are shared.
deep : Literal.Cross sp r left right (10 ^ 16) 31415926535897932
deep = Literal.cross
  (from-yes (31415926535897932 * Literal.denominator sp (Adapt.highBackend left right)
    NP.≤? (10 ^ 16) * Literal.numerator r (Adapt.highBackend left right)))
  (from-yes ((10 ^ 16) * Literal.numerator (suc r) (Adapt.lowBackend left right)
    NP.<? 31415926535897933 * Literal.denominator sp (Adapt.lowBackend left right)))

floor0 : Accept.G.Decimal.Bucket (Literal.scale (10 ^ 0)) (Z.+_ 3)
floor0 = Literal.bucket index bits sp r left right 0 3
  (from-yes (Adapt.scale bits NP.≟ suc sp))
  (from-yes ((r * r) NP.≤? Adapt.target bits))
  (from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r)))
  prefixLeft prefixRight
  (Literal.coarsen sp r left right 0 16 31415926535897932 3 1415926535897932
    (from-yes (31415926535897932 NP.≟ 1415926535897932 + 3 * (10 ^ 16)))
    (from-yes (1415926535897932 NP.<? (10 ^ 16))) deep)

floor1 : Accept.G.Decimal.Bucket (Literal.scale (10 ^ 1)) (Z.+_ 31)
floor1 = Literal.bucket index bits sp r left right 1 31
  (from-yes (Adapt.scale bits NP.≟ suc sp))
  (from-yes ((r * r) NP.≤? Adapt.target bits))
  (from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r)))
  prefixLeft prefixRight
  (Literal.coarsen sp r left right 1 15 31415926535897932 31 415926535897932
    (from-yes (31415926535897932 NP.≟ 415926535897932 + 31 * (10 ^ 15)))
    (from-yes (415926535897932 NP.<? (10 ^ 15))) deep)

floor8 : Accept.G.Decimal.Bucket (Literal.scale (10 ^ 8)) (Z.+_ 314159265)
floor8 = Literal.bucket index bits sp r left right 8 314159265
  (from-yes (Adapt.scale bits NP.≟ suc sp))
  (from-yes ((r * r) NP.≤? Adapt.target bits))
  (from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r)))
  prefixLeft prefixRight
  (Literal.coarsen sp r left right 8 8 31415926535897932 314159265 35897932
    (from-yes (31415926535897932 NP.≟ 35897932 + 314159265 * (10 ^ 8)))
    (from-yes (35897932 NP.<? (10 ^ 8))) deep)

floor16 : Accept.G.Decimal.Bucket (Literal.scale (10 ^ 16)) (Z.+_ 31415926535897932)
floor16 = Literal.bucket index bits sp r left right 16 31415926535897932
  (from-yes (Adapt.scale bits NP.≟ suc sp))
  (from-yes ((r * r) NP.≤? Adapt.target bits))
  (from-yes (suc (Adapt.target bits) NP.≤? (suc r * suc r)))
  prefixLeft prefixRight
  (Literal.coarsen sp r left right 16 0 31415926535897932 31415926535897932 0
    (from-yes (31415926535897932 NP.≟ 0 + 31415926535897932 * (10 ^ 0)))
    (from-yes (0 NP.<? (10 ^ 0))) deep)

