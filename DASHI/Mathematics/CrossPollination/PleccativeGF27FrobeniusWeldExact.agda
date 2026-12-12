module DASHI.Mathematics.CrossPollination.PleccativeGF27FrobeniusWeldExact where

-- JMD/DASHI; original native ternary point and Griess signed Singer actor
-- from RHFourWindowC26NativeHyperfabricSquareExact. Classical finite fields
-- and normal bases retain attribution. No field structure on Z[C3]/3.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as C
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import DASHI.Analysis.RHFourWindowC26NativeHyperfabricSquareExact as G

open C using (ternary27Point)
open S using (sspZero; sspPosOne; sspNegOne)
open F using (add3; sub3)

Point : Set
Point = C.Ternary27Point

-- Polynomial coordinates a+bα+cα², α³=α-1.
-- Native Griess cyclic basis [e1, G e1, G² e1].
toGrade : Point → Point
toGrade (ternary27Point a b c) =
  ternary27Point (add3 (sub3 a b) c) c (sub3 (sub3 sspZero b) c)

fromGrade : Point → Point
fromGrade (ternary27Point x y z) =
  ternary27Point (sub3 (add3 x y) z) (sub3 (sub3 sspZero y) z) y

gradeRoundtrip : ∀ x → fromGrade (toGrade x) ≡ x
gradeRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
gradeRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

polynomialRoundtrip : ∀ x → toGrade (fromGrade x) ≡ x
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
polynomialRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

timesAlpha : Point → Point
timesAlpha (ternary27Point a b c) = ternary27Point (sub3 sspZero c) (add3 a c) b

alphaActor : ∀ x → toGrade (timesAlpha x) ≡ G.gradeOrder26 (toGrade x)
alphaActor (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
alphaActor (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
alphaActor (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
alphaActor (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
alphaActor (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
alphaActor (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

scale : S.SSPTrit → Point → Point
scale sspZero x = C.origin
scale sspPosOne x = x
scale sspNegOne x = G.subGrade C.origin x

-- Field product uses the actual original Griess grade actor.
gradeMul : Point → Point → Point
gradeMul x y with fromGrade y
... | ternary27Point a b c =
  G.addGrade (G.addGrade (scale a x) (scale b (G.gradeOrder26 x)))
    (scale c (G.gradeOrder26 (G.gradeOrder26 x)))

fieldMul : Point → Point → Point
fieldMul x y = fromGrade (gradeMul (toGrade x) (toGrade y))

frobenius : Point → Point
frobenius (ternary27Point a b c) =
  ternary27Point (add3 (sub3 a b) c) (add3 b c) c

cubeIsFrobenius : ∀ x → fieldMul x (fieldMul x x) ≡ frobenius x
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
cubeIsFrobenius (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

-- Normal basis β=α², β³=1+α+α², β⁹=1-α+α².
-- These three columns are invertible even in characteristic three.
normal : Point → Point
normal (ternary27Point p n t) =
  ternary27Point (add3 n t) (sub3 n t) (add3 (add3 p n) t)

unNormal : Point → Point
unNormal (ternary27Point a b c) =
  ternary27Point (sub3 c a) (sub3 sspZero (add3 a b)) (sub3 b a)

normalRoundtrip : ∀ x → unNormal (normal x) ≡ x
normalRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
normalRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

unNormalRoundtrip : ∀ x → normal (unNormal x) ≡ x
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
unNormalRoundtrip (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

rotateRaw : Point → Point
rotateRaw (ternary27Point p n t) = ternary27Point t p n

normalPhase : ∀ x → normal (rotateRaw x) ≡ frobenius (normal x)
normalPhase (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
normalPhase (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
normalPhase (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
normalPhase (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
normalPhase (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
normalPhase (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

frobeniusCube : ∀ x → frobenius (frobenius (frobenius x)) ≡ x
frobeniusCube (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
frobeniusCube (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

-- The original Eisenstein evaluation differences (p-t,n-t).
-- F-I identifies its additive quotient with the trace-zero plane.
difference : Point → S.SSPTrit × S.SSPTrit
difference (ternary27Point p n t) = sub3 p t , sub3 n t

quotientIntoTraceZero : S.SSPTrit × S.SSPTrit → Point
quotientIntoTraceZero (a , b) = ternary27Point a (add3 a b) sspZero

nilpotent : Point → Point
nilpotent x = G.subGrade (frobenius x) x

differenceSquare : ∀ x → nilpotent (normal x) ≡ quotientIntoTraceZero (difference x)
differenceSquare (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
differenceSquare (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

trace : Point → Point
trace x = G.addGrade (G.addGrade x (frobenius x)) (frobenius (frobenius x))

nilpotentSquareIsTrace : ∀ x → nilpotent (nilpotent x) ≡ trace x
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
nilpotentSquareIsTrace (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

nilpotentCube : ∀ x → nilpotent (nilpotent (nilpotent x)) ≡ C.origin
nilpotentCube (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
nilpotentCube (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

-- One expansion and both contractions sum to a CONSTANT in the full
-- normal-basis carrier. The cyclotomic observation forgets that constant.
triangleRaw : Point → Point
triangleRaw x = G.addGrade (G.addGrade x (rotateRaw x)) (rotateRaw (rotateRaw x))

triangleTrace : ∀ x → normal (triangleRaw x) ≡ trace (normal x)
triangleTrace (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
triangleTrace (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

triangleObservedZero : ∀ x → difference (triangleRaw x) ≡ (sspZero , sspZero)
triangleObservedZero (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
triangleObservedZero (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl

nonzeroTriangle : triangleRaw (ternary27Point sspPosOne sspZero sspZero) ≡
  ternary27Point sspPosOne sspPosOne sspPosOne
nonzeroTriangle = refl

-- Same observed zero and field trace zero, different retained constants.
constantZeroCollision : difference (ternary27Point sspPosOne sspPosOne sspPosOne) ≡ difference C.origin
constantZeroCollision = refl

constantTraceCollision : trace (normal (ternary27Point sspPosOne sspPosOne sspPosOne)) ≡ trace (normal C.origin)
constantTraceCollision = refl

constantDistinct : ternary27Point sspPosOne sspPosOne sspPosOne ≡ C.origin → ⊥
constantDistinct ()

-- The Galois action and the original Singer action are compatible,
-- not identical: F G = G³ F in polynomial coordinates.
frobeniusSinger : ∀ x → frobenius (timesAlpha x) ≡
  timesAlpha (timesAlpha (timesAlpha (frobenius x)))
frobeniusSinger (C.ternary27Point S.sspZero S.sspZero S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspZero S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspZero S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspPosOne S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspPosOne S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspPosOne S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspNegOne S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspNegOne S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspNegOne S.sspZero) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspZero S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspZero S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspZero S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspPosOne S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspPosOne S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspPosOne S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspNegOne S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspNegOne S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspNegOne S.sspPosOne) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspZero S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspZero S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspZero S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspPosOne S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspPosOne S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspPosOne S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspZero S.sspNegOne S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspPosOne S.sspNegOne S.sspNegOne) = refl
frobeniusSinger (C.ternary27Point S.sspNegOne S.sspNegOne S.sspNegOne) = refl
