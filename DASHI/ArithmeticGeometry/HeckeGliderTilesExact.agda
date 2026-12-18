module DASHI.ArithmeticGeometry.HeckeGliderTilesExact where

-- DASHI extension of 9e1c1dfc, supplied 6/12/36/72 diagram.
-- Miyake, Modular Forms, DOI 10.1007/3-540-29593-3.
-- Ogg, Automorphismes de courbes modulaires, MR 417184.
-- Existing Delta and Fricke data remain with the owners imported below.
-- See Docs/proofs/HeckeGliderTiles.md. Finite coefficient identities only.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (ℤ; +_; -[1+_])
  renaming (_+_ to _+ℤ_; _-_ to _-ℤ_; _*_ to _*ℤ_)
import DASHI.Moonshine.RamanujanTauHecke23Exact as T
import DASHI.Moonshine.PrimeFrickeGenusControlExact as Fr
import DASHI.Moonshine.OggPrimeControlMatrixExact as M
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.ArithmeticGeometry.GliderConsumerExact as C

tau4 tau8 tau18 tau36 tau72 : ℤ
tau4 = T.tau2 *ℤ T.tau2 -ℤ T.pow2Eleven
tau8 = T.tau2 *ℤ tau4 -ℤ T.pow2Eleven *ℤ T.tau2
tau18 = T.tau2 *ℤ T.tau9
tau36 = tau4 *ℤ T.tau9
tau72 = tau8 *ℤ T.tau9

at36 : tau36 ≡ + 167282496
at36 = refl

at72 : tau72 ≡ -[1+ 9600560639 ]
at72 = refl

corrected : T.tau2 *ℤ tau36 ≡ tau72 +ℤ T.pow2Eleven *ℤ tau18
corrected = refl

fricke71 : Fr.genusX0Plus (Fr.frickeRow M.prime71) ≡ 0
fricke71 = refl

-- Two representatives already refute sufficiency of the product.
-- Python checks all twelve ordered pairs and sharp four-way multiplicity.
data Pair72 : Set where
  eightNine twoThirtySix threeTwentyFour sixTwelve : Pair72

index : Pair72 → Nat
index _ = 72

data Overlap : Set where
  one two three six : Overlap

overlap : Pair72 → Overlap
overlap eightNine = one
overlap twoThirtySix = two
overlap threeTwentyFour = three
overlap sixTwelve = six

answer : Pair72 → ℤ
answer eightNine = tau8 *ℤ T.tau9
answer twoThirtySix = T.tau2 *ℤ tau36
answer threeTwentyFour = T.tau3 *ℤ (tau8 *ℤ T.tau3)
answer sixTwelve = T.tau6 *ℤ T.tau12

-- Opposite signs give a constructor clash without comparing large naturals.
collision : D.ConsumerNonDescentWitness index answer
collision = D.consumerNonDescentWitness eightNine threeTwentyFour refl (λ ())

blocked : D.FactorsThrough index answer → ⊥
blocked = D.nonDescentWitnessBlocksFactorization collision

interpret : Nat × Overlap → ℤ
interpret (_ , one) = tau72
interpret (_ , two) = tau72 +ℤ T.pow2Eleven *ℤ tau18
interpret (_ , three) = tau72 +ℤ T.pow3Eleven *ℤ tau8
interpret (_ , six) = tau72 +ℤ T.pow2Eleven *ℤ tau18
  +ℤ T.pow3Eleven *ℤ tau8 +ℤ (T.pow2Eleven *ℤ T.pow3Eleven) *ℤ T.tau2

agrees : (x : Pair72) → answer x ≡ interpret (index x , overlap x)
agrees eightNine = refl
agrees twoThirtySix = corrected
agrees threeTwentyFour = refl
agrees sixTwelve = refl

repair : D.FactorsThrough (O.pairObserver index overlap) answer
repair = F.factorizedRefinement interpret agrees

module Repaired = C.Weld (O.pairObserver index overlap) answer repair
