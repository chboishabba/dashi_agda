module DASHI.ArithmeticGeometry.ABCTrialecticPantsExact where

-- DASHI original owners: RelationalBranchCobordismGeometry,
-- Dialectic27ThreeColourPantsSeamExact, Dialectic27PantsNativeGridAdjacencyExact.
-- Classical addition and cubic graph edge-colouring; not a proof of abc.
open import Agda.Builtin.Bool using (true)
open import Data.Nat using (ℕ; _+_)
open import Data.Nat.Properties using (+-identityʳ)
open import Data.List using ([]; _∷_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)
import DASHI.Reasoning.RelationalBranchCobordismGeometry as Pants
import DASHI.Reasoning.Dialectic27ThreeColourPantsSeamExact as Paint
import DASHI.Combinatorics.Dialectic27PantsNativeGridAdjacencyExact as Grid
import DASHI.Physics.ShiftDiscreteWaveStep as Wave
import DASHI.Physics.ShiftPhaseTableInterference as Phase4

arithmeticChannel : ℕ → Pants.BranchChannel
arithmeticChannel n = Pants.branchChannel
  (Pants.boundaryInterface "arithmetic leg" "integer magnitude" "same chart"
    n Phase4.φ0 true [])
  (Wave.waveOfData n Phase4.φ0) "arithmetic basin" "explicit integer magnitude"

arithmeticPants : ℕ → ℕ → ℕ → Pants.OneToNBranching
arithmeticPants a b c = Pants.oneToNBranching "arithmetic junction"
  (arithmeticChannel c)
  (arithmeticChannel a ∷ arithmeticChannel b ∷ [])
  "additive capacity equation required"

additiveFaceToCapacity :
  (a b c : ℕ) → a + b ≡ c →
  Pants.CapacityConservative (arithmeticPants a b c)
additiveFaceToCapacity a b c h =
  Pants.capacityConservative (trans (cong (λ k → a + k) (+-identityʳ b)) h)

sameIntegerSeam : (n : ℕ) →
  Pants.InterfaceMatch (arithmeticChannel n) (arithmeticChannel n)
sameIntegerSeam n = Pants.interfaceMatch refl refl refl refl refl

-- A fixed red leg at each vertex of a three-cycle forces the cycle
-- edges to use only green and blue. Reuse the native distinct-paint
-- relation, but here it applies to incident graph EDGES.
triangleNoFixedRed :
  (x y z : Paint.Paint3) →
  Grid.DifferentPaint Paint.red x →
  Grid.DifferentPaint Paint.red y →
  Grid.DifferentPaint Paint.red z →
  Grid.DifferentPaint x y →
  Grid.DifferentPaint y z →
  Grid.DifferentPaint z x → ⊥
triangleNoFixedRed Paint.red y z () ry rz xy yz zx
triangleNoFixedRed Paint.green Paint.red z rx () rz xy yz zx
triangleNoFixedRed Paint.blue Paint.red z rx () rz xy yz zx
triangleNoFixedRed Paint.green Paint.green z rx ry rz () yz zx
triangleNoFixedRed Paint.blue Paint.blue z rx ry rz () yz zx
triangleNoFixedRed Paint.green Paint.blue Paint.red rx ry () xy yz zx
triangleNoFixedRed Paint.blue Paint.green Paint.red rx ry () xy yz zx
triangleNoFixedRed Paint.green Paint.blue Paint.green rx ry rz xy yz ()
triangleNoFixedRed Paint.green Paint.blue Paint.blue rx ry rz xy () zx
triangleNoFixedRed Paint.blue Paint.green Paint.green rx ry rz xy () zx
triangleNoFixedRed Paint.blue Paint.green Paint.blue rx ry rz xy yz ()
