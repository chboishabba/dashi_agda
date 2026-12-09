module DASHI.Physics.BiFractal369BarycentricC3Exact where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
import DASHI.Core.ThreeChannelC3EquivarianceGateExact as C3
import DASHI.Reasoning.LocalFibreHyperfabricExact as Fibre
import DASHI.Topology.ClopenNDimFibreBoundary as NDim

-- Ideal barycentric site coordinates; common physical sites are identified
-- by equal coordinates, not by equal occurrence addresses.
data Child : Set where
  a b c : Child

cycle : Child → Child
cycle a = b
cycle b = c
cycle c = a

cycle³ : (x : Child) → cycle (cycle (cycle x)) ≡ x
cycle³ a = refl
cycle³ b = refl
cycle³ c = refl

childAction : C3.OrderThreeAction Child
childAction = record { rotate = cycle ; rotateCubed = cycle³ }

data Bary : Set where
  bary : Nat → Nat → Nat → Bary

rotateB : Bary → Bary
rotateB (bary x y z) = bary z x y

rotateB³ : (p : Bary) → rotateB (rotateB (rotateB p)) ≡ p
rotateB³ (bary x y z) = refl

siteAction : C3.OrderThreeAction Bary
siteAction = record { rotate = rotateB ; rotateCubed = rotateB³ }

shift : Child → Nat → Bary → Bary
shift a h (bary x y z) = bary (h + x) y z
shift b h (bary x y z) = bary x (h + y) z
shift c h (bary x y z) = bary x y (h + z)

shift-equivariant : (k : Child) (h : Nat) (p : Bary) →
  rotateB (shift k h p) ≡ shift (cycle k) h (rotateB p)
shift-equivariant a h (bary x y z) = refl
shift-equivariant b h (bary x y z) = refl
shift-equivariant c h (bary x y z) = refl

rotateAddress : List Child → List Child
rotateAddress [] = []
rotateAddress (k ∷ ks) = cycle k ∷ rotateAddress ks

rotateAddress³ : (ks : List Child) →
  rotateAddress (rotateAddress (rotateAddress ks)) ≡ ks
rotateAddress³ [] = refl
rotateAddress³ (k ∷ ks) rewrite cycle³ k | rotateAddress³ ks = refl

addressAction : C3.OrderThreeAction (List Child)
addressAction = record { rotate = rotateAddress ; rotateCubed = rotateAddress³ }

-- Least significant (smallest) cell displacement first.
embed : List Child → Nat → Bary → Bary
embed [] h p = p
embed (k ∷ ks) h p = shift k h (embed ks (h + h) p)

embed-equivariant : (ks : List Child) (h : Nat) (p : Bary) →
  rotateB (embed ks h p) ≡ embed (rotateAddress ks) h (rotateB p)
embed-equivariant [] h p = refl
embed-equivariant (k ∷ ks) h p
  rewrite shift-equivariant k h (embed ks (h + h) p)
        | embed-equivariant ks (h + h) p = refl

-- Concrete shared junction: two different child/leaf addresses.
shared-ab : (h : Nat) →
  shift a h (bary 0 h 0) ≡ shift b h (bary h 0 0)
shared-ab h rewrite plus-zero h = refl
  where
  plus-zero : (n : Nat) → n + 0 ≡ n
  plus-zero zero = refl
  plus-zero (suc n) rewrite plus-zero n = refl

-- Reuse the existing ternary-refinement owner, not an orbital-dimension claim.
threeChildren : NDim.immediateChildCount 1 ≡ 3
threeChildren = Fibre.oneDimTriadicChildren
