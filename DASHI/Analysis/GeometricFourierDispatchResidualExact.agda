module DASHI.Analysis.GeometricFourierDispatchResidualExact where

-- Johl Brown / DASHI. Concrete integer Fourier consumer of the PolySign
-- quotient/phase-history crosswalk (portfolio #1567). The Fourier packed
-- algebra and address owners already contain the integer chart and sum law;
-- do not introduce a second representation or import an unmerged branch.
-- Algebraic proof source, not a compiler or physical synchronization proof.
open import DASHI.Core.Prelude using (List; []; _∷_; _≡_; refl; cong; trans; sym)
open import Data.Integer using (ℤ; _+_)
import DASHI.Analysis.GeometricFourierPackedAlgebraExact as A
import DASHI.Analysis.GeometricFourierShaderAddressExact as Address
import DASHI.Analysis.GeometricFourierCoarseFineMaskExact as F

act : A.Phase → A.Pair → A.Pair
act A.p0 x = x
act A.p1 x = A.rotate x
act A.p2 x = A.rotate2 x

third : ∀ x → A.rotate (A.rotate (A.rotate x)) ≡ x
third x = trans (cong A.rotate (A.rotateTwice x)) (A.rotateThird x)

secondFirst : ∀ x → A.rotate2 (A.rotate x) ≡ x
secondFirst x = trans (sym (A.rotateTwice (A.rotate x))) (third x)

secondSecond : ∀ x → A.rotate2 (A.rotate2 x) ≡ A.rotate x
secondSecond x =
  trans (sym (A.rotateTwice (A.rotate2 x)))
        (cong A.rotate (A.rotateThird x))

actionCompose : ∀ p q x → act p (act q x) ≡ act (A.addPhase p q) x
actionCompose A.p0 q x = refl
actionCompose A.p1 A.p0 x = refl
actionCompose A.p1 A.p1 x = A.rotateTwice x
actionCompose A.p1 A.p2 x = A.rotateThird x
actionCompose A.p2 A.p0 x = refl
actionCompose A.p2 A.p1 x = secondFirst x
actionCompose A.p2 A.p2 x = secondSecond x

-- Finite ordered histories; no terminal infinite parity or convergence claim.
charge : List A.Phase → A.Phase
charge [] = A.p0
charge (p ∷ ps) = A.addPhase p (charge ps)

run : List A.Phase → A.Pair → A.Pair
run [] x = x
run (p ∷ ps) x = act p (run ps x)

runCharge : ∀ ps x → run ps x ≡ act (charge ps) x
runCharge [] x = refl
runCharge (p ∷ ps) x =
  trans (cong (act p) (runCharge ps x)) (actionCompose p (charge ps) x)

chargeAppend : ∀ ps qs → charge (A.append ps qs) ≡ A.addPhase (charge ps) (charge qs)
chargeAppend [] qs = refl
chargeAppend (p ∷ ps) qs rewrite chargeAppend ps qs =
  sym (A.phaseAssoc p (charge ps) (charge qs))

fuseHistory : ∀ ps qs x → run ps (run qs x) ≡ run (A.append ps qs) x
fuseHistory ps qs x =
  trans (runCharge ps (run qs x))
    (trans (cong (act (charge ps)) (runCharge qs x))
      (trans (actionCompose (charge ps) (charge qs) x)
        (trans (cong (λ p → act p x) (sym (chargeAppend ps qs)))
               (sym (runCharge (A.append ps qs) x)))))

-- Ordered disjoint leaf certificate for reduction trees. The concrete
-- shader strided ownership theorem is the Euclidean address receipt;
-- a tree on arbitrary duplicate leaves is NOT by itself a partition proof.
data Tree : Set where
  leaf : ℤ → Tree
  join : Tree → Tree → Tree

leaves : Tree → List ℤ
leaves (leaf x) = x ∷ []
leaves (join l r) = Address.append (leaves l) (leaves r)

-- Using singleton sum avoids introducing a duplicate integer identity lemma.
reduce : Tree → ℤ
reduce (leaf x) = F.sum (x ∷ [])
reduce (join l r) = reduce l + reduce r

reduceLeaves : ∀ t → reduce t ≡ F.sum (leaves t)
reduceLeaves (leaf x) = refl
reduceLeaves (join l r) rewrite reduceLeaves l | reduceLeaves r =
  sym (Address.Sum.sumAppend (leaves l) (leaves r))
