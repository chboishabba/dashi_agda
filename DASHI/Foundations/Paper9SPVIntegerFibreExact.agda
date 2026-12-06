module DASHI.Foundations.Paper9SPVIntegerFibreExact where

-- Source-written, kernel pending. Exact arithmetic boundary for the
-- dashiCORE-style Vulkan integer fibre; not a shader compiler theorem.
-- Classical radix carry / binary splitting; reuse existing portable
-- backend, source remainder and signed ordered merge owners.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.ComputerScience.RustPortableKernelSIMDSWARBackendSnowballExact as GPU
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as Split

target : GPU.PortableTarget
target = GPU.vulkanTarget

-- Componentwise common prime valuation and signed-projective residuals.
-- Structural subtraction never crosses zero.
record ValuationCut (a b : Nat) : Set where
  constructor cut
  field
    common left right : Nat
    leftReopens : a ≡ common + left
    rightReopens : b ≡ common + right
open ValuationCut public

cutAt : (a b : Nat) → ValuationCut a b
cutAt zero b = cut zero zero b refl refl
cutAt (suc a) zero = cut zero (suc a) zero refl refl
cutAt (suc a) (suc b) with cutAt a b
... | cut g l r le re = cut (suc g) l r (cong suc le) (cong suc re)

joinedP : ∀ a b rp →
  common (cutAt a b) + (left (cutAt a b) + rp) ≡ a + rp
joinedP a b rp =
  trans (solve 3 (λ g l p → g :+ (l :+ p) := (g :+ l) :+ p)
    refl (common (cutAt a b)) (left (cutAt a b)) rp)
    (cong (λ x → x + rp) (sym (leftReopens (cutAt a b))))

joinedQ : ∀ a b lq →
  common (cutAt a b) + (lq + right (cutAt a b)) ≡ lq + b
joinedQ a b lq =
  trans (solve 3 (λ g q r → g :+ (q :+ r) := q :+ (g :+ r))
    refl (common (cutAt a b)) lq (right (cutAt a b)))
    (cong (lq +_) (sym (rightReopens (cutAt a b))))

-- Use the existing quotient/remainder identity at radix 2^32.
basePred : Nat
basePred = 4294967295

radix : Nat
radix = suc basePred

wordDecompose : (x : Nat) →
  x ≡ C.rem x basePred + C.quot x basePred * radix
wordDecompose x = C.decompose x basePred

-- Three unsigned limbs; each shader add-with-carry is a witness of
-- its Euclidean decomposition. This weld is independent of ISA.
-- The third high limb is deliberately not reduced modulo radix.
carryTransport :
  (B lo mid hi pl ph lo' mid0 mid' c0 c1 c2 : Nat) →
  lo + pl ≡ lo' + c0 * B →
  mid + ph ≡ mid0 + c1 * B →
  mid0 + c0 ≡ mid' + c2 * B →
  (lo + B * mid + B * B * hi) + (pl + B * ph)
    ≡ lo' + B * mid' + B * B * (hi + c1 + c2)
carryTransport B lo mid hi pl ph lo' mid0 mid' c0 c1 c2 e0 e1 e2 =
  trans (solve 6 (λ b l m h p q →
    (l :+ b :* m :+ b :* b :* h) :+ (p :+ b :* q)
    := (l :+ p) :+ b :* (m :+ q) :+ b :* b :* h)
    refl B lo mid hi pl ph)
  (trans (cong (λ x → x + B * (mid + ph) + B * B * hi) e0)
  (trans (cong (λ x → lo' + c0 * B + B * x + B * B * hi) e1)
  (trans (solve 7 (λ b l c m d h unused →
    l :+ c :* b :+ b :* (m :+ d :* b) :+ b :* b :* h
    := l :+ b :* (m :+ c) :+ b :* b :* (h :+ d))
    refl B lo' c0 mid0 c1 hi zero)
  (trans (cong (λ x → lo' + B * x + B * B * (hi + c1)) e2)
    (solve 6 (λ b l m c h d →
      l :+ b :* (m :+ c :* b) :+ b :* b :* (h :+ d)
      := l :+ b :* m :+ b :* b :* (h :+ d :+ c))
      refl B lo' mid' c2 hi c1)))))

-- Ordered merge itself remains the original owner.
orderedAssociative : (l r c : Split.SplitNode) →
  Split.merge (Split.merge l r) c ≡ Split.merge l (Split.merge r c)
orderedAssociative = Split.mergeAssociative

-- Remaining backend welds: actual SPIR-V instruction interpretation,
-- input alignment/support/dispatch bounds, tile count < 257 and high
-- limb bound, all partials -> complete product, actual device receipt.
-- No arithmetic theorem is promoted to a physical cost claim.
