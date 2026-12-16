module DASHI.ArithmeticGeometry.CyclotomicPantsBranchExact where

-- Reuse the actual 369 resolution and the original ternary pants paths.
-- Slot3 has arithmetic digit zero here; the slot name is not its value.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec using (Vec) renaming ([] to vnil; _∷_ to _vcons_)
open import DASHI.Foundations.Base369BinaryTernaryRefinement using
  (Resolution23; resolution23; sectorCount; pow; ternaryRefine)
open import DASHI.Topology.TernaryPantsFrontierExact using (PantsPath; appendSlot)
open import DASHI.Topology.TernaryCylinderPantsGeometryExact using
  (BranchSlot; slot3; slot6; slot9)

cyclotomicResolution : Nat → Resolution23
cyclotomicResolution n = resolution23 1 n

cyclotomicDimension : (n : Nat) →
  sectorCount (cyclotomicResolution n) ≡ 2 * pow 3 n
cyclotomicDimension n = refl

resolution-refines : (n : Nat) →
  ternaryRefine (cyclotomicResolution n) ≡ cyclotomicResolution (suc n)
resolution-refines n = refl

slotValue : BranchSlot → Nat
slotValue slot3 = 0
slotValue slot6 = 1
slotValue slot9 = 2

orientation : Bool → Nat
orientation false = 0
orientation true = 1

indexFrom : ∀ {n} → Nat → PantsPath n → Nat
indexFrom a vnil = a
indexFrom a (d vcons ds) = indexFrom (3 * a + slotValue d) ds

index : ∀ {n} → Bool → PantsPath n → Nat
index b p = indexFrom (orientation b) p

index-append : ∀ {n} (a : Nat) (p : PantsPath n) (s : BranchSlot) →
  indexFrom a (appendSlot p s) ≡ 3 * indexFrom a p + slotValue s
index-append a vnil s = refl
index-append a (d vcons ds) s = index-append (3 * a + slotValue d) ds s

-- Append the zero slot for the arithmetic monomial embedding t^j -> T^(3j).
zeroRefine : ∀ {n} → PantsPath n → PantsPath (suc n)
zeroRefine p = appendSlot p slot3

frobenius-address : ∀ {n} (b : Bool) (p : PantsPath n) →
  index b (zeroRefine p) ≡ 3 * index b p + 0
frobenius-address b p = index-append (orientation b) p slot3

parent : ∀ {n} → PantsPath (suc n) → PantsPath n
parent {zero} (d vcons vnil) = vnil
parent {suc n} (d vcons ds) = d vcons parent ds

last : ∀ {n} → PantsPath (suc n) → BranchSlot
last {zero} (d vcons vnil) = d
last {suc n} (d vcons ds) = last ds

parent-append : ∀ {n} (p : PantsPath n) (s : BranchSlot) →
  parent (appendSlot p s) ≡ p
parent-append vnil s = refl
parent-append (d vcons ds) s rewrite parent-append ds s = refl

last-append : ∀ {n} (p : PantsPath n) (s : BranchSlot) →
  last (appendSlot p s) ≡ s
last-append vnil s = refl
last-append (d vcons ds) s rewrite last-append ds s = refl

rebuild : ∀ {n} (p : PantsPath (suc n)) →
  appendSlot (parent p) (last p) ≡ p
rebuild {zero} (d vcons vnil) = refl
rebuild {suc n} (d vcons ds) rewrite rebuild ds = refl

-- Exact address-level decoder: slot3 is retained, slots6 and9 are residual.
-- No claim of an equivariant linear retraction of the truncated ring.
retained : BranchSlot → Bool
retained slot3 = true
retained slot6 = false
retained slot9 = false
