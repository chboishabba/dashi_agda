module DASHI.ComputerScience.HyperfabricActivationAddressExact where

-- CompCert block/offset memory injection and classical activation records
-- are prior art. DASHI weld: retain the owned-continuation geometry, and
-- distinguish a stack position from a generation-indexed owner identity.
-- This local lens does NOT establish Rust aliasing, loan issuance, frame
-- generation freshness or the concrete FRACTRAN stack macro.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Vec.Base using (Vec; []; _∷_)
import Data.Fin.Base as F
open import Relation.Nullary using (yes; no)
import DASHI.ComputerScience.HyperfabricOwnedContinuationExact as O

module Lens (W : Set) where
  get : ∀ {n} → F.Fin n → Vec W n → W
  get F.zero (x ∷ xs) = x
  get (F.suc i) (x ∷ xs) = get i xs

  put : ∀ {n} → F.Fin n → W → Vec W n → Vec W n
  put F.zero v (x ∷ xs) = v ∷ xs
  put (F.suc i) v (x ∷ xs) = x ∷ put i v xs

  getPut : ∀ {n} (i : F.Fin n) (v : W) (xs : Vec W n) →
    get i (put i v xs) ≡ v
  getPut F.zero v (x ∷ xs) = refl
  getPut (F.suc i) v (x ∷ xs) = getPut i v xs

  putGet : ∀ {n} (i : F.Fin n) (xs : Vec W n) →
    put i (get i xs) xs ≡ xs
  putGet F.zero (x ∷ xs) = refl
  putGet (F.suc i) (x ∷ xs) = cong (x ∷_) (putGet i xs)

  getOther : ∀ {n} (i j : F.Fin n) → (i ≡ j → ⊥) →
    (v : W) (xs : Vec W n) → get j (put i v xs) ≡ get j xs
  getOther F.zero F.zero apart v xs = ⊥-elim (apart refl)
  getOther F.zero (F.suc j) apart v (x ∷ xs) = refl
  getOther (F.suc i) F.zero apart v (x ∷ xs) = refl
  getOther (F.suc i) (F.suc j) apart v (x ∷ xs) =
    getOther i j (λ eq → apart (cong F.suc eq)) v xs

module Address (W : Set) (z : W) (r n : Nat) where
  module Owned = O.Owned W z
  module Cells = Lens W

  record Activation : Set where
    constructor activation
    field
      generation : Nat
      frame : Owned.Frame r n
  open Activation public

  module Frames = Lens Activation

  record Ref (depth : Nat) : Set where
    constructor ref
    field
      position : F.Fin depth
      ownerGeneration : Nat
      offset : F.Fin n
  open Ref public

  owner : ∀ {d} → Ref d → Vec Activation d → Activation
  owner p xs = Frames.get (position p) xs

  -- Structural address witness is the checked offset in the owned region.
  -- A source object extent and permission witness must additionally be
  -- supplied by the actual source-to-frame layout and loan relation.
  edit : Activation → F.Fin n → W → Activation
  edit (activation g (Owned.frame rs mem)) i v =
    activation g (Owned.frame rs (Cells.put i v mem))

  editGeneration : (a : Activation) (i : F.Fin n) (v : W) →
    generation (edit a i v) ≡ generation a
  editGeneration (activation g (Owned.frame rs mem)) i v = refl

  editRegisters : (a : Activation) (i : F.Fin n) (v : W) →
    Owned.savedRegisters (frame (edit a i v)) ≡ Owned.savedRegisters (frame a)
  editRegisters (activation g (Owned.frame rs mem)) i v = refl

  editRead : (a : Activation) (i : F.Fin n) (v : W) →
    Cells.get i (Owned.savedOwned (frame (edit a i v))) ≡ v
  editRead (activation g (Owned.frame rs mem)) i v = Cells.getPut i v mem

  editOther : (a : Activation) (i j : F.Fin n) →
    (i ≡ j → ⊥) → (v : W) →
    Cells.get j (Owned.savedOwned (frame (edit a i v))) ≡
    Cells.get j (Owned.savedOwned (frame a))
  editOther (activation g (Owned.frame rs mem)) i j apart v =
    Cells.getOther i j apart v mem

  replace : ∀ {d} → Ref d → W → Vec Activation d → Vec Activation d
  replace p v xs = Frames.put (position p) (edit (owner p xs) (offset p) v) xs

  read : ∀ {d} → Ref d → Vec Activation d → Maybe W
  read p xs with ownerGeneration p ≟ generation (owner p xs)
  ... | yes _ = just (Cells.get (offset p) (Owned.savedOwned (frame (owner p xs))))
  ... | no _ = nothing

  write : ∀ {d} → Ref d → W → Vec Activation d → Maybe (Vec Activation d)
  write p v xs with ownerGeneration p ≟ generation (owner p xs)
  ... | yes _ = just (replace p v xs)
  ... | no _ = nothing

  staleRead : ∀ {d} (p : Ref d) (xs : Vec Activation d) →
    (ownerGeneration p ≡ generation (owner p xs) → ⊥) → read p xs ≡ nothing
  staleRead p xs stale with ownerGeneration p ≟ generation (owner p xs)
  ... | yes eq = ⊥-elim (stale eq)
  ... | no _ = refl

  staleWrite : ∀ {d} (p : Ref d) (v : W) (xs : Vec Activation d) →
    (ownerGeneration p ≡ generation (owner p xs) → ⊥) → write p v xs ≡ nothing
  staleWrite p v xs stale with ownerGeneration p ≟ generation (owner p xs)
  ... | yes eq = ⊥-elim (stale eq)
  ... | no _ = refl

  ownerAfter : ∀ {d} (p : Ref d) (v : W) (xs : Vec Activation d) →
    owner p (replace p v xs) ≡ edit (owner p xs) (offset p) v
  ownerAfter p v xs = Frames.getPut (position p) (edit (owner p xs) (offset p) v) xs

  readAfter : ∀ {d} (p : Ref d) (v : W) (xs : Vec Activation d) →
    ownerGeneration p ≡ generation (owner p xs) →
    read p (replace p v xs) ≡ just v
  readAfter p v xs live with ownerGeneration p ≟ generation (owner p (replace p v xs))
  ... | no absent = ⊥-elim (absent (trans live (sym
      (trans (cong generation (ownerAfter p v xs)) (editGeneration (owner p xs) (offset p) v)))))
  ... | yes _ = cong just (trans (cong (λ a → Cells.get (offset p) (Owned.savedOwned (frame a)))
      (ownerAfter p v xs)) (editRead (owner p xs) (offset p) v))

  otherFrame : ∀ {d} (p : Ref d) (j : F.Fin d) →
    (position p ≡ j → ⊥) → (v : W) (xs : Vec Activation d) →
    Frames.get j (replace p v xs) ≡ Frames.get j xs
  otherFrame p j apart v xs =
    Frames.getOther (position p) j apart (edit (owner p xs) (offset p) v) xs


-- Fixed arrays occupy consecutive word slices of the existing owned
-- register chart. The source array index is the Fin n coordinate, not
-- a new address space or an implicit pointer into another activation.
module ArrayChart (W : Set) where
  module S = O.Split W

  flatten : ∀ {n w} → Vec (Vec W w) n → Vec W (n * w)
  flatten [] = []
  flatten (x ∷ xs) = S.append x (flatten xs)

  reopen : (n w : Nat) → Vec W (n * w) → Vec (Vec W w) n
  reopen zero w [] = []
  reopen (suc n) w cells with S.split w {n * w} cells
  ... | x , xs = x ∷ reopen n w xs

  reopenFlatten : ∀ {n w} (xs : Vec (Vec W w) n) →
    reopen n w (flatten xs) ≡ xs
  reopenFlatten [] = refl
  reopenFlatten (x ∷ xs)
    rewrite S.splitAppend x (flatten xs) | reopenFlatten xs = refl

  flattenReopen : (n w : Nat) (cells : Vec W (n * w)) →
    flatten (reopen n w cells) ≡ cells
  flattenReopen zero w [] = refl
  flattenReopen (suc n) w cells with S.split w {n * w} cells in eq
  ... | x , xs rewrite flattenReopen n w xs =
    trans (cong (λ p → S.append {w} {n * w} (proj₁ p) (proj₂ p)) (sym eq))
      (S.appendSplit w {n * w} cells)

  module Element (w : Nat) where
    module L = Lens (Vec W w)

    read : ∀ {n} → F.Fin n → Vec W (n * w) → Vec W w
    read {n} i cells = L.get i (reopen n w cells)

    write : ∀ {n} → F.Fin n → Vec W w → Vec W (n * w) → Vec W (n * w)
    write {n} i v cells = flatten (L.put i v (reopen n w cells))

    readWritten : ∀ {n} (i : F.Fin n) (v : Vec W w)
      (cells : Vec W (n * w)) → read i (write i v cells) ≡ v
    readWritten {n} i v cells
      rewrite reopenFlatten (L.put i v (reopen n w cells)) =
        L.getPut i v (reopen n w cells)

    otherElement : ∀ {n} (i j : F.Fin n) → (i ≡ j → ⊥) →
      (v : Vec W w) (cells : Vec W (n * w)) →
      read j (write i v cells) ≡ read j cells
    otherElement {n} i j apart v cells
      rewrite reopenFlatten (L.put i v (reopen n w cells)) =
        L.getOther i j apart v (reopen n w cells)
