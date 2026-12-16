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
open import Relation.Nullary using (Dec; yes; no)
import DASHI.ComputerScience.HyperfabricOwnedContinuationExact as O
import DASHI.ComputerScience.HyperfabricMemoryLoanJoinExact as Loans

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

  -- Concrete finite lane chart, shared by arbitrary register/memory
  -- positions and the generated drain's one source/two product lanes.
  -- Updating a lane twice is a replacement; distinct lane updates commute.
  putPut : ∀ {n} (i : F.Fin n) (a b : W) (xs : Vec W n) →
    put i b (put i a xs) ≡ put i b xs
  putPut F.zero a b (x ∷ xs) = refl
  putPut (F.suc i) a b (x ∷ xs) = cong (x ∷_) (putPut i a b xs)

  putCommute : ∀ {n} (i j : F.Fin n) → (i ≡ j → ⊥) →
    (a b : W) (xs : Vec W n) →
    put j b (put i a xs) ≡ put i a (put j b xs)
  putCommute F.zero F.zero apart a b xs = ⊥-elim (apart refl)
  putCommute F.zero (F.suc j) apart a b (x ∷ xs) = refl
  putCommute (F.suc i) F.zero apart a b (x ∷ xs) = refl
  putCommute (F.suc i) (F.suc j) apart a b (x ∷ xs) =
    cong (x ∷_) (putCommute i j (λ eq → apart (cong F.suc eq)) a b xs)

  module Three {n : Nat} (src outA outB : F.Fin n)
    (sa : src ≡ outA → ⊥) (sb : src ≡ outB → ⊥)
    (ab : outA ≡ outB → ⊥) where

    embed : Vec W n → W → W → W → Vec W n
    embed xs x y z = put outB z (put outA y (put src x xs))

    sourceExact : (xs : Vec W n) (x y z : W) →
      get src (embed xs x y z) ≡ x
    sourceExact xs x y z =
      trans (getOther outB src (λ eq → sb (sym eq)) z (put outA y (put src x xs)))
        (trans (getOther outA src (λ eq → sa (sym eq)) y (put src x xs))
          (getPut src x xs))

    firstExact : (xs : Vec W n) (x y z : W) →
      get outA (embed xs x y z) ≡ y
    firstExact xs x y z =
      trans (getOther outB outA (λ eq → ab (sym eq)) z (put outA y (put src x xs)))
        (getPut outA y (put src x xs))

    secondExact : (xs : Vec W n) (x y z : W) →
      get outB (embed xs x y z) ≡ z
    secondExact xs x y z = getPut outB z (put outA y (put src x xs))

    untouched : (xs : Vec W n) (x y z : W) (i : F.Fin n) →
      (src ≡ i → ⊥) → (outA ≡ i → ⊥) → (outB ≡ i → ⊥) →
      get i (embed xs x y z) ≡ get i xs
    untouched xs x y z i a b c =
      trans (getOther outB i c z (put outA y (put src x xs)))
        (trans (getOther outA i b y (put src x xs)) (getOther src i a x xs))

    -- Sequential delta application uses the concrete lane lens. These
    -- equalities allow a local chart to be rewritten after each update.
    updateSource : (xs : Vec W n) (x y z x' : W) →
      put src x' (embed xs x y z) ≡ embed xs x' y z
    updateSource xs x y z x' =
      trans (sym (putCommute src outB sb x' z (put outA y (put src x xs))))
        (cong (put outB z)
          (trans (sym (putCommute src outA sa x' y (put src x xs)))
            (cong (put outA y) (putPut src x x' xs))))

    updateFirst : (xs : Vec W n) (x y z y' : W) →
      put outA y' (embed xs x y z) ≡ embed xs x y' z
    updateFirst xs x y z y' =
      trans (sym (putCommute outA outB ab y' z (put outA y (put src x xs))))
        (cong (put outB z) (putPut outA y y' (put src x xs)))

    updateSecond : (xs : Vec W n) (x y z z' : W) →
      put outB z' (embed xs x y z) ≡ embed xs x y z'
    updateSecond xs x y z z' = putPut outB z z' (put outA y (put src x xs))

    updateAll : (xs : Vec W n) (x y z x' y' z' : W) →
      put outB z' (put outA y' (put src x' (embed xs x y z))) ≡
      embed xs x' y' z'
    updateAll xs x y z x' y' z'
      rewrite updateSource xs x y z x' | updateFirst xs x' y z y' =
        updateSecond xs x' y' z z'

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

  -- Identity lookup is independent of the current relative depth.
  -- A positive result carries the exact owner equality; a negative
  -- result excludes every coordinate, rather than just a chosen slot.
  record Located {d : Nat} (g : Nat) (xs : Vec Activation d) : Set where
    constructor located
    field
      slot : F.Fin d
      identity : g ≡ generation (Frames.get slot xs)
  open Located public

  locate : ∀ {d} (g : Nat) (xs : Vec Activation d) → Dec (Located g xs)
  locate g [] = no (λ { (located () _) })
  locate g (x ∷ xs) with g ≟ generation x
  ... | yes eq = yes (located F.zero eq)
  ... | no apart with locate g xs
  ...   | yes (located i eq) = yes (located (F.suc i) eq)
  ...   | no absent = no λ
    { (located F.zero eq) → apart eq
    ; (located (F.suc i) eq) → absent (located i eq)
    }

  locatedRef : ∀ {d g} {xs : Vec Activation d} →
    Located g xs → F.Fin n → Ref d
  locatedRef {g = g} a i = ref (slot a) g i

  locatedOwner : ∀ {d g} {xs : Vec Activation d}
    (a : Located g xs) (i : F.Fin n) →
    ownerGeneration (locatedRef a i) ≡ generation (owner (locatedRef a i) xs)
  locatedOwner a i = identity a

  reopenUnderPush : ∀ {d g} {xs : Vec Activation d} (x : Activation) →
    Located g xs → Located g (x ∷ xs)
  reopenUnderPush x (located i eq) = located (F.suc i) eq

  reopenUnderPop : ∀ {d g} {xs : Vec Activation d} (x : Activation) →
    (a : Located g (x ∷ xs)) → (g ≡ generation x → ⊥) → Located g xs
  reopenUnderPop x (located F.zero eq) apart = ⊥-elim (apart eq)
  reopenUnderPop x (located (F.suc i) eq) apart = located i eq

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


  -- A monotonically issued natural generation is separate from relative
  -- stack position. No wrap or generation recycling is admitted.
  stepBound : (n : Nat) → n ≤ suc n
  stepBound zero = z≤n
  stepBound (suc n) = s≤s (stepBound n)

  oldNotIssued : ∀ {old next} → old < next → old ≡ next → ⊥
  oldNotIssued {old} {next} older eq =
    <⇒≱ older (subst (λ x → next ≤ x) (sym eq) ≤-refl)

  record EpochStack : Set where
    constructor epochStack
    field
      depth : Nat
      frames : Vec Activation depth
      nextGeneration : Nat
      liveBelow : (i : F.Fin depth) →
        generation (Frames.get i frames) < nextGeneration
  open EpochStack public

  emptyEpoch : EpochStack
  emptyEpoch = epochStack zero [] zero (λ ())

  pushFresh : EpochStack → Owned.Frame r n → EpochStack
  pushFresh (epochStack d xs next below) f =
    epochStack (suc d) (activation next f ∷ xs) (suc next) proof
    where
    proof : (i : F.Fin (suc d)) →
      generation (Frames.get i (activation next f ∷ xs)) < suc next
    proof F.zero = s≤s ≤-refl
    proof (F.suc i) = ≤-trans (below i) (stepBound next)

  retireTop : EpochStack → Maybe EpochStack
  retireTop (epochStack zero [] next below) = nothing
  retireTop (epochStack (suc d) (x ∷ xs) next below) =
    just (epochStack d xs next (λ i → below (F.suc i)))

  issueClock : (s : EpochStack) (f : Owned.Frame r n) →
    nextGeneration (pushFresh s f) ≡ suc (nextGeneration s)
  issueClock (epochStack d xs next below) f = refl

  freshApart : (s : EpochStack) (i : F.Fin (depth s)) →
    generation (Frames.get i (frames s)) ≡ nextGeneration s → ⊥
  freshApart s i = oldNotIssued (liveBelow s i)

  -- A reference to any earlier issued generation cannot authorize an edit
  -- of the freshly allocated top slot, even when its offset is identical.
  staleFreshTop : (s : EpochStack) (f : Owned.Frame r n)
    (p : Ref (suc (depth s))) (v : W) →
    position p ≡ F.zero →
    ownerGeneration p < nextGeneration s →
    write p v (frames (pushFresh s f)) ≡ nothing
  staleFreshTop (epochStack d xs next below) f (ref F.zero g i) v refl older =
    staleWrite (ref F.zero g i) v (activation next f ∷ xs) (oldNotIssued older)
  staleFreshTop (epochStack d xs next below) f (ref (F.suc j) g i) v () older

  -- Reuse the existing conservative may/must path envelope. The caller
  -- must construct the write key and complete conflicting-loan key (or
  -- aggregate) from the original typed place/loan relation. This is not
  -- an issuance theorem or an assertion of full Rust borrow semantics.
  module LoanWrite (K : Set) where
    module L = Loans.Facts K

    checkedWrite : ∀ {d} → L.Envelope → K → K → Ref d → W →
      Vec Activation d → Maybe (Vec Activation d)
    checkedWrite e permit conflict p v xs with L.must e permit | L.may e conflict
    ... | true | false = write p v xs
    ... | _ | _ = nothing

    permittedExact : ∀ {d} (e : L.Envelope) (permit conflict : K)
      (p : Ref d) (v : W) (xs : Vec Activation d) →
      L.must e permit ≡ true → L.may e conflict ≡ false →
      checkedWrite e permit conflict p v xs ≡ write p v xs
    permittedExact e permit conflict p v xs yesPermit noConflict
      rewrite yesPermit | noConflict = refl

    pathPermit : ∀ {e actual} → L.Covers e actual →
      (permit : K) → L.must e permit ≡ true → actual permit ≡ true
    pathPermit = L.present

    pathNoConflict : ∀ {e actual} → L.Covers e actual →
      (conflict : K) → L.may e conflict ≡ false → actual conflict ≡ true → ⊥
    pathNoConflict = L.absent


    -- The permission key itself supplies owner, holder and typed cell
    -- identity. Do not let a caller choose an unrelated address after
    -- checking a permission. The source loan relation must still
    -- establish these projections and the complete conflict aggregate.
    module LocatedPermission (ownerOf holderOf : K → Nat) (offsetOf : K → F.Fin n) where
      checkedLocatedWrite : ∀ {d} → L.Envelope → K → K → Nat → W →
        Vec Activation d → Maybe (Vec Activation d)
      checkedLocatedWrite e permit conflict current v xs
        with holderOf permit ≟ current
      ... | no _ = nothing
      ... | yes _ with locate (ownerOf permit) xs
      ...   | no _ = nothing
      ...   | yes a = checkedWrite e permit conflict (locatedRef a (offsetOf permit)) v xs

      wrongHolder : ∀ {d} (e : L.Envelope) (permit conflict : K)
        (current : Nat) (v : W) (xs : Vec Activation d) →
        (holderOf permit ≡ current → ⊥) →
        checkedLocatedWrite e permit conflict current v xs ≡ nothing
      wrongHolder e permit conflict current v xs apart with holderOf permit ≟ current
      ... | yes eq = ⊥-elim (apart eq)
      ... | no _ = refl

      retiredOwner : ∀ {d} (e : L.Envelope) (permit conflict : K)
        (current : Nat) (v : W) (xs : Vec Activation d) →
        (Located (ownerOf permit) xs → ⊥) →
        checkedLocatedWrite e permit conflict current v xs ≡ nothing
      retiredOwner e permit conflict current v xs absent with holderOf permit ≟ current
      ... | no _ = refl
      ... | yes _ with locate (ownerOf permit) xs
      ...   | yes a = ⊥-elim (absent a)
      ...   | no _ = refl

      liveWrite : ∀ {d} (e : L.Envelope) (permit conflict : K)
        (current : Nat) (v : W) (xs : Vec Activation d)
        (a : Located (ownerOf permit) xs) →
        holderOf permit ≡ current → locate (ownerOf permit) xs ≡ yes a →
        L.must e permit ≡ true → L.may e conflict ≡ false →
        checkedLocatedWrite e permit conflict current v xs ≡
          just (replace (locatedRef a (offsetOf permit)) v xs)
      liveWrite e permit conflict current v xs a holder found allowed clear
        with holderOf permit ≟ current
      ... | no apart = ⊥-elim (apart holder)
      ... | yes _ rewrite found | permittedExact e permit conflict
        (locatedRef a (offsetOf permit)) v xs allowed clear
        with ownerOf permit ≟ generation (owner (locatedRef a (offsetOf permit)) xs)
      ...   | yes _ = refl
      ...   | no apart = ⊥-elim (apart (locatedOwner a (offsetOf permit)))

    -- Retire every key involving the retiring activation, whether as
    -- object owner or loan holder. The actual typed key constructors
    -- must supply both projections; unrelated keys are not guessed.
    module Retirement (ownerOf holderOf : K → Nat) where
      matches : Nat → Nat → Bool
      matches g h with g ≟ h
      ... | yes _ = true
      ... | no _ = false

      matchesSame : (g : Nat) → matches g g ≡ true
      matchesSame g with g ≟ g
      ... | yes _ = refl
      ... | no neq = ⊥-elim (neq refl)

      mask : Nat → L.Mask
      mask g k = Loans.or (matches g (ownerOf k)) (matches g (holderOf k))

      ownerKilled : (g : Nat) (k : K) → ownerOf k ≡ g → mask g k ≡ true
      ownerKilled g k eq = Loans.orLeft
        {matches g (ownerOf k)} {matches g (holderOf k)}
        (trans (cong (matches g) eq) (matchesSame g))

      holderKilled : (g : Nat) (k : K) → holderOf k ≡ g → mask g k ≡ true
      holderKilled g k eq = Loans.orRight
        {matches g (ownerOf k)} {matches g (holderOf k)}
        (trans (cong (matches g) eq) (matchesSame g))

      retireSound : ∀ {e actual} (g : Nat) → L.Covers e actual →
        L.Covers (L.remove (mask g) e) (L.keep (mask g) actual)
      retireSound g = L.removeSound (mask g)

      killedAbsent : (g : Nat) (k : K) (actual : L.Mask) →
        mask g k ≡ true → L.keep (mask g) actual k ≡ false
      killedAbsent g k actual killed rewrite killed = refl

      killedMayAbsent : (g : Nat) (k : K) (e : L.Envelope) →
        mask g k ≡ true → L.may (L.remove (mask g) e) k ≡ false
      killedMayAbsent g k e killed rewrite killed = refl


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
