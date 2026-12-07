module DASHI.ComputerScience.HyperfabricScalarCallABIExact where

-- Local ordered argument transport through the reserved ABI mailbox.
-- Classical calling conventions / finite product transport; DASHI weld
-- to the existing typed CFG. This is not a native generated-rule proof.
open import DASHI.Core.Prelude
open import Data.Vec.Base using (Vec; []; _∷_)

module ABI (A : Set) (z : A) where
  zeros : (n : Nat) → Vec A n
  zeros zero = []
  zeros (suc n) = z ∷ zeros n

  -- A call with n extra arguments overwrites only its reserved prefix.
  writePrefix : ∀ {n k} → Vec A n → Vec A (n + k) → Vec A (n + k)
  writePrefix [] old = old
  writePrefix (x ∷ xs) (y ∷ old) = x ∷ writePrefix xs old

  clearPrefix : (n : Nat) → ∀ {k} → Vec A (n + k) → Vec A (n + k)
  clearPrefix zero old = old
  clearPrefix (suc n) (x ∷ old) = z ∷ clearPrefix n old

  readClear : (n : Nat) → ∀ {k} → Vec A (n + k) →
    Vec A n × Vec A (n + k)
  readClear zero old = [] , old
  readClear (suc n) (x ∷ old) with readClear n old
  ... | xs , cleared = (x ∷ xs) , (z ∷ cleared)

  readWritten : ∀ {n k} (xs : Vec A n) (old : Vec A (n + k)) →
    readClear n (writePrefix xs old) ≡ (xs , clearPrefix n old)
  readWritten [] old = refl
  readWritten (x ∷ xs) (y ∷ old) rewrite readWritten xs old = refl

  clearZero : (n k : Nat) → clearPrefix n (zeros (n + k)) ≡ zeros (n + k)
  clearZero zero k = refl
  clearZero (suc n) k rewrite clearZero n k = refl

  mailboxRestored : ∀ {n k} (xs : Vec A n) →
    readClear n (writePrefix xs (zeros (n + k))) ≡ (xs , zeros (n + k))
  mailboxRestored {n} {k} xs =
    trans (readWritten xs (zeros (n + k)))
      (cong (λ v → xs , v) (clearZero n k))

  -- First argument travels through the native call register. Others are
  -- read in order, before the first original callee body row is entered.
  entry : (n : Nat) → ∀ {k} → A → Vec A (n + k) →
    Vec A (suc n) × Vec A (n + k)
  entry n a old with readClear n old
  ... | xs , cleared = (a ∷ xs) , cleared

  entryExact : ∀ {n k} (a : A) (xs : Vec A n) →
    entry n a (writePrefix xs (zeros (n + k))) ≡
    (a ∷ xs , zeros (n + k))
  entryExact {n} {k} a xs rewrite mailboxRestored {n} {k} xs = refl

  -- No-argument call discards the dummy first argument; the source
  -- return local starts uninitialized (zero is only its physical chart).
  zeroEntry : (k : Nat) → A → Vec A k → Vec A zero × Vec A k
  zeroEntry k dummy old = [] , old

  zeroEntryExact : (k : Nat) (dummy : A) →
    zeroEntry k dummy (zeros k) ≡ ([] , zeros k)
  zeroEntryExact k dummy = refl

  -- A recursive successor starts with the same empty mailbox; this is
  -- the local induction step, independent of continuation depth.
  twoEntries : ∀ {n m k l} (a b : A) (xs : Vec A n) (ys : Vec A m) →
    entry n a (writePrefix xs (zeros (n + k))) ≡
      (a ∷ xs , zeros (n + k)) ×
    entry m b (writePrefix ys (zeros (m + l))) ≡
      (b ∷ ys , zeros (m + l))
  twoEntries a b xs ys = entryExact a xs , entryExact b ys
