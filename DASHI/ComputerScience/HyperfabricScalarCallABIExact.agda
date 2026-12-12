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

  writePrefix : ∀ {n k} → Vec A n → Vec A (n + k) → Vec A (n + k)
  writePrefix [] old = old
  writePrefix {suc n} {k} (x ∷ xs) (y ∷ old) =
    x ∷ writePrefix {n} {k} xs old

  clearPrefix : (n : Nat) → ∀ {k} → Vec A (n + k) → Vec A (n + k)
  clearPrefix zero old = old
  clearPrefix (suc n) {k} (x ∷ old) = z ∷ clearPrefix n {k} old

  readClear : (n : Nat) → ∀ {k} → Vec A (n + k) →
    Vec A n × Vec A (n + k)
  readClear zero old = [] , old
  readClear (suc n) {k} (x ∷ old) with readClear n {k} old
  ... | xs , cleared = (x ∷ xs) , (z ∷ cleared)

  readWritten : ∀ {n k} (xs : Vec A n) (old : Vec A (n + k)) →
    readClear n {k} (writePrefix {n} {k} xs old) ≡
      (xs , clearPrefix n {k} old)
  readWritten [] old = refl
  readWritten {suc n} {k} (x ∷ xs) (y ∷ old)
    rewrite readWritten {n} {k} xs old = refl

  clearZero : (n k : Nat) → clearPrefix n {k} (zeros (n + k)) ≡ zeros (n + k)
  clearZero zero k = refl
  clearZero (suc n) k rewrite clearZero n k = refl

  mailboxRestored : ∀ {n k} (xs : Vec A n) →
    readClear n {k} (writePrefix {n} {k} xs (zeros (n + k))) ≡ (xs , zeros (n + k))
  mailboxRestored {n} {k} xs =
    trans (readWritten {n} {k} xs (zeros (n + k)))
      (cong (λ v → xs , v) (clearZero n k))

  -- First argument travels through the native call register. Others are
  -- read in order before the first original callee body row is entered.
  entry : (n : Nat) → ∀ {k} → A → Vec A (n + k) →
    Vec A (suc n) × Vec A (n + k)
  entry n {k} a old with readClear n {k} old
  ... | xs , cleared = (a ∷ xs) , cleared

  entryExact : ∀ {n k} (a : A) (xs : Vec A n) →
    entry n {k} a (writePrefix {n} {k} xs (zeros (n + k))) ≡
    (a ∷ xs , zeros (n + k))
  entryExact {n} {k} a xs rewrite mailboxRestored {n} {k} xs = refl

  -- No-argument call discards the dummy first argument; the source
  -- return local starts uninitialized (zero is only its physical chart).
  zeroEntry : (k : Nat) → A → Vec A k → Vec A zero × Vec A k
  zeroEntry k dummy old = [] , old

  zeroEntryExact : (k : Nat) (dummy : A) →
    zeroEntry k dummy (zeros k) ≡ ([] , zeros k)
  zeroEntryExact k dummy = refl
