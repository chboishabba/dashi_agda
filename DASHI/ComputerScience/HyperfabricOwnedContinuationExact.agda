module DASHI.ComputerScience.HyperfabricOwnedContinuationExact where

-- Frame-local memory and shared suffix are distinct carriers.
-- Reuse ordered ABI prefix transport and dense finite frame ranking.
-- Classical stack/activation records; DASHI/FRACDASH valuation weld.
-- No claim of concrete generated-rule, Rust NLL or kernel acceptance.
open import DASHI.Core.Prelude
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Fin.Base using (Fin)
import DASHI.ComputerScience.HyperfabricScalarCallABIExact as A
import DASHI.ComputerScience.HyperfabricDenseContinuationRankExact as R

module Split (W : Set) where
  append : ∀ {n k} → Vec W n → Vec W k → Vec W (n + k)
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  split : (n : Nat) → ∀ {k} → Vec W (n + k) → Vec W n × Vec W k
  split zero xs = [] , xs
  split (suc n) {k} (x ∷ xs) with split n {k} xs
  ... | a , b = (x ∷ a) , b

  splitAppend : ∀ {n k} (xs : Vec W n) (ys : Vec W k) →
    split n {k} (append xs ys) ≡ (xs , ys)
  splitAppend [] ys = refl
  splitAppend (x ∷ xs) ys rewrite splitAppend xs ys = refl

  appendSplit : (n : Nat) → ∀ {k} (xs : Vec W (n + k)) →
    append {n} {k} (proj₁ (split n {k} xs)) (proj₂ (split n {k} xs)) ≡ xs
  appendSplit zero xs = refl
  appendSplit (suc n) {k} (x ∷ xs) with split n {k} xs in eq
  ... | a , b = cong (x ∷_) (trans (sym (cong (λ p → append {n} {k} (proj₁ p) (proj₂ p)) eq))
                                  (appendSplit n {k} xs))

module Owned (W : Set) (z : W) where
  module S = Split W
  module ABI = A.ABI W z

  record Active (r n k : Nat) : Set where
    constructor active
    field
      registers : Vec W r
      owned : Vec W n
      shared : Vec W k
  open Active public

  record Frame (r n : Nat) : Set where
    constructor frame
    field
      savedRegisters : Vec W r
      savedOwned : Vec W n
  open Frame public

  capture : ∀ {r n k} → Active r n k → Frame r n
  capture s = frame (registers s) (owned s)

  enter : ∀ {r n k} → Vec W r → Active r n k → Active r n k
  enter {n = n} args s = active args (ABI.zeros n) (shared s)

  restore : ∀ {r n k} → (Vec W r → Vec W r) →
    Frame r n → Active r n k → Active r n k
  restore result f callee =
    active (result (savedRegisters f)) (savedOwned f) (shared callee)

  enterOwnedEmpty : ∀ {r n k} (args : Vec W r) (s : Active r n k) →
    owned (enter args s) ≡ ABI.zeros n
  enterOwnedEmpty args s = refl

  enterShared : ∀ {r n k} (args : Vec W r) (s : Active r n k) →
    shared (enter args s) ≡ shared s
  enterShared args s = refl

  -- Arbitrary callee updates cannot alter the independently retained
  -- caller region. Result insertion/phi is an explicit register action.
  restoreExact : ∀ {r n k} (result : Vec W r → Vec W r)
    (caller callee : Active r n k) →
    restore result (capture caller) callee ≡
      active (result (registers caller)) (owned caller) (shared callee)
  restoreExact result caller callee = refl

  roundTrip : ∀ {r n k} (args : Vec W r) (s : Active r n k) →
    restore (λ x → x) (capture s) (enter args s) ≡ s
  roundTrip args (active rs mem shared) = refl

  -- Relate the separated object chart to the actual contiguous native
  -- owned prefix and shared suffix, using the existing ABI operations.
  captureClear : ∀ {n k} (mem : Vec W n) (tail : Vec W k) →
    ABI.readClear n {k} (S.append mem tail) ≡
      (mem , S.append (ABI.zeros n) tail)
  captureClear [] tail = refl
  captureClear (x ∷ xs) tail rewrite captureClear xs tail = refl

  restorePrefix : ∀ {n k} (saved current : Vec W n) (tail : Vec W k) →
    ABI.writePrefix {n} {k} saved (S.append current tail) ≡ S.append saved tail
  restorePrefix [] [] tail = refl
  restorePrefix (x ∷ xs) (y ∷ ys) tail rewrite restorePrefix xs ys tail = refl

  -- The result mailbox is a disjoint suffix of the argument mailbox.
  -- These are the actual prefix writes/reads used by the wide ABI, not
  -- an inverse supplied as an extra assumption.
  publishResult : ∀ {a n k} → Vec W n → Vec W (a + (n + k)) →
    Vec W (a + (n + k))
  publishResult {a} {n} {k} result shared with S.split a {n + k} shared
  ... | args , rest = S.append args (ABI.writePrefix {n} {k} result rest)

  receiveResult : (a n : Nat) → ∀ {k} → Vec W (a + (n + k)) →
    Vec W n × Vec W (a + (n + k))
  receiveResult a n {k} shared with S.split a {n + k} shared
  ... | args , rest with ABI.readClear n {k} rest
  ...   | result , cleared = result , S.append args cleared

  resultMailboxExact : ∀ {a n k} (args : Vec W a) (result : Vec W n)
    (tail : Vec W k) →
    receiveResult a n {k}
      (publishResult {a} {n} {k} result (S.append args (S.append (ABI.zeros n) tail)))
    ≡ (result , S.append args (S.append (ABI.zeros n) tail))
  resultMailboxExact {a} {n} {k} args result tail
    rewrite S.splitAppend args (S.append (ABI.zeros n) tail)
          | restorePrefix result (ABI.zeros n) tail
          | S.splitAppend args (S.append result tail)
          | captureClear result tail = refl

-- Memory words precede register words, as in the generated stack rule
-- table. The site identifies the frame width at decoding time. This
-- fixed-width chart is the existing rank, not a new entropy theorem.
module Rank (n r sites : Nat) where
  module S = Split (Fin 256)
  Carrier : Set
  Carrier = (R.Regs n × R.Regs r) × Fin sites

  encode : Carrier → Fin (R.frameCount (n + r) sites)
  encode ((mem , regs) , site) = R.rankFrame {n + r} {sites} (S.append mem regs , site)

  decode : Fin (R.frameCount (n + r) sites) → Carrier
  decode i with R.unrankFrame (n + r) sites i
  ... | words , site = S.split n {r} words , site

  decodeEncode : (f : Carrier) → decode (encode f) ≡ f
  decodeEncode ((mem , regs) , site)
    rewrite R.unrankRankFrame {n + r} {sites} (S.append mem regs , site)
          | S.splitAppend mem regs = refl

  encodeDecode : (i : Fin (R.frameCount (n + r) sites)) →
    encode (decode i) ≡ i
  encodeDecode i with R.unrankFrame (n + r) sites i in eq
  ... | words , site rewrite S.appendSplit n {r} words =
    trans (cong (R.rankFrame {n + r} {sites}) (sym eq)) (R.rankUnrankFrame (n + r) sites i)
