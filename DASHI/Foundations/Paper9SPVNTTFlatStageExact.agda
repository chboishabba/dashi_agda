module DASHI.Foundations.Paper9SPVNTTFlatStageExact where

-- Pointwise physical flat-address stage invariant. This is a source
-- buffer refinement: actual SPIR-V execution still needs to supply
-- its literal load/store/barrier interpretation.
open import DASHI.Core.Prelude
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVNTTPrimeFieldExact as F
import DASHI.Foundations.Paper9SPVNTTBitAddressExact as B
import DASHI.Foundations.Paper9SPVNTTWordWeldExact as W

module Flat (pPred : Nat) (prime : Prime (suc (suc pPred))) where
  open F.Field pPred prime
  open NTT using (D; Frequency; origin; lower; upper; frequency; frequencyBound; Order)

  Buffer = Nat → Residue

  address : ∀ {d b} → B.Bits d → Frequency b → Nat
  address {b = b} prefix k = B.high prefix * D b + frequency k

  source : ∀ {d} → Buffer → B.Bits d → Buffer
  source {d} f prefix i = f (B.low prefix + B.size d * i)

  sourceChild : ∀ {d} (f : Buffer) (prefix : B.Bits d) side i →
    source f (B.snoc prefix side) i ≡ source f prefix (2 * i + B.digit side)
  sourceChild {d} f prefix side i =
    cong f (trans (cong (_+ B.size (suc d) * i) (B.lowSnoc prefix side))
      (solve 4 (λ l s b i →
        (l :+ s :* b) :+ (con 2 :* s) :* i :=
        l :+ s :* (con 2 :* i :+ b))
        refl (B.low prefix) (B.size d) (B.digit side) i))

  sourceEven : ∀ {d} (f : Buffer) (prefix : B.Bits d) i →
    source f (B.snoc prefix false) i ≡ source f prefix (2 * i)
  sourceEven f prefix i =
    trans (sourceChild f prefix false i) (cong (source f prefix) (+-identityʳ (2 * i)))

  sourceOdd : ∀ {d} (f : Buffer) (prefix : B.Bits d) i →
    source f (B.snoc prefix true) i ≡ source f prefix (suc (2 * i))
  sourceOdd f prefix i =
    trans (sourceChild f prefix true i)
      (cong (source f prefix) (trans (+-suc (2 * i) zero) (cong suc (+-identityʳ (2 * i)))))

  -- Physical write addresses agree with the two child block reads.
  lowerAddress : ∀ {d b} (prefix : B.Bits d) (k : Frequency b) →
    address prefix (lower k) ≡ address (B.snoc prefix false) k
  lowerAddress {b = b} prefix k rewrite B.snocHigh prefix false =
    solve 3 (λ q h j → q :* (con 2 :* h) :+ j :=
      (con 2 :* q :+ con 0) :* h :+ j)
      refl (B.high prefix) (D b) (frequency k)

  upperAddress : ∀ {d b} (prefix : B.Bits d) (k : Frequency b) →
    address prefix (upper k) ≡ address (B.snoc prefix true) k
  upperAddress {b = b} prefix k rewrite B.snocHigh prefix true =
    solve 3 (λ q h j → q :* (con 2 :* h) :+ (j :+ h) :=
      (con 2 :* q :+ con 1) :* h :+ j)
      refl (B.high prefix) (D b) (frequency k)

  firstAddress : ∀ {d b} (prefix : B.Bits d) (k : Frequency b) h →
    suc h ≡ D b → address prefix (lower k) ≡ W.firstSlot h (B.high prefix) (frequency k)
  firstAddress {b = b} prefix k h eq =
    trans (solve 3 (λ q h j → q :* (con 2 :* h) :+ j :=
      j :+ (con 2 :* q) :* h) refl (B.high prefix) (D b) (frequency k))
      (cong (λ v → frequency k + (2 * B.high prefix) * v) (sym eq))

  secondAddress : ∀ {d b} (prefix : B.Bits d) (k : Frequency b) h →
    suc h ≡ D b → address prefix (upper k) ≡ W.secondSlot h (B.high prefix) (frequency k)
  secondAddress {b = b} prefix k h eq =
    trans (solve 3 (λ q h j → q :* (con 2 :* h) :+ (j :+ h) :=
      j :+ (con 2 :* q :+ con 1) :* h) refl (B.high prefix) (D b) (frequency k))
      (trans (cong (λ v → frequency k + (2 * B.high prefix + 1) * v) (sym eq))
        (cong (λ v → frequency k + v * suc h)
          (trans (+-suc (2 * B.high prefix) zero) (cong suc (+-identityʳ (2 * B.high prefix))))))

  -- The actual source is the original input, not the previous output.
  Invariant : Nat → Nat → Residue → Buffer → Buffer → Set
  Invariant d b w input memory =
    ∀ (prefix : B.Bits d) (k : Frequency b) →
      memory (address prefix k) ≡ NTT.dit w (source input prefix) k

  Reversed : Nat → Buffer → Buffer → Set
  Reversed d input memory = ∀ (prefix : B.Bits d) →
    memory (B.high prefix) ≡ input (B.low prefix)

  reversedFromBitChart : ∀ d input memory →
    (∀ (prefix : B.Bits d) → memory (B.high prefix) ≡ input (B.high (B.reverse prefix))) →
    Reversed d input memory
  reversedFromBitChart d input memory actual prefix =
    trans (actual prefix) (cong input (B.reverseAddress prefix))

  initial : ∀ d w input memory → Reversed d input memory → Invariant d zero w input memory
  initial d w input memory reversed prefix origin =
    trans (cong memory (trans (+-identityʳ (B.high prefix * 1)) (*-identityʳ (B.high prefix))))
      (trans (reversed prefix)
        (cong input (sym (trans (cong (B.low prefix +_) (*-zeroʳ (B.size d)))
          (+-identityʳ (B.low prefix))))))

  -- The stage contract states the literal loads/stores at the concrete
  -- shader addresses, not an assumed DFT equality. Distinct writes are
  -- paid by the existing WordWeld exclusive slot chart.
  record Dispatch (d h : Nat) (root : Residue) (before after : Buffer) : Set where
    field
      lowWrite : ∀ (prefix : B.Bits d) j → j < suc h →
        after (W.firstSlot h (B.high prefix) j) ≡
        addR (before (W.firstSlot h (B.high prefix) j))
          (mulR (NTT.pow root j) (before (W.secondSlot h (B.high prefix) j)))
      highWrite : ∀ (prefix : B.Bits d) j → j < suc h →
        after (W.secondSlot h (B.high prefix) j) ≡
        addR (before (W.firstSlot h (B.high prefix) j))
          (neg (mulR (NTT.pow root j) (before (W.secondSlot h (B.high prefix) j))))
  open Dispatch public

  -- Only source equality on bounded frequencies is used; no claim
  -- about inactive buffer locations is needed.
  ditSourceCong : ∀ {b} w f g (k : Frequency b) →
    (∀ i → f i ≡ g i) → NTT.dit w f k ≡ NTT.dit w g k
  ditSourceCong w f g origin eq = eq zero
  ditSourceCong w f g (lower k) eq =
    cong₂ addR (ditSourceCong (mulR w w) _ _ k (λ i → eq (2 * i)))
      (cong (mulR (NTT.pow w (frequency k)))
        (ditSourceCong (mulR w w) _ _ k (λ i → eq (suc (2 * i)))))
  ditSourceCong w f g (upper {b} k) eq =
    cong₂ addR (ditSourceCong (mulR w w) _ _ k (λ i → eq (2 * i)))
      (cong (mulR (mulR (NTT.pow w (frequency k)) (NTT.pow w (D b))))
        (ditSourceCong (mulR w w) _ _ k (λ i → eq (suc (2 * i)))))

  advance : ∀ d b h w child input before after →
    suc h ≡ D b → child ≡ mulR w w →
    (∀ a → mulR (NTT.pow w (D b)) a ≡ neg a) →
    Invariant (suc d) b child input before →
    Dispatch d h w before after → Invariant d (suc b) w input after
  advance d b h w child input before after half square negate inv writes prefix k =
    prove k
    where
    readLow : (j : Frequency b) →
      before (W.firstSlot h (B.high prefix) (frequency j)) ≡
      NTT.dit (mulR w w) (λ i → source input prefix (2 * i)) j
    readLow j =
      trans (cong before (trans (sym (firstAddress prefix j h half)) (lowerAddress prefix j)))
        (trans (inv (B.snoc prefix false) j)
          (trans (cong (λ r → NTT.dit r (source input (B.snoc prefix false)) j) square)
            (ditSourceCong (mulR w w) _ _ j (sourceEven input prefix))))

    readHigh : (j : Frequency b) →
      before (W.secondSlot h (B.high prefix) (frequency j)) ≡
      NTT.dit (mulR w w) (λ i → source input prefix (suc (2 * i))) j
    readHigh j =
      trans (cong before (trans (sym (secondAddress prefix j h half)) (upperAddress prefix j)))
        (trans (inv (B.snoc prefix true) j)
          (trans (cong (λ r → NTT.dit r (source input (B.snoc prefix true)) j) square)
            (ditSourceCong (mulR w w) _ _ j (sourceOdd input prefix))))

    bound : (j : Frequency b) → frequency j < suc h
    bound j = subst (frequency j <_) (sym half) (frequencyBound j)

    prove : (j : Frequency (suc b)) →
      after (address prefix j) ≡ NTT.dit w (source input prefix) j
    prove (lower j) =
      trans (cong after (firstAddress prefix j h half))
        (trans (lowWrite writes prefix (frequency j) (bound j))
          (cong₂ addR (readLow j) (cong (mulR (NTT.pow w (frequency j))) (readHigh j))))
    prove (upper j) =
      trans (cong after (secondAddress prefix j h half))
        (trans (highWrite writes prefix (frequency j) (bound j))
          (trans (cong₂ addR (readLow j)
            (cong (λ y → neg (mulR (NTT.pow w (frequency j)) y)) (readHigh j)))
            (sym (NTT.upperAsSubtract b w (frequency j) _ _ neg negate))))

  final : ∀ b w input memory → Order b w →
    Invariant zero b w input memory →
    (k : Frequency b) → memory (frequency k) ≡ NTT.forward (D b) w input (frequency k)
  final b w input memory order inv k =
    trans (inv B.end k)
      (trans (ditSourceCong w _ input k (λ i → cong input (*-identityˡ i)))
        (NTT.ditForward w input k order))

-- Instantiating Dispatch from actual shader words still requires the
-- Montgomery-scale, load/store and host memory visibility witnesses.
