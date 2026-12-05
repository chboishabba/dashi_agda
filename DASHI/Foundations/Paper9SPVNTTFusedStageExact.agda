module DASHI.Foundations.Paper9SPVNTTFusedStageExact where

-- Same original flat DIT invariant, no second transform convention.
open import DASHI.Core.Prelude
open import Data.Nat.Primality using (Prime)
open import Relation.Nullary using (yes; no)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.Paper9SPVNTTPrimeFieldExact as F
import DASHI.Foundations.Paper9SPVNTTFlatStageExact as D
import DASHI.Foundations.Paper9SPVNTTWordWeldExact as W
import DASHI.Foundations.Paper9SPVNTTBitAddressExact as B
import DASHI.Foundations.Paper9SPVNTTFusedWordExact as Q

half2 : Nat → Nat
half2 h = h + suc h

halfExact : ∀ h → suc (half2 h) ≡ 2 * suc h
halfExact h = solve 1 (λ h → con 1 :+ (h :+ (con 1 :+ h)) := con 2 :* (con 1 :+ h)) refl h

-- Actual four shader addresses coincide with the two original first
-- stage pairs and then the two original second stage pairs.
first0 : ∀ h q j → W.firstSlot h (2 * q) j ≡ Q.slot h q 0 j
first0 h q j = solve 3 (λ q h j → j :+ (con 2 :* (con 2 :* q)) :* h := j :+ (q :* con 4 :+ con 0) :* h) refl q (suc h) j

first1 : ∀ h q j → W.secondSlot h (2 * q) j ≡ Q.slot h q 1 j
first1 h q j = solve 3 (λ q h j → j :+ (con 1 :+ con 2 :* (con 2 :* q)) :* h := j :+ (q :* con 4 :+ con 1) :* h) refl q (suc h) j

first2 : ∀ h q j → W.firstSlot h (suc (2 * q)) j ≡ Q.slot h q 2 j
first2 h q j = solve 3 (λ q h j → j :+ (con 2 :* (con 1 :+ con 2 :* q)) :* h := j :+ (q :* con 4 :+ con 2) :* h) refl q (suc h) j

first3 : ∀ h q j → W.secondSlot h (suc (2 * q)) j ≡ Q.slot h q 3 j
first3 h q j = solve 3 (λ q h j → j :+ (con 1 :+ con 2 :* (con 1 :+ con 2 :* q)) :* h := j :+ (q :* con 4 :+ con 3) :* h) refl q (suc h) j

second0 : ∀ h q j → W.firstSlot (half2 h) q j ≡ Q.slot h q 0 j
second0 h q j = trans (cong (λ v → j + (2 * q) * v) (halfExact h))
  (solve 3 (λ q h j → j :+ (con 2 :* q) :* (con 2 :* h) := j :+ (q :* con 4 :+ con 0) :* h) refl q (suc h) j)

second1 : ∀ h q j → W.firstSlot (half2 h) q (suc h + j) ≡ Q.slot h q 1 j
second1 h q j = trans (second0 h q (suc h + j))
  (solve 3 (λ q h j → (h :+ j) :+ (q :* con 4 :+ con 0) :* h := j :+ (q :* con 4 :+ con 1) :* h) refl q (suc h) j)

second2 : ∀ h q j → W.secondSlot (half2 h) q j ≡ Q.slot h q 2 j
second2 h q j = trans (cong (λ v → j + suc (2 * q) * v) (halfExact h))
  (solve 3 (λ q h j → j :+ (con 1 :+ con 2 :* q) :* (con 2 :* h) := j :+ (q :* con 4 :+ con 2) :* h) refl q (suc h) j)

second3 : ∀ h q j → W.secondSlot (half2 h) q (suc h + j) ≡ Q.slot h q 3 j
second3 h q j = trans (second2 h q (suc h + j))
  (solve 3 (λ q h j → (h :+ j) :+ (q :* con 4 :+ con 2) :* h := j :+ (q :* con 4 :+ con 3) :* h) refl q (suc h) j)

upperBound : ∀ h j → suc h ≤ j → j < suc (half2 h) → j ∸ suc h < suc h
upperBound h j le jb = +-cancelˡ-< (suc h) (j ∸ suc h) (suc h)
  (subst (_< suc h + suc h) (sym (m+[n∸m]≡n le))
    (subst (j <_) (trans (halfExact h) (solve 1 (λ a → con 2 :* a := a :+ a) refl (suc h))) jb))

module Stage (pPred : Nat) (prime : Prime (suc (suc pPred))) where
  open F.Field pPred prime
  open D.Flat pPred prime using (Buffer; Dispatch; Invariant; advance)

  sub : Residue → Residue → Residue
  sub a b = addR a (neg b)

  tw : Residue → Nat → Residue → Residue
  tw w j x = mulR (NTT.pow w j) x

  -- A virtual intermediate buffer, not allocated or read by the fused
  -- dispatch. Its values are the literal first-stage pair outputs.
  mid : Nat → Residue → Buffer → Buffer
  mid h w f k with W.sideOf h k ≟ zero
  ... | yes _ = addR (f (W.firstSlot h (W.blockOf h k) (W.twiddleOf h k)))
                     (tw w (W.twiddleOf h k) (f (W.secondSlot h (W.blockOf h k) (W.twiddleOf h k))))
  ... | no _ = sub (f (W.firstSlot h (W.blockOf h k) (W.twiddleOf h k)))
                   (tw w (W.twiddleOf h k) (f (W.secondSlot h (W.blockOf h k) (W.twiddleOf h k))))

  midLow : ∀ h w f q j → j < suc h →
    mid h w f (W.firstSlot h q j) ≡ addR (f (W.firstSlot h q j)) (tw w j (f (W.secondSlot h q j)))
  midLow h w f q j jb rewrite W.firstSide h q j jb | W.firstReopen h q j jb | proj₂ (W.firstAddress h q j jb) = refl

  midHigh : ∀ h w f q j → j < suc h →
    mid h w f (W.secondSlot h q j) ≡ sub (f (W.firstSlot h q j)) (tw w j (f (W.secondSlot h q j)))
  midHigh h w f q j jb rewrite W.secondSide h q j jb | W.secondReopen h q j jb | proj₂ (W.secondAddress h q j jb) = refl

  firstDispatch : ∀ d h w f → Dispatch d h w f (mid h w f)
  firstDispatch d h w f = record
    { lowWrite = λ prefix j jb → midLow h w f (B.high prefix) j jb
    ; highWrite = λ prefix j jb → midHigh h w f (B.high prefix) j jb }

  S T U V : Nat → Residue → Buffer → Nat → Nat → Residue
  S h w f q j = addR (f (Q.slot h q 0 j)) (tw w j (f (Q.slot h q 1 j)))
  T h w f q j = sub (f (Q.slot h q 0 j)) (tw w j (f (Q.slot h q 1 j)))
  U h w f q j = addR (f (Q.slot h q 2 j)) (tw w j (f (Q.slot h q 3 j)))
  V h w f q j = sub (f (Q.slot h q 2 j)) (tw w j (f (Q.slot h q 3 j)))

  read0 : ∀ h w f q j → j < suc h → mid h w f (Q.slot h q 0 j) ≡ S h w f q j
  read0 h w f q j jb = trans (cong (mid h w f) (sym (first0 h q j)))
    (trans (midLow h w f (2 * q) j jb) (cong₂ addR (cong f (first0 h q j)) (cong (tw w j) (cong f (first1 h q j)))))

  read1 : ∀ h w f q j → j < suc h → mid h w f (Q.slot h q 1 j) ≡ T h w f q j
  read1 h w f q j jb = trans (cong (mid h w f) (sym (first1 h q j)))
    (trans (midHigh h w f (2 * q) j jb) (cong₂ sub (cong f (first0 h q j)) (cong (tw w j) (cong f (first1 h q j)))))

  read2 : ∀ h w f q j → j < suc h → mid h w f (Q.slot h q 2 j) ≡ U h w f q j
  read2 h w f q j jb = trans (cong (mid h w f) (sym (first2 h q j)))
    (trans (midLow h w f (suc (2 * q)) j jb) (cong₂ addR (cong f (first2 h q j)) (cong (tw w j) (cong f (first3 h q j)))))

  read3 : ∀ h w f q j → j < suc h → mid h w f (Q.slot h q 3 j) ≡ V h w f q j
  read3 h w f q j jb = trans (cong (mid h w f) (sym (first3 h q j)))
    (trans (midHigh h w f (suc (2 * q)) j jb) (cong₂ sub (cong f (first2 h q j)) (cong (tw w j) (cong f (first3 h q j)))))

  -- These are the actual four decoded stores. The concrete word owner
  -- proves their scalar expressions, and the four-slot chart proves
  -- exclusive writes; physical memory and root-table binding remain.
  record FusedWrites (d h : Nat) (w child : Residue) (f g : Buffer) : Set where
    field
      write0 : ∀ (prefix : B.Bits d) j → j < suc h → g (Q.slot h (B.high prefix) 0 j) ≡
        addR (S h child f (B.high prefix) j) (tw w j (U h child f (B.high prefix) j))
      write1 : ∀ (prefix : B.Bits d) j → j < suc h → g (Q.slot h (B.high prefix) 1 j) ≡
        addR (T h child f (B.high prefix) j) (tw w (suc h + j) (V h child f (B.high prefix) j))
      write2 : ∀ (prefix : B.Bits d) j → j < suc h → g (Q.slot h (B.high prefix) 2 j) ≡
        sub (S h child f (B.high prefix) j) (tw w j (U h child f (B.high prefix) j))
      write3 : ∀ (prefix : B.Bits d) j → j < suc h → g (Q.slot h (B.high prefix) 3 j) ≡
        sub (T h child f (B.high prefix) j) (tw w (suc h + j) (V h child f (B.high prefix) j))
  open FusedWrites public

  secondDispatch : ∀ d h w child f g → FusedWrites d h w child f g → Dispatch d (half2 h) w (mid h child f) g
  secondDispatch d h w child f g stores = record { lowWrite = low ; highWrite = high }
    where
    m = mid h child f
    lo : Nat → Nat → Set
    lo q j = g (W.firstSlot (half2 h) q j) ≡ addR (m (W.firstSlot (half2 h) q j)) (tw w j (m (W.secondSlot (half2 h) q j)))
    hi : Nat → Nat → Set
    hi q j = g (W.secondSlot (half2 h) q j) ≡ sub (m (W.firstSlot (half2 h) q j)) (tw w j (m (W.secondSlot (half2 h) q j)))

    l0 : ∀ (prefix : B.Bits d) j → j < suc h → lo (B.high prefix) j
    l0 prefix j jb =
      trans (cong g (second0 h (B.high prefix) j))
        (trans (write0 stores prefix j jb)
          (sym (cong₂ addR
            (trans (cong m (second0 h (B.high prefix) j)) (read0 h child f (B.high prefix) j jb))
            (cong (tw w j) (trans (cong m (second2 h (B.high prefix) j)) (read2 h child f (B.high prefix) j jb))))))

    l1 : ∀ (prefix : B.Bits d) j → j < suc h → lo (B.high prefix) (suc h + j)
    l1 prefix j jb =
      trans (cong g (second1 h (B.high prefix) j))
        (trans (write1 stores prefix j jb)
          (sym (cong₂ addR
            (trans (cong m (second1 h (B.high prefix) j)) (read1 h child f (B.high prefix) j jb))
            (cong (tw w (suc h + j)) (trans (cong m (second3 h (B.high prefix) j)) (read3 h child f (B.high prefix) j jb))))))

    h0 : ∀ (prefix : B.Bits d) j → j < suc h → hi (B.high prefix) j
    h0 prefix j jb =
      trans (cong g (second2 h (B.high prefix) j))
        (trans (write2 stores prefix j jb)
          (sym (cong₂ sub
            (trans (cong m (second0 h (B.high prefix) j)) (read0 h child f (B.high prefix) j jb))
            (cong (tw w j) (trans (cong m (second2 h (B.high prefix) j)) (read2 h child f (B.high prefix) j jb))))))

    h1 : ∀ (prefix : B.Bits d) j → j < suc h → hi (B.high prefix) (suc h + j)
    h1 prefix j jb =
      trans (cong g (second3 h (B.high prefix) j))
        (trans (write3 stores prefix j jb)
          (sym (cong₂ sub
            (trans (cong m (second1 h (B.high prefix) j)) (read1 h child f (B.high prefix) j jb))
            (cong (tw w (suc h + j)) (trans (cong m (second3 h (B.high prefix) j)) (read3 h child f (B.high prefix) j jb))))))

    low : ∀ (prefix : B.Bits d) j → j < suc (half2 h) → lo (B.high prefix) j
    low prefix j jb with j <? suc h
    ... | yes small = l0 prefix j small
    ... | no large = subst (lo (B.high prefix)) (m+[n∸m]≡n (≮⇒≥ large))
      (l1 prefix (j ∸ suc h) (upperBound h j (≮⇒≥ large) jb))

    high : ∀ (prefix : B.Bits d) j → j < suc (half2 h) → hi (B.high prefix) j
    high prefix j jb with j <? suc h
    ... | yes small = h0 prefix j small
    ... | no large = subst (hi (B.high prefix)) (m+[n∸m]≡n (≮⇒≥ large))
      (h1 prefix (j ∸ suc h) (upperBound h j (≮⇒≥ large) jb))

  advanceTwo : ∀ d b h w child grandchild input before after →
    suc h ≡ NTT.D b → child ≡ mulR w w → grandchild ≡ mulR child child →
    (∀ a → mulR (NTT.pow child (NTT.D b)) a ≡ neg a) →
    (∀ a → mulR (NTT.pow w (NTT.D (suc b))) a ≡ neg a) →
    Invariant (suc (suc d)) b grandchild input before →
    FusedWrites d h w child before after → Invariant d (suc (suc b)) w input after
  advanceTwo d b h w child grandchild input before after half square squareChild negateChild negate inv writes =
    advance d (suc b) (half2 h) w child input (mid h child before) after
      (trans (halfExact h) (cong (2 *_) half)) square negate
      (advance (suc d) b h child grandchild input before (mid h child before)
        half squareChild negateChild inv (firstDispatch (suc d) h child before))
      (secondDispatch d h w child before after writes)
