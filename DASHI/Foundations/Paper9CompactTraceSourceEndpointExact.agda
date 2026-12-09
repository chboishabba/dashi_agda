module DASHI.Foundations.Paper9CompactTraceSourceEndpointExact where

-- Nonmaximal cancellation preserves a single total scale, not necessarily
-- the canonical maximal-GCD coordinates. Reuse the checked byte plan,
-- signed merge and the original Bishop source consumer.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Relation.Nullary using (Dec; yes; no)
import Data.Integer as I
import Data.Integer.Properties as IP
import DASHI.Foundations.Paper9IndependentReplayReuseExact as R
import DASHI.Foundations.Paper9CompactTraceDecoderExact as D
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L
import DASHI.Foundations.Paper9StablePrefixTreeExact as T
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.BishopChudnovskyIndexedEdgeAlgebraExact as E
import DASHI.Foundations.BishopChudnovskyWidthReflectionExact as W
import DASHI.Foundations.BishopChudnovskyWindowNestingExact as N
import DASHI.Foundations.BishopChudnovskyAdaptiveDyadicWindowExact as A
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as C
import DASHI.Foundations.BishopPiDecimalNormalityGeometryExact as Normal
import Data.Rational.Unnormalised as Q

module Raw = T.Fold CH.sourceLeaf S.merge S.empty S.mergeAssociative T.rawLeft T.rawRight

sourceTree : R.Plan → T.Tree Nat
sourceTree (R.at j) = T.atom j
sourceTree (R.fork g l r) = T.fork (sourceTree l) (sourceTree r)

factor : R.Plan → Nat
factor (R.at _) = 1
factor (R.fork g l r) = (factor l * factor r) * suc g

positiveFactor : ∀ p → 1 ≤ factor p
positiveFactor (R.at _) = ≤-refl
positiveFactor (R.fork g l r) =
  *-mono-≤ (*-mono-≤ (positiveFactor l) (positiveFactor r)) (s≤s z≤n)

scaleOne : ∀ x → L.scale I.1ℤ x ≡ x
scaleOne (S.node p q b t) =
  S.nodeExt (IP.*-identityˡ p) (IP.*-identityˡ q) refl (IP.*-identityˡ t)

reopen : ∀ {p x} → R.Checked p x → Raw.tree (sourceTree p) ≡ L.scale (I.+ (factor p)) x
reopen (R.literal j) = sym (scaleOne (CH.sourceLeaf j))
reopen (R.join {g} {l} {r} {x} {y} lc rc cut) =
  trans (cong₂ S.merge (reopen lc) (reopen rc))
    (trans (L.mergeScaled (I.+ (factor l)) (I.+ (factor r)) x y)
      (trans (cong₂ L.scale (sym (IP.pos-* (factor l) (factor r))) (L.reopen cut))
        (trans (L.scaleCompose (I.+ (factor l * factor r)) (I.+ (suc g)) (L.reduced cut))
          (cong (λ k → L.scale k (L.reduced cut)) (sym (IP.pos-* (factor l * factor r) (suc g)))))))

-- Source order must be paid even when factor/byte admission succeeded.
-- The prefix list is the actual left fold of leaf indices.
indices : Nat → List Nat
indices zero = []
indices (suc n) = T.append (indices n) (n ∷ [])

prefixFold : ∀ n → Raw.word (indices n) ≡ CH.sourcePrefix n
prefixFold zero = refl
prefixFold (suc n) =
  trans (Raw.appendLaw (indices n) (n ∷ []))
    (cong₂ S.merge (prefixFold n) (T.rawRight (CH.sourceLeaf n)))

prefixReopen : ∀ {p x} n → R.Checked p x →
  T.leaves (sourceTree p) ≡ indices n →
  CH.sourcePrefix n ≡ L.scale (I.+ (factor p)) x
prefixReopen {p} n checked order =
  trans (sym (prefixFold n))
    (trans (cong Raw.word (sym order))
      (trans (sym (Raw.treeWord (sourceTree p))) (reopen checked)))

-- Check the actual leaf addresses rather than relying on a decoder
-- invariant inferred from a length or a hash.
record Prefix (n : Nat) : Set where
  constructor prefix
  field
    plan : R.Plan
    value : S.SplitNode
    checked : R.Checked plan value
    ordered : T.leaves (sourceTree plan) ≡ indices n
open Prefix public

listEq : (xs ys : List Nat) → Dec (xs ≡ ys)
listEq [] [] = yes refl
listEq [] (_ ∷ _) = no (λ ())
listEq (_ ∷ _) [] = no (λ ())
listEq (x ∷ xs) (y ∷ ys) with x ≟ y | listEq xs ys
... | yes refl | yes refl = yes refl
... | no bad | _ = no (λ { refl → bad refl })
... | _ | no bad = no (λ { refl → bad refl })

admitPrefix : (n : Nat) → List Nat → Maybe (Prefix n)
admitPrefix n bytes with D.admitKey (R.key zero n bytes)
... | nothing = nothing
... | just r with listEq (T.leaves (sourceTree (D.Reuse.Receipt.plan r))) (indices n)
...   | no _ = nothing
...   | yes eq = just (prefix (D.Reuse.Receipt.plan r) (D.Reuse.Receipt.value r)
                       (D.Reuse.Receipt.checked r) eq)

-- Positive view supplied by native literal T,Q,B coordinates.
record Coordinates (x : S.SplitNode) (v : CH.PositiveSum) : Set where
  field
    numExact : S.T x ≡ I.+ (CH.num v)
    denExact : S.Q x ≡ I.+ (CH.den v)
    bOne : S.B x ≡ I.1ℤ
open Coordinates public

coordinateCheck : (x : S.SplitNode) (v : CH.PositiveSum) → Maybe (Coordinates x v)
coordinateCheck x v with IP._≟_ (S.T x) (I.+ (CH.num v))
                         | IP._≟_ (S.Q x) (I.+ (CH.den v))
                         | IP._≟_ (S.B x) I.1ℤ
... | yes t | yes q | yes b = just (record { numExact = t ; denExact = q ; bOne = b })
... | _ | _ | _ = nothing

-- One positive scale cancels on the ratio regardless of which exact
-- factors were selected by the producer.
scaledView : ∀ n g x v →
  CH.sourcePrefix (suc n) ≡ L.scale (I.+ g) x →
  Coordinates x v → A.SamePrefix v (N.v n)
scaledView n g x v source coords = record { cross = cross }
  where
  numScale : CH.num (N.v n) ≡ g * CH.num v
  numScale = IP.+-injective
    (trans (sym (W.numEq (W.sourceView n)))
      (trans (cong S.T source)
        (trans (cong (λ t → I._*_ (I.+ g) t) (numExact coords))
          (sym (IP.pos-* g (CH.num v))))))

  denScale : CH.den (N.v n) ≡ g * CH.den v
  denScale = IP.+-injective
    (trans (sym (W.denEq (W.sourceView n)))
      (trans (cong S.Q source)
        (trans (cong (λ q → I._*_ (I.+ g) q) (denExact coords))
          (sym (IP.pos-* g (CH.den v))))))

  cross : CH.num v * CH.den (N.v n) ≡ CH.num (N.v n) * CH.den v
  cross rewrite numScale | denScale =
    trans (sym (*-assoc (CH.num v) g (CH.den v)))
      (cong (λ a → a * CH.den v) (*-comm (CH.num v) g))

samePrefix : ∀ n (p : Prefix (suc n)) v → Coordinates (value p) v → A.SamePrefix v (N.v n)
samePrefix n p v coords =
  scaledView n (factor (plan p)) (value p) v
    (prefixReopen (suc n) (checked p) (ordered p)) coords

-- The native adjacent join appends one original leaf without another
-- cancellation. Same total scale, same source prefix, no re-expansion.
nextValue : ∀ {n} → Prefix n → S.SplitNode
nextValue {n} p = S.merge (value p) (CH.sourceLeaf n)

nextReopen : ∀ n (p : Prefix n) →
  CH.sourcePrefix (suc n) ≡ L.scale (I.+ (factor (plan p))) (nextValue p)
nextReopen n p =
  trans (cong (λ x → S.merge x (CH.sourceLeaf n))
      (prefixReopen n (checked p) (ordered p)))
    (trans (cong (S.merge (L.scale (I.+ (factor (plan p))) (value p)))
        (sym (scaleOne (CH.sourceLeaf n))))
      (trans (L.mergeScaled (I.+ (factor (plan p))) I.1ℤ (value p) (CH.sourceLeaf n))
        (cong (λ k → L.scale k (nextValue p)) (IP.*-identityʳ (I.+ (factor (plan p)))))))

sameNext : ∀ n (p : Prefix (suc n)) v → Coordinates (nextValue p) v → A.SamePrefix v (N.v (suc n))
sameNext n p v coords = scaledView (suc n) (factor (plan p)) (nextValue p) v
  (nextReopen (suc n) p) coords

-- Native cutoff suc n maps to the existing nonempty source index n.
-- All real-number assumptions are inherited from the existing owner.
certifiedBucket : ∀ n b sp r (p : Prefix (suc n)) x y j →
  Coordinates (value p) x → Coordinates (nextValue p) y →
  A.scale b ≡ suc sp →
  r * r ≤ A.target b → A.target b < suc r * suc r →
  Q._<_ Q.0ℚᵘ (Normal.decimalScale j) →
  Q._≤_ (Q._/_ (I.+ (C.receiptPrefix sp r x y j)) 1)
    (Normal.decimalScale j Q.* CH.lower
      (C.Receipt.G.receiptWindow sp r (A.lowBackend x y) (A.highBackend x y))) →
  Q._<_ (Normal.decimalScale j Q.* CH.upper
      (C.Receipt.G.receiptWindow sp r (A.lowBackend x y) (A.highBackend x y)))
    (Q._/_ (I._+_ (I.+ (C.receiptPrefix sp r x y j)) (I.+ 1)) 1) →
  Normal.Floor.Bucket (Normal.decimalScale j) (I.+ (C.receiptPrefix sp r x y j))
certifiedBucket n b sp r p x y j cx cy se rl ru pos lo hi =
  C.receiptBucket n b sp r x y j se rl ru (samePrefix n p x cx) (sameNext n p y cy) pos lo hi
