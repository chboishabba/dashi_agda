module DASHI.Mathematics.CrossPollination.PleccativeDormantCentreExact where

-- Reuse original dependent centre family. A dormant branch is hidden
-- only away from zero. The visible ten-state projection is unchanged.
-- This uniform four-bit codec is an upper bound; orbitwise minimal
-- completion is separately certified by the finite normalizer audit.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Nat using (Nat)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import Base369 as Base
import DASHI.Foundations.SSPTritCarrier as T
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import DASHI.Moonshine.OggSSPP2TrialecticNineCentreResidualBidiExact as Z
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact as N
import DASHI.Mathematics.CrossPollination.PleccativeGF27FrobeniusWeldExact as G
import DASHI.Mathematics.CrossPollination.PleccativeIndexedFacetSheafExact as S
import DASHI.Mathematics.CrossPollination.PleccativeFourBlockReceiverExact as R
import DASHI.Mathematics.CrossPollination.PleccativeE8NormalizerWordExact as A

Phase : Set
Phase = Base.TriTruth × Base.TriTruth

Dormant : Phase → Set
Dormant (Base.tri-low , Base.tri-low) = Z.CentreBranchBit
Dormant (Base.tri-low , Base.tri-mid) = Z.CentreBranchBit
Dormant (Base.tri-low , Base.tri-high) = Z.CentreBranchBit
Dormant (Base.tri-mid , Base.tri-low) = Z.CentreBranchBit
Dormant (Base.tri-mid , Base.tri-mid) = ⊤
Dormant (Base.tri-mid , Base.tri-high) = Z.CentreBranchBit
Dormant (Base.tri-high , Base.tri-low) = Z.CentreBranchBit
Dormant (Base.tri-high , Base.tri-mid) = Z.CentreBranchBit
Dormant (Base.tri-high , Base.tri-high) = Z.CentreBranchBit

split : (p : Phase) → Z.CentreBranchBit → Z.CentreResidual p × Dormant p
split (Base.tri-low , Base.tri-low) b = tt , b
split (Base.tri-low , Base.tri-mid) b = tt , b
split (Base.tri-low , Base.tri-high) b = tt , b
split (Base.tri-mid , Base.tri-low) b = tt , b
split (Base.tri-mid , Base.tri-mid) b = b , tt
split (Base.tri-mid , Base.tri-high) b = tt , b
split (Base.tri-high , Base.tri-low) b = tt , b
split (Base.tri-high , Base.tri-mid) b = tt , b
split (Base.tri-high , Base.tri-high) b = tt , b

reopen : (p : Phase) → Z.CentreResidual p × Dormant p → Z.CentreBranchBit
reopen (Base.tri-low , Base.tri-low) (tt , b) = b
reopen (Base.tri-low , Base.tri-mid) (tt , b) = b
reopen (Base.tri-low , Base.tri-high) (tt , b) = b
reopen (Base.tri-mid , Base.tri-low) (tt , b) = b
reopen (Base.tri-mid , Base.tri-mid) (b , tt) = b
reopen (Base.tri-mid , Base.tri-high) (tt , b) = b
reopen (Base.tri-high , Base.tri-low) (tt , b) = b
reopen (Base.tri-high , Base.tri-mid) (tt , b) = b
reopen (Base.tri-high , Base.tri-high) (tt , b) = b

left : ∀ p b → reopen p (split p b) ≡ b
left (Base.tri-low , Base.tri-low) b = refl
left (Base.tri-low , Base.tri-mid) b = refl
left (Base.tri-low , Base.tri-high) b = refl
left (Base.tri-mid , Base.tri-low) b = refl
left (Base.tri-mid , Base.tri-mid) b = refl
left (Base.tri-mid , Base.tri-high) b = refl
left (Base.tri-high , Base.tri-low) b = refl
left (Base.tri-high , Base.tri-mid) b = refl
left (Base.tri-high , Base.tri-high) b = refl

right : ∀ p q → split p (reopen p q) ≡ q
right (Base.tri-low , Base.tri-low) (tt , b) = refl
right (Base.tri-low , Base.tri-mid) (tt , b) = refl
right (Base.tri-low , Base.tri-high) (tt , b) = refl
right (Base.tri-mid , Base.tri-low) (tt , b) = refl
right (Base.tri-mid , Base.tri-mid) (b , tt) = refl
right (Base.tri-mid , Base.tri-high) (tt , b) = refl
right (Base.tri-high , Base.tri-low) (tt , b) = refl
right (Base.tri-high , Base.tri-mid) (tt , b) = refl
right (Base.tri-high , Base.tri-high) (tt , b) = refl

Bits : Set
Bits = H.Four Z.CentreBranchBit

record DormantTags (xs : H.Four G.Point) : Set where
  constructor dormant
  field
    first : Dormant (S.phaseRaw (H.Four.first xs))
    second : Dormant (S.phaseRaw (H.Four.second xs))
    third : Dormant (S.phaseRaw (H.Four.third xs))
    fourth : Dormant (S.phaseRaw (H.Four.fourth xs))

visible : ∀ xs → Bits → R.CentreTags xs
visible (H.four a b c d) (H.four i j k l) = R.tags
  (proj₁ (split (S.phaseRaw a) i)) (proj₁ (split (S.phaseRaw b) j))
  (proj₁ (split (S.phaseRaw c) k)) (proj₁ (split (S.phaseRaw d) l))

hidden : ∀ xs → Bits → DormantTags xs
hidden (H.four a b c d) (H.four i j k l) = dormant
  (proj₂ (split (S.phaseRaw a) i)) (proj₂ (split (S.phaseRaw b) j))
  (proj₂ (split (S.phaseRaw c) k)) (proj₂ (split (S.phaseRaw d) l))

recover : ∀ xs → R.CentreTags xs → DormantTags xs → Bits
recover (H.four a b c d) (R.tags i j k l) (dormant e f g h) =
  H.four (reopen (S.phaseRaw a) (i , e)) (reopen (S.phaseRaw b) (j , f))
    (reopen (S.phaseRaw c) (k , g)) (reopen (S.phaseRaw d) (l , h))

recoverSplit : ∀ xs bits → recover xs (visible xs bits) (hidden xs bits) ≡ bits
recoverSplit (H.four a b c d) (H.four i j k l)
  rewrite left (S.phaseRaw a) i | left (S.phaseRaw b) j
        | left (S.phaseRaw c) k | left (S.phaseRaw d) l = refl

-- Full inverse retains original tags and source, not just target.
record Complete (n : Nat) : Set where
  constructor complete
  field
    source : R.Source n
    dormantTags : DormantTags (R.raw source)
open Complete public

bitsOf : ∀ {n} → Complete n → Bits
bitsOf s = recover (R.raw (source s)) (R.centreTags (source s)) (dormantTags s)

targetRaw : ∀ {n} → N.Actor → R.Source n → H.Four G.Point
targetRaw a s = R.rawFour (N.act a (R.displacement s)) (A.newReference a s)

move : ∀ {n} → N.Actor → Complete n → Complete n
move a s =
  complete (A.transport a (source s) (visible (targetRaw a (source s)) (bitsOf s)))
    (hidden (targetRaw a (source s)) (bitsOf s))

bitsPreserved : ∀ {n} a (s : Complete n) → bitsOf (move a s) ≡ bitsOf s
bitsPreserved a s = recoverSplit (targetRaw a (source s)) (bitsOf s)

-- A selected move is a receipt with a retained original source. This
-- is not a claim that independently chosen inverse reference lifts
-- are the actual inverse. The reference correction kernel is separate.
record MoveReceipt {n} (a : N.Actor) (s : Complete n) : Set where
  constructor receipt

destination : ∀ {n a} {s : Complete n} → MoveReceipt a s → Complete n
destination {a = a} {s = s} _ = move a s

reopenSource : ∀ {n a} {s : Complete n} → MoveReceipt a s → Complete n
reopenSource {s = s} _ = s


-- Actual inverse of the chosen reference lift at a known source
-- displacement: undo the z-carry BEFORE the inverse diagonal action.
-- The inverse displacement itself is recovered by original N.actInverse.
refAInverse : ∀ a c → A.refA (N.inverse a) (A.refA a c) ≡ c
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralA (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.centralB (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.normalizer (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseA (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseB (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspZero) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspPosOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspZero T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspPosOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspZero T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspPosOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspZero T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspPosOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl
refAInverse N.inverseN (H.four T.sspNegOne T.sspNegOne T.sspNegOne T.sspNegOne) = refl

cancelTrit : ∀ x y → F.sub3 (F.add3 x y) y ≡ x
cancelTrit T.sspZero T.sspZero = refl
cancelTrit T.sspZero T.sspPosOne = refl
cancelTrit T.sspZero T.sspNegOne = refl
cancelTrit T.sspPosOne T.sspZero = refl
cancelTrit T.sspPosOne T.sspPosOne = refl
cancelTrit T.sspPosOne T.sspNegOne = refl
cancelTrit T.sspNegOne T.sspZero = refl
cancelTrit T.sspNegOne T.sspPosOne = refl
cancelTrit T.sspNegOne T.sspNegOne = refl

cancelFour : ∀ x y → H.zip4 F.sub3 (H.zip4 F.add3 x y) y ≡ x
cancelFour (H.four a b c d) (H.four e f g h)
  rewrite cancelTrit a e | cancelTrit b f | cancelTrit c g | cancelTrit d h = refl

referenceCarry : N.Actor → H.Lattice → A.References
referenceCarry a v =
  A.refC a (H.map4 (λ p → S.digitTrit (proj₂ p)) (R.pairs v))

unReference : N.Actor → H.Lattice → A.References → A.References
unReference a v c =
  A.refA (N.inverse a) (H.zip4 F.sub3 c (referenceCarry a v))

referenceReopens : ∀ a v c → unReference a v (A.referenceLift a v c) ≡ c
referenceReopens a v c =
  trans (cong (A.refA (N.inverse a)) (cancelFour (A.refA a c) (referenceCarry a v)))
    (refAInverse a c)

-- Reopen from actual target displacement, not an independently chosen
-- inverse reference section. The original integral operand is restored.
reopenTargetReference : N.Actor → H.Lattice → A.References → A.References
reopenTargetReference a v c = unReference a (N.act (N.inverse a) v) c

targetReferenceReopens : ∀ a v c →
  reopenTargetReference a (N.act a v) (A.referenceLift a v c) ≡ c
targetReferenceReopens a v c =
  trans (cong (λ u → unReference a u (A.referenceLift a v c)) (N.actInverse a v))
    (referenceReopens a v c)
