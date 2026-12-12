module DASHI.Mathematics.CrossPollination.PleccativeMinimalCentreReservoirExact where

-- Actual original four-block phase and dependent zero family. The
-- selected invariant classifier uses 240 original root residue keys,
-- not a 6561-entry orbit table. A checked capacity equality is kept
-- explicitly, not inferred from the finite counts in the manuscript.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Nat using (_∸_; _≟_)
open import Relation.Nullary using (yes; no)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (cong₂; cong; subst; sym; trans)
import Data.Vec as V
import Base369 as Base
import DASHI.Foundations.SSPTritCarrier as Trit
import DASHI.Moonshine.Griess1990Moufang81IbrahimProjective13Exact as F
import DASHI.Moonshine.OggSSPP2TrialecticNineCentreResidualBidiExact as Z
import DASHI.Core.DependentRecoverableProjectionExact as P
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Mathematics.CrossPollination.PleccativeIndexedFacetSheafExact as S
import DASHI.Mathematics.CrossPollination.PleccativeFourBlockReceiverExact as R
import DASHI.Mathematics.CrossPollination.PleccativeDormantCentreExact as D

Trit3 : Set
Trit3 = Trit.SSPTrit
Relative : Set
Relative = H.Four (Trit3 × Trit3)

relative : H.Lattice → Relative
relative v = H.map4 (λ p → S.digitTrit (proj₁ p) , S.digitTrit (proj₂ p)) (R.pairs v)

code : Trit3 → Nat
code Trit.sspZero = 0
code Trit.sspPosOne = 1
code Trit.sspNegOne = 2

key : Relative → Nat
key (H.four (a , e) (b , f) (c , g) (d , h)) =
  code a + 3 * code b + 9 * code c + 27 * code d +
  81 * code e + 243 * code f + 729 * code g + 2187 * code h

rootKeys : List Nat
rootKeys = 1 ∷ 2 ∷ 3 ∷ 4 ∷ 6 ∷ 8 ∷ 9 ∷ 12 ∷ 13 ∷ 18 ∷ 24 ∷ 26 ∷ 27 ∷ 36 ∷ 39 ∷ 40 ∷ 54 ∷ 72 ∷ 78 ∷ 80 ∷ 82 ∷ 83 ∷ 86 ∷ 100 ∷ 101 ∷ 106 ∷ 109 ∷ 110 ∷ 113 ∷ 122 ∷ 163 ∷ 164 ∷ 169 ∷ 172 ∷ 173 ∷ 176 ∷ 217 ∷ 218 ∷ 223 ∷ 241 ∷ 246 ∷ 248 ∷ 249 ∷ 258 ∷ 300 ∷ 302 ∷ 303 ∷ 317 ∷ 318 ∷ 320 ∷ 328 ∷ 331 ∷ 332 ∷ 346 ∷ 400 ∷ 463 ∷ 489 ∷ 492 ∷ 493 ∷ 507 ∷ 516 ∷ 519 ∷ 520 ∷ 523 ∷ 528 ∷ 529 ∷ 602 ∷ 652 ∷ 653 ∷ 656 ∷ 665 ∷ 692 ∷ 738 ∷ 739 ∷ 744 ∷ 747 ∷ 748 ∷ 751 ∷ 760 ∷ 774 ∷ 775 ∷ 778 ∷ 821 ∷ 848 ∷ 857 ∷ 858 ∷ 860 ∷ 911 ∷ 984 ∷ 993 ∷ 996 ∷ 997 ∷ 1038 ∷ 1066 ∷ 1067 ∷ 1070 ∷ 1079 ∷ 1106 ∷ 1267 ∷ 1467 ∷ 1469 ∷ 1475 ∷ 1476 ∷ 1478 ∷ 1479 ∷ 1520 ∷ 1521 ∷ 1523 ∷ 1529 ∷ 1549 ∷ 1639 ∷ 1684 ∷ 1689 ∷ 1690 ∷ 1693 ∷ 1769 ∷ 1956 ∷ 1958 ∷ 1959 ∷ 1968 ∷ 1995 ∷ 2119 ∷ 2128 ∷ 2131 ∷ 2132 ∷ 2173 ∷ 2214 ∷ 2216 ∷ 2217 ∷ 2232 ∷ 2234 ∷ 2240 ∷ 2241 ∷ 2243 ∷ 2244 ∷ 2253 ∷ 2314 ∷ 2323 ∷ 2326 ∷ 2327 ∷ 2341 ∷ 2377 ∷ 2453 ∷ 2462 ∷ 2463 ∷ 2465 ∷ 2480 ∷ 2545 ∷ 2559 ∷ 2560 ∷ 2563 ∷ 2572 ∷ 2733 ∷ 2952 ∷ 2979 ∷ 2988 ∷ 2991 ∷ 2992 ∷ 3020 ∷ 3061 ∷ 3062 ∷ 3065 ∷ 3074 ∷ 3198 ∷ 3200 ∷ 3201 ∷ 3210 ∷ 3237 ∷ 3271 ∷ 3280 ∷ 3283 ∷ 3284 ∷ 3307 ∷ 3310 ∷ 3311 ∷ 3314 ∷ 3319 ∷ 3320 ∷ 3390 ∷ 3520 ∷ 3683 ∷ 4031 ∷ 4316 ∷ 4401 ∷ 4402 ∷ 4407 ∷ 4425 ∷ 4428 ∷ 4429 ∷ 4434 ∷ 4437 ∷ 4438 ∷ 4441 ∷ 4511 ∷ 4565 ∷ 4570 ∷ 4571 ∷ 4574 ∷ 4601 ∷ 4647 ∷ 4876 ∷ 4917 ∷ 4918 ∷ 4921 ∷ 4930 ∷ 5054 ∷ 5081 ∷ 5090 ∷ 5091 ∷ 5093 ∷ 5176 ∷ 5443 ∷ 5782 ∷ 5868 ∷ 5874 ∷ 5876 ∷ 5877 ∷ 5904 ∷ 6010 ∷ 6037 ∷ 6040 ∷ 6041 ∷ 6046 ∷ 6311 ∷ 6357 ∷ 6384 ∷ 6393 ∷ 6396 ∷ 6397 ∷ 6447 ∷ 6517 ∷ 6520 ∷ 6521 ∷ 6529 ∷ 6530 ∷ 6533 ∷ 6542 ∷ 6556 ∷ 6557 ∷ 6560 ∷ []

member : Nat → List Nat → Bool
member k [] = false
member k (a ∷ as) with k ≟ a
... | yes _ = true
... | no _ = member k as

-- q(y,z)=q0(y)-y^T J_S z, using the original ternary arithmetic.
norm3 : Relative → Trit3
norm3 (H.four (a , e) (b , f) (c , g) (d , h)) =
  (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.add3 (F.mul3 a a) (F.neg3 (F.mul3 a b))) (F.neg3 (F.mul3 a f))) (F.neg3 (F.mul3 a g))) (F.mul3 a h)) (F.mul3 b b)) (F.neg3 (F.mul3 b c))) (F.mul3 b e)) (F.neg3 (F.mul3 b g))) (F.neg3 (F.mul3 b h))) (F.mul3 c c)) (F.neg3 (F.mul3 c d))) (F.mul3 c e)) (F.mul3 c f)) (F.neg3 (F.mul3 c h))) (F.mul3 d d)) (F.neg3 (F.mul3 d e))) (F.mul3 d f)) (F.mul3 d g))

capacity : Relative → Nat
capacity r with key r
... | zero = 4
... | suc k = classify r
  where
  parentZero : Relative → Bool
  parentZero (H.four (Trit.sspZero , _) (Trit.sspZero , _) (Trit.sspZero , _) (Trit.sspZero , _)) = true
  parentZero _ = false

  classify : Relative → Nat
  classify p with parentZero p
  ... | true = 3
  ... | false with norm3 p
  ...   | Trit.sspZero = 2
  ...   | Trit.sspNegOne = 2
  ...   | Trit.sspPosOne with member (key p) rootKeys
  ...     | true = 3
  ...     | false = 1

Phase : Set
Phase = D.Phase
Bit : Set
Bit = Z.CentreBranchBit

count : List Phase → Nat
count [] = 0
count ((Base.tri-mid , Base.tri-mid) ∷ ps) = suc (count ps)
count ((Base.tri-low , Base.tri-low) ∷ ps) = count ps
count ((Base.tri-low , Base.tri-mid) ∷ ps) = count ps
count ((Base.tri-low , Base.tri-high) ∷ ps) = count ps
count ((Base.tri-mid , Base.tri-low) ∷ ps) = count ps
count ((Base.tri-mid , Base.tri-high) ∷ ps) = count ps
count ((Base.tri-high , Base.tri-low) ∷ ps) = count ps
count ((Base.tri-high , Base.tri-mid) ∷ ps) = count ps
count ((Base.tri-high , Base.tri-high) ∷ ps) = count ps

Tags : List Phase → Set
Tags [] = ⊤
Tags (p ∷ ps) = Z.CentreResidual p × Tags ps

-- A stable ordered label: consume a bit only at an original zero.
split : ∀ ps n → V.Vec Bit (count ps + n) → Tags ps × V.Vec Bit n
split [] n bs = tt , bs
split ((Base.tri-mid , Base.tri-mid) ∷ ps) n (b V.∷ bs) with split ps n bs
... | ts , rest = (b , ts) , rest
split ((Base.tri-low , Base.tri-low) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-low , Base.tri-mid) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-low , Base.tri-high) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-mid , Base.tri-low) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-mid , Base.tri-high) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-high , Base.tri-low) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-high , Base.tri-mid) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest
split ((Base.tri-high , Base.tri-high) ∷ ps) n bs with split ps n bs
... | ts , rest = (tt , ts) , rest

join : ∀ ps n → Tags ps × V.Vec Bit n → V.Vec Bit (count ps + n)
join [] n (tt , bs) = bs
join ((Base.tri-mid , Base.tri-mid) ∷ ps) n ((b , ts) , bs) = b V.∷ join ps n (ts , bs)
join ((Base.tri-low , Base.tri-low) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-low , Base.tri-mid) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-low , Base.tri-high) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-mid , Base.tri-low) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-mid , Base.tri-high) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-high , Base.tri-low) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-high , Base.tri-mid) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)
join ((Base.tri-high , Base.tri-high) ∷ ps) n ((tt , ts) , bs) = join ps n (ts , bs)

-- Explicitly inspect the recursive split; do not assume its result
-- is definitionally a constructor at an arbitrary phase.
reopenExact : ∀ ps n bs → join ps n (split ps n bs) ≡ bs
reopenExact [] n bs = refl
reopenExact ((Base.tri-mid , Base.tri-mid) ∷ ps) n (b V.∷ bs) with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = cong (b V.∷_) eq
reopenExact ((Base.tri-low , Base.tri-low) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-low , Base.tri-mid) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-low , Base.tri-high) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-mid , Base.tri-low) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-mid , Base.tri-high) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-high , Base.tri-low) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-high , Base.tri-mid) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq
reopenExact ((Base.tri-high , Base.tri-high) ∷ ps) n bs with split ps n bs | reopenExact ps n bs
... | ts , rest | eq = eq

codec : ∀ ps n → P.DependentExactRecoverableProjection
  (V.Vec Bit (count ps + n)) (Tags ps)
codec ps n = P.dependentExactRecoverableProjection
  (λ _ → V.Vec Bit n)
  (λ bs → proj₁ (split ps n bs))
  (λ bs → proj₂ (split ps n bs))
  (λ tags rest → join ps n (tags , rest))
  (reopenExact ps n)

-- The full actual raw chart, including its original reference.
phases : ∀ {n} → R.Source n → List Phase
phases s with R.raw s
... | H.four a b c d = S.phaseRaw a ∷ S.phaseRaw b ∷ S.phaseRaw c ∷ S.phaseRaw d ∷ []

record Budget {n} (s : R.Source n) : Set where
  constructor budget
  field hiddenWidth : Nat
        exactWidth : count (phases s) + hiddenWidth ≡ capacity (relative (R.displacement s))

admitBudget : ∀ {n} (s : R.Source n) → Maybe (Budget s)
admitBudget s with (count (phases s) + (capacity (relative (R.displacement s)) ∸ count (phases s))) ≟ capacity (relative (R.displacement s))
... | yes eq = just (budget (capacity (relative (R.displacement s)) ∸ count (phases s)) eq)
... | no _ = nothing

-- A native exact bounded receiver. An admitted budget is a witness,
-- and the original centre tags remain in the actual source receipt.
-- No universal guard success or group action on labels is assumed.
decodeLabel : ∀ {n} (s : R.Source n) (b : Budget s) →
  V.Vec Bit (capacity (relative (R.displacement s))) →
  Tags (phases s) × V.Vec Bit (Budget.hiddenWidth b)
decodeLabel s b bits = split (phases s) (Budget.hiddenWidth b)
  (subst (V.Vec Bit) (sym (Budget.exactWidth b)) bits)


-- Conversely every admitted visible/dormant pair is represented.
splitJoin : ∀ ps n tags rest → split ps n (join ps n (tags , rest)) ≡ (tags , rest)
splitJoin [] n tt rest = refl
splitJoin ((Base.tri-mid , Base.tri-mid) ∷ ps) n (b , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-low , Base.tri-low) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-low , Base.tri-mid) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-low , Base.tri-high) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-mid , Base.tri-low) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-mid , Base.tri-high) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-high , Base.tri-low) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-high , Base.tri-mid) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl
splitJoin ((Base.tri-high , Base.tri-high) ∷ ps) n (tt , ts) rest
  rewrite splitJoin ps n ts rest = refl

encodeLabel : ∀ {n} (s : R.Source n) (b : Budget s) →
  Tags (phases s) × V.Vec Bit (Budget.hiddenWidth b) →
  V.Vec Bit (capacity (relative (R.displacement s)))
encodeLabel s b t = subst (V.Vec Bit) (Budget.exactWidth b)
  (join (phases s) (Budget.hiddenWidth b) t)

castCancel : ∀ {m n : Nat} (eq : m ≡ n) (bs : V.Vec Bit n) →
  subst (V.Vec Bit) eq (subst (V.Vec Bit) (sym eq) bs) ≡ bs
castCancel refl bs = refl

encodeDecodeLabel : ∀ {n} (s : R.Source n) (b : Budget s) bits →
  encodeLabel s b (decodeLabel s b bits) ≡ bits
encodeDecodeLabel s b bits =
  trans (cong (subst (V.Vec Bit) (Budget.exactWidth b))
    (reopenExact (phases s) (Budget.hiddenWidth b)
      (subst (V.Vec Bit) (sym (Budget.exactWidth b)) bits)))
    (castCancel (Budget.exactWidth b) bits)

decodeEncodeLabel : ∀ {n} (s : R.Source n) (b : Budget s) tags rest →
  decodeLabel s b (encodeLabel s b (tags , rest)) ≡ (tags , rest)
decodeEncodeLabel s b tags rest =
  trans (cong (split (phases s) (Budget.hiddenWidth b))
    (castCancel (sym (Budget.exactWidth b))
      (join (phases s) (Budget.hiddenWidth b) (tags , rest))))
    (splitJoin (phases s) (Budget.hiddenWidth b) tags rest)

-- Consume the literal original four dependent tags in their order.
sourceTags : ∀ {n} (s : R.Source n) → Tags (phases s)
sourceTags (R.source h v c tags w) with R.rawFour v c | tags
... | H.four i j k l | R.tags a b d e = a , (b , (d , (e , tt)))

-- Complete native budgeted encoding of an existing source, with
-- the missing bits supplied by the retained original reservoir.
encodeSource : ∀ {n} (s : R.Source n) (b : Budget s) →
  V.Vec Bit (Budget.hiddenWidth b) →
  V.Vec Bit (capacity (relative (R.displacement s)))
encodeSource s b rest = encodeLabel s b (sourceTags s , rest)

sourceReopens : ∀ {n} (s : R.Source n) (b : Budget s) rest →
  decodeLabel s b (encodeSource s b rest) ≡ (sourceTags s , rest)
sourceReopens s b rest = decodeEncodeLabel s b (sourceTags s) rest
