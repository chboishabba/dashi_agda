module DASHI.Programmes.RTXFiniteVisibilityFrontierExact where

-- Johl Brown / DASHI. A finite ordered visibility reduction, not a proof
-- of real ray geometry or floating depth ordering. Rank encodes the declared
-- finite total order of depth and primitive identity; nothing is a miss.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.List using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
import DASHI.Programmes.RTXLightTransportRefinementExact as RTX

minRank : Nat → Nat → Nat
minRank zero y = zero
minRank (suc x) zero = zero
minRank (suc x) (suc y) = suc (minRank x y)

rankComm : ∀ x y → minRank x y ≡ minRank y x
rankComm zero zero = refl
rankComm zero (suc y) = refl
rankComm (suc x) zero = refl
rankComm (suc x) (suc y) = cong suc (rankComm x y)

rankAssoc : ∀ x y z → minRank (minRank x y) z ≡ minRank x (minRank y z)
rankAssoc zero y z = refl
rankAssoc (suc x) zero z = refl
rankAssoc (suc x) (suc y) zero = refl
rankAssoc (suc x) (suc y) (suc z) = cong suc (rankAssoc x y z)

rankIdem : ∀ x → minRank x x ≡ x
rankIdem zero = refl
rankIdem (suc x) = cong suc (rankIdem x)

Hit : Set
Hit = Maybe Nat

choose : Hit → Hit → Hit
choose nothing y = y
choose (just x) nothing = just x
choose (just x) (just y) = just (minRank x y)

rightMiss : ∀ x → choose x nothing ≡ x
rightMiss nothing = refl
rightMiss (just x) = refl

chooseComm : ∀ x y → choose x y ≡ choose y x
chooseComm nothing y = sym (rightMiss y)
chooseComm (just x) nothing = refl
chooseComm (just x) (just y) = cong just (rankComm x y)

chooseAssoc : ∀ x y z → choose (choose x y) z ≡ choose x (choose y z)
chooseAssoc nothing y z = refl
chooseAssoc (just x) nothing z = refl
chooseAssoc (just x) (just y) nothing = refl
chooseAssoc (just x) (just y) (just z) = cong just (rankAssoc x y z)

chooseIdem : ∀ x → choose x x ≡ x
chooseIdem nothing = refl
chooseIdem (just x) = cong just (rankIdem x)

best : List Hit → Hit
best [] = nothing
best (x ∷ xs) = choose x (best xs)

append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

bestAppend : ∀ xs ys → best (append xs ys) ≡ choose (best xs) (best ys)
bestAppend [] ys = refl
bestAppend (x ∷ xs) ys =
  trans (cong (choose x) (bestAppend xs ys))
    (sym (chooseAssoc x (best xs) (best ys)))

data Member (x : Hit) : List Hit → Set where
  here : ∀ {xs} → Member x (x ∷ xs)
  there : ∀ {y xs} → Member x xs → Member x (y ∷ xs)

memberAbsorbs : ∀ {x xs} → Member x xs → choose x (best xs) ≡ best xs
memberAbsorbs {x} (here {xs}) =
  trans (sym (chooseAssoc x x (best xs)))
    (cong (λ h → choose h (best xs)) (chooseIdem x))
memberAbsorbs {x} (there {y} {xs} p) =
  trans (sym (chooseAssoc x y (best xs)))
    (trans (cong (λ h → choose h (best xs)) (chooseComm x y))
      (trans (chooseAssoc y x (best xs))
        (cong (choose y) (memberAbsorbs p))))

chooseAbsorbsLeft : ∀ x y → choose (choose x y) x ≡ choose x y
chooseAbsorbsLeft x y =
  trans (chooseComm (choose x y) x)
    (trans (sym (chooseAssoc x x y))
      (cong (λ h → choose h y) (chooseIdem x)))

-- A surviving old minimum is the minimum of the unchanged subset.
-- Membership is supplied by the actual unchanged winning primitive.
survivingWinner : ∀ unchanged removed →
  Member (best (append unchanged removed)) unchanged →
  best unchanged ≡ best (append unchanged removed)
survivingWinner u r witness =
  trans (sym (memberAbsorbs witness))
    (trans (cong (λ h → choose h (best u)) (bestAppend u r))
      (trans (chooseAbsorbsLeft (best u) (best r))
        (sym (bestAppend u r))))

newFromSurvivor : ∀ unchanged removed inserted →
  Member (best (append unchanged removed)) unchanged →
  best (append unchanged inserted) ≡
    choose (best (append unchanged removed)) (best inserted)
newFromSurvivor u r i witness =
  trans (bestAppend u i)
    (cong (λ h → choose h (best i)) (survivingWinner u r witness))

missLeft : ∀ x y → choose x y ≡ nothing → x ≡ nothing
missLeft nothing y p = refl
missLeft (just x) nothing ()
missLeft (just x) (just y) ()

newFromOldMiss : ∀ unchanged removed inserted →
  best (append unchanged removed) ≡ nothing →
  best (append unchanged inserted) ≡ best inserted
newFromOldMiss u r i p =
  trans (bestAppend u i)
    (cong (λ h → choose h (best i))
      (missLeft (best u) (best r) (trans (sym (bestAppend u r)) p)))

-- Actual finite reducer for a candidate list. Its application-specific
-- premise is the cone/BVH theorem: an omitted candidate is a miss.
module Filter {A : Set} (keep : A → Bool) (hit : A → Hit)
  (omittedMiss : ∀ a → keep a ≡ false → hit a ≡ nothing) where

  retain : List A → List A
  retain [] = []
  retain (x ∷ xs) with keep x
  ... | true = x ∷ retain xs
  ... | false = retain xs

  observe : List A → Hit
  observe [] = nothing
  observe (x ∷ xs) = choose (hit x) (observe xs)

  exactFilter : ∀ xs → observe (retain xs) ≡ observe xs
  exactFilter [] = refl
  exactFilter (x ∷ xs) with keep x in eq
  ... | true = cong (choose (hit x)) (exactFilter xs)
  ... | false rewrite omittedMiss x eq = exactFilter xs

  -- Instantiate the existing exact RTX owner; do not replace its quantitative
  -- owner for radiometric approximations.
  visibilityRefinement : RTX.LightTransportRefinementInterface
  visibilityRefinement =
    RTX.lightTransportRefinementInterface (List A) Hit retain observe exactFilter

  repeatedExact : ∀ n xs →
    observe (RTX.refineN visibilityRefinement n xs) ≡ observe xs
  repeatedExact = RTX.iteratedRefinementPreservesObservation visibilityRefinement

-- Outside the union of changed old/new support, a record either remains
-- unchanged or is a miss on BOTH sides. The second alternative is important
-- for deletions, new occluders, and disocclusion.
data Outside : Hit → Hit → Set where
  stable : ∀ {x y} → x ≡ y → Outside x y
  bothMiss : ∀ {x y} → x ≡ nothing → y ≡ nothing → Outside x y

outsideEqual : ∀ {x y} → Outside x y → x ≡ y
outsideEqual (stable p) = p
outsideEqual (bothMiss p q) = trans p (sym q)

data OutsideList : List Hit → List Hit → Set where
  end : OutsideList [] []
  step : ∀ {x y xs ys} → Outside x y → OutsideList xs ys →
    OutsideList (x ∷ xs) (y ∷ ys)

outsideRetains : ∀ {xs ys} → OutsideList xs ys → best xs ≡ best ys
outsideRetains end = refl
outsideRetains {x ∷ xs} {y ∷ ys} (step p ps) =
  trans (cong (λ h → choose h (best xs)) (outsideEqual p))
    (cong (choose y) (outsideRetains ps))

-- Concrete disocclusion: old nearest rank 2 is deleted; rank 9 is exposed.
oldOccluder : best (just 2 ∷ just 9 ∷ []) ≡ just 2
oldOccluder = refl
reopenedBackground : best (just 9 ∷ []) ≡ just 9
reopenedBackground = refl
