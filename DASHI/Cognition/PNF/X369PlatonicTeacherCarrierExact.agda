module DASHI.Cognition.PNF.X369PlatonicTeacherCarrierExact where

-- Source contracts: Huh/Cheung/Wang/Isola (ICML 2024);
-- Balestriero/LeCun (arXiv:2610.39302, 2026);
-- Cheng/Liu/Yau/Ré (Plato's Key, 2026-11-25);
-- Koepke/Zverev/Ginosar/Efros (arXiv:2604.18572).
-- Original Leech-LILA: Anatolii Kornienko, DOI 10.5281/zenodo.18784424.
-- DASHI extension: typed section/consumer and coverage weld, NOT a
-- kernel proof of the source spectral or statistical theorems.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.String using (String)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as F
import DASHI.Cognition.PNF.X369JointIndexedConsumerClosureExact as Joint
import DASHI.Core.PredicatePullbackLatticeExact as Pred
import DASHI.Core.SectionedProjectionProvenanceBridgeExact as Sectioned
open import Agda.Builtin.Sigma using (Σ)

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

-- Indexed charts are not assumed to be full teacher equivalences.
-- A section guarantees common-carrier recovery, not teacher recovery.
Chart : Set → Set → Set₁
Chart = Sectioned.SectionedProjection

transport : ∀ {A B Z : Set} → Chart A Z → Chart B Z → A → B
transport a b x = Sectioned.representative b (Sectioned.project a x)

triangle : ∀ {A B C Z : Set} (a : Chart A Z) (b : Chart B Z)
  (c : Chart C Z) (x : A) →
  transport b c (transport a b x) ≡ transport a c x
triangle a b c x =
  F.cong (Sectioned.representative c) (Sectioned.section b (Sectioned.project a x))

-- If a source consumer distinguishes a collapsed fibre, no single
-- shared-carrier consumer can reconstruct both values.
collisionRefutes : ∀ {H Z O : Set} (c : Chart H Z)
  (observe : H → O) (x y : H) →
  Sectioned.project c x ≡ Sectioned.project c y →
  (observe x ≡ observe y → ⊥) →
  (read : Z → O) → ((h : H) → read (Sectioned.project c h) ≡ observe h) → ⊥
collisionRefutes c observe x y same different read faithful =
  different (trans (sym (faithful x))
    (trans (F.cong read same) (faithful y)))

-- Model/revision, position and semantic-source identities are independent
-- context fields, not scalar confidence or automatically licensed truth.
record TeacherContext : Set where
  constructor context
  field
    model revision tokenizer layer head position source consumer : String

module RetainedTeacher (H C U O : Set)
  (encode : H → C) (decode : C → H)
  (section : (h : H) → decode (encode h) ≡ h)
  (step : U → H × TeacherContext → H × TeacherContext)
  (observe : U → H × TeacherContext → O) where
  module Reuse = Joint.Retained H C TeacherContext U O
    encode decode section step observe

  -- No new arbitrary-word theorem; use the original jointly indexed one.
  reducedFuture :
    {Q : Set} (chart : H × TeacherContext → Q) →
    ((u : U) (x y : H × TeacherContext) → chart x ≡ chart y →
      observe u x ≡ observe u y) →
    ((u : U) (x y : H × TeacherContext) → chart x ≡ chart y →
      chart (step u x) ≡ chart (step u y)) →
    (x y : H × TeacherContext) → chart x ≡ chart y →
    F.TraceEquivalent step observe x y
  reducedFuture = Reuse.reducedFuture

-- PNF coverage pulls back on the common carrier and preserves joins.
coveragePullback : ∀ {Fine Z : Set} (p : Fine → Z)
  (a b : Pred.Predicate Z) (x : Fine) →
  Pred.pullbackPredicate p (Pred._⊔p_ a b) x ≡
  Pred._⊔p_ (Pred.pullbackPredicate p a) (Pred.pullbackPredicate p b) x
coveragePullback = Pred.pullbackPreservesJoin

-- Teacher selection does not erase a conflict between actual outputs.
-- A context-free answer cannot equal two distinct teacher answers.
conflictRefutesUniversalAnswer : ∀ {O : Set} (a b answer : O) →
  (a ≡ b → ⊥) → answer ≡ a → answer ≡ b → ⊥
conflictRefutesUniversalAnswer a b answer different pa pb =
  different (trans (sym pa) pb)

-- Coverage is witnessed per demand, not by a teacher count or top-k.
record Covered (Demand Teacher : Set) (supports : Teacher → Demand → Set) : Set where
  field
    choose : Demand → Teacher
    witness : (d : Demand) → supports (choose d) d

-- Balestriero/LeCun section 2.1: logical pullback of population optima.
-- The spectral uniqueness premise comes from the source whitened MSE/
-- Ky Fan argument; no claim to have proved that premise here.
module SharedPositiveOptima
  (Embedding Rotation : Set)
  (act : Rotation → Embedding → Embedding)
  (worldOptimal : Embedding → Set)
  (uniqueUpToRotation : (a b : Embedding) →
    worldOptimal a → worldOptimal b →
    Σ Rotation (λ r → act r a ≡ b)) where

  agreeAfterPullback :
    ∀ {A B : Set} (pullA : A → Embedding) (pullB : B → Embedding)
    (optimalA : A → Set) (optimalB : B → Set) →
    ((a : A) → optimalA a → worldOptimal (pullA a)) →
    ((b : B) → optimalB b → worldOptimal (pullB b)) →
    (a : A) (b : B) → optimalA a → optimalB b →
    Σ Rotation (λ r → act r (pullA a) ≡ pullB b)
  agreeAfterPullback pullA pullB optimalA optimalB preserveA preserveB a b pa pb =
    uniqueUpToRotation (pullA a) (pullB b) (preserveA a pa) (preserveB b pb)


-- 15 December: concrete signed three-coordinate JEPA regression.
-- The positive-pair spectral calculation is independently checked by
-- scripts/check_jepa_consumer_cut.py. This is the original finite
-- action/consumer receiver, not a proof of the real-valued spectrum.
open import Agda.Builtin.Nat using (Nat; zero; suc)

module SignedFutureCut where
  record State : Set where
    constructor state
    field
      a b c : Bool

  open State

  swap : State → State
  swap (state x y z) = state z y x

  read : State → Bool
  read = c

  spectral : State → Bool × Bool
  spectral s = a s , b s

  retained : State → Bool × Bool
  retained s = a s , c s

  next : Bool × Bool → Bool × Bool
  next (x , z) = z , x

  forwardSquare : (s : State) → retained (swap s) ≡ next (retained s)
  forwardSquare (state x y z) = refl

  currentRead : (s : State) → read s ≡ proj₂ (retained s)
  currentRead s = refl

  backwardCurrent : (s : State) → read (swap s) ≡ a s
  backwardCurrent (state x y z) = refl

  different : true ≡ false → ⊥
  different ()

  spectralCollision : spectral (state true true true) ≡
                      spectral (state true true false)
  spectralCollision = refl

  spectralLosesRead : read (state true true true) ≡
                      read (state true true false) → ⊥
  spectralLosesRead = different

  delayedCollision : read (state true true true) ≡
                     read (state false true true)
  delayedCollision = refl

  delayedLosesRead : read (swap (state true true true)) ≡
                     read (swap (state false true true)) → ⊥
  delayedLosesRead = different

  futureAt : Nat → State → Bool
  futureAt zero s = read s
  futureAt (suc n) s = futureAt n (swap s)

  pairCong : ∀ {x y z w : Bool} → x ≡ y → z ≡ w →
             (x , z) ≡ (y , w)
  pairCong refl refl = refl

  swapPreserves : ∀ {s t : State} → retained s ≡ retained t →
                  retained (swap s) ≡ retained (swap t)
  swapPreserves {s} {t} p =
    trans (forwardSquare s) (trans (F.cong next p) (sym (forwardSquare t)))

  allFuture : (n : Nat) → ∀ {s t : State} → retained s ≡ retained t →
              futureAt n s ≡ futureAt n t
  allFuture zero p = F.cong proj₂ p
  allFuture (suc n) p = allFuture n (swapPreserves p)

  backwardTwo : (s t : State) →
                read s ≡ read t → read (swap s) ≡ read (swap t) →
                retained s ≡ retained t
  backwardTwo (state x y z) (state u v w) now later = pairCong later now

  -- Necessity: any sufficient carrier must separate both signs, not b.
  least : ∀ {Z : Set} (q : State → Z)
          (decode : Z → Bool) (advance : Z → Z) →
          ((s : State) → decode (q s) ≡ read s) →
          ((s : State) → q (swap s) ≡ advance (q s)) →
          (s t : State) → q s ≡ q t → retained s ≡ retained t
  least q decode advance paysRead paysStep s t p =
    backwardTwo s t
      (trans (sym (paysRead s)) (trans (F.cong decode p) (paysRead t)))
      (trans (sym (paysRead (swap s)))
        (trans (F.cong decode
          (trans (paysStep s)
            (trans (F.cong advance p) (sym (paysStep t)))))
          (paysRead (swap t))))
