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
