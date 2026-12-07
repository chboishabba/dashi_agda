module DASHI.Mathematics.SudokuExactCoverContraction where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ConsumerFibreRepairExact as Repair

-- Candidate and constraint carriers are arbitrary finite carriers at runtime.
-- Incidence is the cell / row-digit / column-digit / box-digit relation.
module Cover (Candidate Constraint : Set)
             (Incident : Candidate → Constraint → Set) where

  record ExactCover (Selected : Candidate → Set) : Set where
    field
      covers : (q : Constraint) → Σ Candidate
        (λ c → Selected c × Incident c q)
      unique : ∀ {c d q} → Selected c → Incident c q →
        Selected d → Incident d q → c ≡ d
  open ExactCover public

  record Residual (Allowed Fixed : Candidate → Set)
                  (Selected : Candidate → Set) : Set where
    field
      exact : ExactCover Selected
      permitted : ∀ {c} → Selected c → Allowed c
      retains : ∀ {c} → Fixed c → Selected c
  open Residual public

  -- A zero-support *uncovered* fibre cannot have an extension.
  emptyImpossible : ∀ {A F S} (q : Constraint) →
    (∀ c → A c → Incident c q → ⊥) → Residual A F S → ⊥
  emptyImpossible q empty residual with covers (exact residual) q
  ... | c , selected , incident = empty c (permitted residual selected) incident

  -- A singleton fibre determines its candidate in every completion.
  singletonForced : ∀ {A F S} (q : Constraint) (c : Candidate) →
    (∀ d → A d → Incident d q → d ≡ c) →
    Residual A F S → S c
  singletonForced q c singleton residual with covers (exact residual) q
  ... | d , selected , incident =
    subst _ (singleton d (permitted residual selected) incident) selected

  -- Selecting one candidate excludes a distinct candidate on any shared fibre.
  conflictExcluded : ∀ {S} {c d : Candidate} {q : Constraint} →
    ExactCover S → S c → Incident c q → Incident d q →
    (c ≡ d → ⊥) → S d → ⊥
  conflictExcluded cover sc ic id distinct sd =
    distinct (unique cover sc ic sd id)

  -- Support inclusion q ⊆ p on the allowed carrier. The completion must
  -- cover q by a candidate incident to p, excluding every p-only candidate.
  -- This is a joint-observer weld, e.g. Sudoku box-line locked candidates.
  includedFibreExcludesOutside :
    ∀ {A F S} (q p : Constraint) (outside : Candidate) →
    (∀ c → A c → Incident c q → Incident c p) →
    Incident outside p → (Incident outside q → ⊥) →
    Residual A F S → S outside → ⊥
  includedFibreExcludesOutside q p outside included ip notq residual so
    with covers (exact residual) q
  ... | c , selected , iq =
    notq (subst (λ d → Incident d q)
      (unique (exact residual) selected
        (included c (permitted residual selected) iq) so ip) iq)

  -- Every completion supplies a member of the branch partition.
  exhaustiveBranch : ∀ {A F S} (q : Constraint) →
    Residual A F S → Σ Candidate (λ c → A c × Incident c q × S c)
  exhaustiveBranch q residual with covers (exact residual) q
  ... | c , selected , incident = c , permitted residual selected , incident , selected

  -- Reopening: restricting to a branch is exactly adding a fixed candidate.
  addFixed : (Candidate → Set) → Candidate → Candidate → Set
  addFixed F c d = F d ⊎ (c ≡ d)

  branchForward : ∀ {A F S} {c : Candidate} →
    Residual A F S → S c → Residual A (addFixed F c) S
  branchForward residual selected = record
    { exact = exact residual
    ; permitted = permitted residual
    ; retains = λ { (inj₁ fixed) → retains residual fixed
                  ; (inj₂ equality) → subst _ equality selected }
    }

  branchBackward : ∀ {A F S} {c : Candidate} →
    Residual A (addFixed F c) S → Residual A F S × S c
  branchBackward residual =
    (record { exact = exact residual
            ; permitted = permitted residual
            ; retains = λ fixed → retains residual (inj₁ fixed) })
    , retains residual (inj₂ refl)

-- Two singleton supports have identical cardinality but different forced
-- identities. Count-only observation cannot serve a witness consumer.
singletonCount : Bool → Nat
singletonCount _ = 1

singletonIdentity : Bool → Bool
singletonIdentity b = b

distinct : true ≡ false → ⊥
distinct ()

countCollision : Descent.ConsumerNonDescentWitness singletonCount singletonIdentity
countCollision = Descent.consumerNonDescentWitness true false refl distinct

countNotSufficient : Descent.ConsumerSufficient singletonCount singletonIdentity → ⊥
countNotSufficient = Descent.nonDescentWitnessBlocksSufficiency countCollision

repairMustSeparate : ∀ {R : Set} {refine : Bool → R} →
  Repair.RefinementRepairs singletonCount refine singletonIdentity →
  refine true ≡ refine false → ⊥
repairMustSeparate repaired = Repair.refinementRepairSeparatesWitness countCollision repaired
