module DASHI.Mathematics.SudokuBoxJointCoefficient where

open import DASHI.Core.Prelude
import DASHI.Mathematics.SudokuIndexedCarrier as I

-- The actual joint key of a single box consists of row-digit and
-- column-digit markers. Unlike a whole-band key, it is injective on
-- local exact covers: the box-digit fibre selects each digit at most once.
module Box (n : Nat) (b : I.Coord n) where
  RowMarker : (I.Candidate n → Set) → I.Coord n → I.Coord n → Set
  RowMarker S r d = Σ (I.Coord n) (λ c → S (r , c , d))

  ColMarker : (I.Candidate n → Set) → I.Coord n → I.Coord n → Set
  ColMarker S c d = Σ (I.Coord n) (λ r → S (r , c , d))

  record Local (S : I.Candidate n → Set) : Set where
    field
      inBox : ∀ {r c d} → S (r , c , d) → I.boxOf r c ≡ b
      uniqueDigit : ∀ {r c r′ c′ d} →
        S (r , c , d) → S (r′ , c′ , d) →
        (r , c , d) ≡ (r′ , c′ , d)
  open Local

  -- The two positive markers are the actual inverse coordinates.
  -- They must originate in this same local relation; marginal support
  -- from different box covers is not a valid joint key.
  intersectMarkers : ∀ {S r c d} → Local S →
    RowMarker S r d → ColMarker S c d → S (r , c , d)
  intersectMarkers local (c′ , row) (r′ , col)
    with uniqueDigit local row col
  ... | refl = row

  keyForward : ∀ {S T} → Local T →
    (∀ r d → RowMarker S r d → RowMarker T r d) →
    (∀ c d → ColMarker S c d → ColMarker T c d) →
    ∀ {r c d} → S (r , c , d) → T (r , c , d)
  keyForward local rows cols {r} {c} {d} selected =
    intersectMarkers local (rows r d (c , selected)) (cols c d (r , selected))

  -- Literal joint-key equality gives pointwise equality of selected
  -- candidates. No proof irrelevance/function extensionality needed.
  keyBackward : ∀ {S T} → Local S →
    (∀ r d → RowMarker T r d → RowMarker S r d) →
    (∀ c d → ColMarker T c d → ColMarker S c d) →
    ∀ {r c d} → T (r , c , d) → S (r , c , d)
  keyBackward = keyForward

  -- On the finite Boolean carrier, this pays the injectivity needed
  -- for coefficient 0/1. Existence is checked separately: for each
  -- uncovered digit both markers must be unique, their intersection
  -- must be live, cells must be occupied exactly once, and no extra
  -- marker is allowed. The native decoder implements those tests.

-- Exact line filtering: a global witness supplies an actual compatible
-- line tuple. Retain a local key only when it has such a witness.
-- The box row/column mask complement receiver provides LineWitness
-- on the concrete finite carrier. Repeated application cannot remove
-- any restriction of a global cover.
module LineFilter (Key : Set) (Allowed : Key → Set)
                  (LineWitness : Key → Set) where
  Retained : Key → Set
  Retained k = Allowed k × LineWitness k

  keepGlobal : ∀ {k} → Allowed k → LineWitness k → Retained k
  keepGlobal a w = a , w

  forgetFilter : ∀ {k} → Retained k → Allowed k
  forgetFilter = proj₁

-- The full line complement completeness and simultaneous finite
-- fixed-point simulation remain the concrete native/kernel weld.
