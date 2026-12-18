module DASHI.Mathematics.SudokuIndexedCarrier where

open import DASHI.Core.Prelude
open import Data.Fin using (Fin)
import DASHI.Mathematics.SudokuExactCoverContraction as Contraction

-- Each row, column and digit is two radix-order coordinates.
-- For order 3 the candidate carrier is literally six ternary coordinates.
Coord : Nat → Set
Coord n = Fin n × Fin n

Candidate : Nat → Set
Candidate n = Coord n × Coord n × Coord n

data Constraint (n : Nat) : Set where
  cell : Coord n → Coord n → Constraint n
  rowDigit : Coord n → Coord n → Constraint n
  colDigit : Coord n → Coord n → Constraint n
  boxDigit : Coord n → Coord n → Constraint n

boxOf : ∀ {n} → Coord n → Coord n → Coord n
boxOf (r , _) (c , _) = r , c

data Incident {n : Nat} : Candidate n → Constraint n → Set where
  inCell : ∀ r c d → Incident (r , c , d) (cell r c)
  inRow : ∀ r c d → Incident (r , c , d) (rowDigit r d)
  inCol : ∀ r c d → Incident (r , c , d) (colDigit c d)
  inBox : ∀ r c d → Incident (r , c , d) (boxDigit (boxOf r c) d)

module SudokuCover (n : Nat) =
  Contraction.Cover (Candidate n) (Constraint n) Incident

-- An exact cover has a selected digit in each cell, and it is unique.
cellDigit : ∀ {n S} → SudokuCover.ExactCover n S →
  (r c : Coord n) → Σ (Coord n) (λ d → S (r , c , d))
cellDigit {n} cover r c with SudokuCover.covers n cover (cell r c)
... | .(r , c , d) , selected , inCell .r .c d = d , selected

cellDigitUnique : ∀ {n S} → SudokuCover.ExactCover n S →
  (r c d e : Coord n) → S (r , c , d) → S (r , c , e) → d ≡ e
cellDigitUnique {n} cover r c d e sd se =
  cong (λ x → proj₂ (proj₂ x))
    (SudokuCover.unique n cover sd (inCell r c d) se (inCell r c e))
