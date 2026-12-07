module DASHI.Geometry.SeaMeInItSeparatorGlueExact where

open import DASHI.Core.Prelude
import DASHI.Geometry.SeaMeInItBoundaryConditionedSearchExact as Search
import DASHI.Analysis.BlockSchurStructure as Schur

-- JMD / DASHI: a separator is the restriction of actual nodal state
-- to shared incidence. Classical domain decomposition / Schur elimination
-- is prior art; no nonlinear coercivity or contact law is inferred.
module Glue {Node State : Set}
  (left right : Node → Set)
  (boundary : Node → Set)
  (shared : ∀ n → left n → right n → boundary n) where

  Left : Set
  Left = (n : Node) → left n → State

  Right : Set
  Right = (n : Node) → right n → State

  Trace : Set
  Trace = (n : Node) → boundary n → State

  record Compatible (b : Trace) : Set where
    field
      l : Left
      r : Right
      l-trace : ∀ n (i : left n) (j : right n) →
        l n i ≡ b n (shared n i j)
      r-trace : ∀ n (i : left n) (j : right n) →
        r n j ≡ b n (shared n i j)

  open Compatible

  sharedAgreement : ∀ {b} (c : Compatible b)
    (n : Node) (i : left n) (j : right n) → l c n i ≡ r c n j
  sharedAgreement c n i j =
    trans (l-trace c n i j) (sym (r-trace c n i j))

  mismatchRefuses : ∀ {b} (c : Compatible b)
    (n : Node) (i : left n) (j : right n) →
    (l c n i ≡ r c n j → ⊥) → ⊥
  mismatchRefuses c n i j neq = neq (sharedAgreement c n i j)

  restrictGlobal : (g : Node → State) → Trace
  restrictGlobal g n _ = g n

  assembleGlobal : (g : Node → State) → Compatible (restrictGlobal g)
  assembleGlobal g = record
    { l = λ n _ → g n
    ; r = λ n _ → g n
    ; l-trace = λ n i j → refl
    ; r-trace = λ n i j → refl }

-- Exact Schur socket from the existing domain-neutral owner, not a new
-- asserted inverse. Concrete thermal FEM supplies the blocks and solve.
thermalSchurDefinition : ∀ {V : Set} (B : Schur.BlockSchurStructure V) →
  Schur.schurComplement B ≡
  Schur.subtract B (Schur.dBlock B)
    (Schur.compose B (Schur.cBlock B)
      (Schur.compose B (Schur.aInverse B) (Schur.bBlock B)))
thermalSchurDefinition B = trans (Schur.schurDefinition B)
  (cong (Schur.subtract B (Schur.dBlock B)) (Schur.crossDefinition B))
