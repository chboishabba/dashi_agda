module DASHI.Geology.HaliteReactionExtentConsumerExact where

-- The original halite dissolution / precipitation source owns the
-- 1:1:1 stoichiometry. This is its closed-compartment signed-extent
-- algebra, not a new solubility/rate law or a complete natural brine.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Rational.Base using (ℚ; _+_; _-_; -_)
open import Data.Rational.Tactic.RingSolver using (solve)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂)
import DASHI.Geology.SaltConservationSpineExact as Source
import DASHI.Geology.SaltGeochemistryExact as Salt
import DASHI.Chemistry.TransitionKernel as Chem

record Inventory : Set where
  constructor inventory
  field
    solidNaCl aqueousNa aqueousCl : ℚ
open Inventory

step : Inventory → ℚ → Inventory
step (inventory h n c) extent = inventory (h - extent) (n + extent) (c + extent)

totalNa totalCl charge : Inventory → ℚ
totalNa x = solidNaCl x + aqueousNa x
totalCl x = solidNaCl x + aqueousCl x
charge x = aqueousNa x - aqueousCl x

naConserved : (x : Inventory) (e : ℚ) → totalNa (step x e) ≡ totalNa x
naConserved (inventory h n c) e = solve (h ∷ n ∷ c ∷ e ∷ [])

clConserved : (x : Inventory) (e : ℚ) → totalCl (step x e) ≡ totalCl x
clConserved (inventory h n c) e = solve (h ∷ n ∷ c ∷ e ∷ [])

chargeConserved : (x : Inventory) (e : ℚ) → charge (step x e) ≡ charge x
chargeConserved (inventory h n c) e = solve (h ∷ n ∷ c ∷ e ∷ [])

inventoryCong : ∀ {h h′ n n′ c c′ : ℚ} →
  h ≡ h′ → n ≡ n′ → c ≡ c′ → inventory h n c ≡ inventory h′ n′ c′
inventoryCong refl refl refl = refl

reverseStep : (x : Inventory) (e : ℚ) → step (step x e) (- e) ≡ x
reverseStep (inventory h n c) e = inventoryCong
  (solve (h ∷ e ∷ [])) (solve (n ∷ e ∷ [])) (solve (c ∷ e ∷ []))

composeExtent : (x : Inventory) (e f : ℚ) → step (step x e) f ≡ step x (e + f)
composeExtent (inventory h n c) e f = inventoryCong
  (solve (h ∷ e ∷ f ∷ [])) (solve (n ∷ e ∷ f ∷ [])) (solve (c ∷ e ∷ f ∷ []))

-- The lineage remains part of the state. Reopening cannot substitute
-- a different material source merely because ionic species match.
record LineageInventory (l : Salt.SaltMaterialLineage) : Set where
  constructor lineageInventory
  field
    amounts : Inventory
open LineageInventory

lineageStep : ∀ {l} → LineageInventory l → ℚ → LineageInventory l
lineageStep (lineageInventory x) e = lineageInventory (step x e)

lineageReverse : ∀ {l} (x : LineageInventory l) (e : ℚ) →
  lineageStep (lineageStep x e) (- e) ≡ x
lineageReverse (lineageInventory x) e = cong lineageInventory (reverseStep x e)

-- Same canonical reaction objects, not a substitute reaction database.
dissolution precipitation : Chem.Transition
dissolution = Source.canonicalHaliteDissolution
precipitation = Source.canonicalHalitePrecipitation

-- Physical admission (nonnegative inventories, activity and rate)
-- remains the actual source condition, not a consequence of signed algebra.
