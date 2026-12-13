module DASHI.Mathematics.Complexity.PNPOriginalHallPigeonholeExact where

-- Reuse the constructive pigeonhole owner already on master:
-- IbrahimFinitePigeonholeProducerExact uses FinProperties.pigeonhole
-- and a complete finite carrier encoding. Here the domain consists of
-- ORIGINAL required rows; the codomain is their actual neighbour columns.
-- Classical Hall / pigeonhole and Karp incidence attribution retained.
open import DASHI.Core.Prelude
import Data.Fin.Base as Fin
import Data.Fin.Properties as FinProperties
import Data.Nat.Properties as NatProperties
import DASHI.Wikimedia.IbrahimFinitePigeonholeProducerExact as PHP
import DASHI.Wikimedia.IbrahimGeneralFiniteCertificateKernelExact as Carrier
import DASHI.Mathematics.Complexity.Karp21ExactHittingTransposeExact as Karp
open import Data.Product using (proj₁; proj₂)

noFinInjection : ∀ {r c : Nat} → c < r →
  (f : Fin.Fin r → Fin.Fin c) →
  (∀ i j → f i ≡ f j → i ≡ j) → ⊥
noFinInjection {r} {c} excess f injective
  with FinProperties.pigeonhole {m = c} {n = r} excess f
... | i , j , i<j , same =
  NatProperties.<-irrefl (cong Fin.toℕ (injective i j same)) i<j

noCarrierInjection : ∀ {Column : Set} {r : Nat}
  (columns : Carrier.CompleteFiniteCarrier Column) →
  PHP.carrierSize (Carrier.allNodes columns) < r →
  (f : Fin.Fin r → Column) →
  (∀ i j → f i ≡ f j → i ≡ j) → ⊥
noCarrierInjection columns excess f injective =
  noFinInjection excess (λ i → PHP.carrierEncode columns (f i))
    (λ i j same → injective i j
      (PHP.encodedEqualityReflectsOriginal columns same))

-- A required row can choose an original selected variable. Distinct
-- rows must choose distinct variables, and each neighbour column can
-- contain at most one selected variable. A named finite carrier of
-- neighbour columns is enough; no global row/column count is needed.
requiredSubsetNoGo : ∀ {Variable Column : Set} {r : Nat}
  (columns : Carrier.CompleteFiniteCarrier Column) →
  PHP.carrierSize (Carrier.allNodes columns) < r →
  (selected : Variable → Bool) →
  (row : Fin.Fin r → Variable → Bool) →
  (column : ∀ i v → row i v ≡ true → Column) →
  (cover : ∀ i → Σ Variable (λ v → selected v ≡ true × row i v ≡ true)) →
  (rowDisjoint : ∀ i j v → row i v ≡ true → row j v ≡ true → i ≡ j) →
  (columnCapacity : ∀ i j u v (hu : row i u ≡ true) (hv : row j v ≡ true) →
    selected u ≡ true → selected v ≡ true →
    column i u hu ≡ column j v hv → u ≡ v) → ⊥
requiredSubsetNoGo columns excess selected row column cover rowDisjoint capacity =
  noCarrierInjection columns excess
    (λ i → column i (proj₁ (cover i)) (proj₂ (proj₂ (cover i))))
    (λ i j same →
      rowDisjoint i j (proj₁ (cover i))
        (proj₂ (proj₂ (cover i)))
        (trans (cong (row j) (capacity i j (proj₁ (cover i)) (proj₁ (cover j))
          (proj₂ (proj₂ (cover i))) (proj₂ (proj₂ (cover j)))
          (proj₁ (proj₂ (cover i))) (proj₁ (proj₂ (cover j))) same))
          (proj₂ (proj₂ (cover j)))))

-- Attach directly to the EXISTING Karp exact cover witness, not a new
-- Boolean flag that claims a cover. 'column' is a source-derived map
-- into the verified finite neighbour carrier, whose capacity is paid
-- by the original opposite partition constraints.
exactCoverSubsetNoGo : ∀ {Element Variable Column : Set} {r : Nat}
  (columns : Carrier.CompleteFiniteCarrier Column) →
  PHP.carrierSize (Carrier.allNodes columns) < r →
  (contains : Variable → Element → Bool) →
  (selected : Variable → Bool) →
  (rows : Fin.Fin r → Element) →
  (column : ∀ i v → contains v (rows i) ≡ true → Column) →
  Karp.ExactCover contains selected →
  (rowDisjoint : ∀ i j v → contains v (rows i) ≡ true →
    contains v (rows j) ≡ true → i ≡ j) →
  (columnCapacity : ∀ i j u v (hu : contains u (rows i) ≡ true)
    (hv : contains v (rows j) ≡ true) →
    selected u ≡ true → selected v ≡ true →
    column i u hu ≡ column j v hv → u ≡ v) → ⊥
exactCoverSubsetNoGo columns excess contains selected rows column cover disjoint capacity =
  requiredSubsetNoGo columns excess selected (λ i v → contains v (rows i))
    column (λ i → Karp.ExactlyOneIndexed.covered cover (rows i))
    disjoint capacity

-- The carrier of neighbour columns must be actually supplied from the
-- source and checked. A repeated finite orbit by itself says nothing
-- about full-code gain or SAT truth.


-- §142: the original Hall receipt may omit an outside column only
-- when a named selected blocker actually conflicts with that column.
-- The two selected contexts need not be identical; the blockers must
-- be re-established in the context using the receipt.
blockedNeighbourNoGo : ∀ {Variable Column : Set} {r : Nat}
  (columns : Carrier.CompleteFiniteCarrier Column) →
  PHP.carrierSize (Carrier.allNodes columns) < r →
  (selected : Variable → Bool) →
  (row : Fin.Fin r → Variable → Bool) →
  (right : Column → Variable → Set) →
  (inCore : Variable → Set) →
  (conflict : Variable → Variable → Set) →
  (∀ u → inCore u → selected u ≡ true) →
  (∀ u v → conflict u v → selected u ≡ true → selected v ≡ true → ⊥) →
  (∀ i v → row i v ≡ true →
    (Σ Column (λ c → right c v)) ⊎
    (Σ Variable (λ u → inCore u × conflict u v))) →
  (cover : ∀ i → Σ Variable (λ v → selected v ≡ true × row i v ≡ true)) →
  (∀ i j v → row i v ≡ true → row j v ≡ true → i ≡ j) →
  (∀ c u v → right c u → right c v →
    selected u ≡ true → selected v ≡ true → u ≡ v) → ⊥
blockedNeighbourNoGo {Variable} {Column} {r} columns excess selected row right
  inCore conflict holds exclude alternative cover disjoint capacity =
  noCarrierInjection columns excess
    (λ i → proj₁ (chosenNeighbour i))
    injective
  where
    neighbour : ∀ i v → selected v ≡ true → row i v ≡ true →
      Σ Column (λ c → right c v)
    neighbour i v sv rv with alternative i v rv
    ... | inj₁ witness = witness
    ... | inj₂ (u , cu , uv) =
      ⊥-elim (exclude u v uv (holds u cu) sv)

    chosenNeighbour : ∀ i → Σ Column (λ c → right c (proj₁ (cover i)))
    chosenNeighbour i =
      neighbour i (proj₁ (cover i)) (proj₁ (proj₂ (cover i)))
        (proj₂ (proj₂ (cover i)))

    injective : ∀ i j →
      proj₁ (chosenNeighbour i) ≡ proj₁ (chosenNeighbour j) → i ≡ j
    injective i j same =
      disjoint i j (proj₁ (cover i)) (proj₂ (proj₂ (cover i)))
        (trans (cong (row j) equalVariable) (proj₂ (proj₂ (cover j))))
      where
        equalVariable : proj₁ (cover i) ≡ proj₁ (cover j)
        equalVariable = capacity (proj₁ (chosenNeighbour i))
          (proj₁ (cover i)) (proj₁ (cover j))
          (proj₂ (chosenNeighbour i))
          (subst (λ c → right c (proj₁ (cover j))) (sym same)
            (proj₂ (chosenNeighbour j)))
          (proj₁ (proj₂ (cover i))) (proj₁ (proj₂ (cover j)))



-- Fixed-pair transfer barrier: a checked original slot/colour
-- incidence chart, not a global constraint on every original cover.
fixedPairColourNoGo : ∀ {Owner Column Colour : Set} {r : Nat}
  (colours : Carrier.CompleteFiniteCarrier Colour) →
  PHP.carrierSize (Carrier.allNodes colours) < r →
  (slot : Fin.Fin r → Owner) →
  (slotInjective : ∀ i j → slot i ≡ slot j → i ≡ j) →
  (left right : Column → Owner) →
  (pair : Owner → Owner) →
  (admitted : Column → Set) →
  (localColour : ∀ i e → admitted e → left e ≡ slot i →
    right e ≡ pair (slot i) → Colour) →
  (choose : Owner → Column) →
  (chosenAdmitted : ∀ a → admitted (choose a)) →
  (leftExact : ∀ a → left (choose a) ≡ a) →
  (rightExact : ∀ a → right (choose a) ≡ pair a) →
  (colourCapacity : ∀ i j
    (hi : admitted (choose (slot i))) (hj : admitted (choose (slot j)))
    (li : left (choose (slot i)) ≡ slot i)
    (lj : left (choose (slot j)) ≡ slot j)
    (ri : right (choose (slot i)) ≡ pair (slot i))
    (rj : right (choose (slot j)) ≡ pair (slot j)) →
    localColour i (choose (slot i)) hi li ri ≡
    localColour j (choose (slot j)) hj lj rj → slot i ≡ slot j) → ⊥
fixedPairColourNoGo colours excess slot slotInjective left right pair admitted
  localColour choose chosenAdmitted leftExact rightExact colourCapacity =
  noCarrierInjection colours excess
    (λ i → localColour i (choose (slot i)) (chosenAdmitted (slot i))
      (leftExact (slot i)) (rightExact (slot i)))
    (λ i j same → slotInjective i j
      (colourCapacity i j (chosenAdmitted (slot i)) (chosenAdmitted (slot j))
        (leftExact (slot i)) (leftExact (slot j))
        (rightExact (slot i)) (rightExact (slot j)) same))


-- A deficient original left-slot set cannot be covered entirely
-- inside the finite colour carrier, even if its right pairs change.
-- This is the source-level crossing demand used by Hall max-cut.
-- The caller supplies the actual source colour map and its capacity.
rectangleInsideNoGo : ∀ {Owner Column Colour : Set} {r : Nat}
  (colours : Carrier.CompleteFiniteCarrier Colour) →
  PHP.carrierSize (Carrier.allNodes colours) < r →
  (slot : Fin.Fin r → Owner) →
  (slotInjective : ∀ i j → slot i ≡ slot j → i ≡ j) →
  (choose : Owner → Column) →
  (admitted : Column → Set) →
  (chosenAdmitted : ∀ a → admitted (choose a)) →
  (left : Column → Owner) →
  (leftExact : ∀ a → left (choose a) ≡ a) →
  (insideColour : ∀ i e → admitted e → left e ≡ slot i → Colour) →
  (capacity : ∀ i j
    (hi : admitted (choose (slot i))) (hj : admitted (choose (slot j)))
    (li : left (choose (slot i)) ≡ slot i)
    (lj : left (choose (slot j)) ≡ slot j) →
    insideColour i (choose (slot i)) hi li ≡
    insideColour j (choose (slot j)) hj lj → slot i ≡ slot j) → ⊥
rectangleInsideNoGo colours excess slot slotInjective choose admitted
  chosenAdmitted left leftExact insideColour capacity =
  noCarrierInjection colours excess
    (λ i → insideColour i (choose (slot i)) (chosenAdmitted (slot i))
      (leftExact (slot i)))
    (λ i j eq → slotInjective i j
      (capacity i j (chosenAdmitted (slot i)) (chosenAdmitted (slot j))
        (leftExact (slot i)) (leftExact (slot j)) eq))
