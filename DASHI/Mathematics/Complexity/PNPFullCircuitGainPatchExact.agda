module DASHI.Mathematics.Complexity.PNPFullCircuitGainPatchExact where

-- Sources: Tseitin's definitional CNF extension; G122 original-source
-- gain localization and the master partial Kleene no-go owner.
-- Section103 adds the bounded self-patch argument, not a Clay proof.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- Local gate equivalence, for the shared AND DAG and Tseitin encoding.
notB : Bool → Bool
notB false = true
notB true = false

andB : Bool → Bool → Bool
andB false b = false
andB true b = b

orB : Bool → Bool → Bool
orB false b = b
orB true b = true

clauses : Bool → Bool → Bool → Bool
clauses a b z = andB (orB (notB z) a)
  (andB (orB (notB z) b) (orB z (orB (notB a) (notB b))))

gateSound : ∀ a b z → clauses a b z ≡ true → z ≡ andB a b
gateSound false false false h = refl
gateSound false false true ()
gateSound false true false h = refl
gateSound false true true ()
gateSound true false false h = refl
gateSound true false true ()
gateSound true true false ()
gateSound true true true h = refl

gateComplete : ∀ a b → clauses a b (andB a b) ≡ true
gateComplete false false = refl
gateComplete false true = refl
gateComplete true false = refl
gateComplete true true = refl

-- The patched candidate returns the unchanged fallback's child
-- witness only at the literal parent syntax.
patch : ∀ {S X : Set} → ((a b : S) → Dec (a ≡ b)) →
  (S → Maybe X) → S → S → S → Maybe X
patch eq fallback parent child source with eq source parent
... | yes refl = fallback child
... | no _ = fallback source

patchParent : ∀ {S X : Set} (eq : (a b : S) → Dec (a ≡ b))
  (fallback : S → Maybe X) (parent child : S) →
  patch eq fallback parent child parent ≡ fallback child
patchParent eq fallback parent child with eq parent parent
... | yes refl = refl
... | no ne = ⊥-elim (ne refl)

patchChild : ∀ {S X : Set} (eq : (a b : S) → Dec (a ≡ b))
  (fallback : S → Maybe X) (parent child : S) →
  ¬ (child ≡ parent) →
  patch eq fallback parent child child ≡ fallback child
patchChild eq fallback parent child ne with eq child parent
... | yes e = ⊥-elim (ne e)
... | no _ = refl

-- A successful patch cannot be a gain at the reported parent.
-- Full program quotation and resource accounting are separate.
noGainAtPatch : ∀ {S X : Set} (eq : (a b : S) → Dec (a ≡ b))
  (fallback : S → Maybe X) (parent child : S) (x : X) →
  ¬ (child ≡ parent) →
  patch eq fallback parent child parent ≡ nothing →
  patch eq fallback parent child child ≡ just x → ⊥
noGainAtPatch eq fallback parent child x ne miss hit = impossible
  (trans (sym miss) (trans (patchParent eq fallback parent child)
    (trans (sym (patchChild eq fallback parent child ne)) hit)))
  where
  impossible : nothing ≡ just x → ⊥
  impossible ()

outsidePatch : ∀ {S X : Set} (eq : (a b : S) → Dec (a ≡ b))
  (fallback : S → Maybe X) (parent child source : S) →
  ¬ (source ≡ parent) →
  patch eq fallback parent child source ≡ fallback source
outsidePatch eq fallback parent child source ne with eq source parent
... | yes e = ⊥-elim (ne e)
... | no _ = refl
