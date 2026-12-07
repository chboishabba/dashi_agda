module DASHI.Physics.YangMills.BalabanTerminalRootWitnessChargeExact where

-- P.80 finite rational charge algebra. Uses the existing physical fibre sum.
-- Root list must enumerate distinct selected terminal roots in the analytic
-- application. Positivity, overlap geometry and exponential moments are
-- separate original Wilson premises, not postulates or machine receipts.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (length)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_)
import Data.Rational.Properties as P
import Data.Rational.Tactic.RingSolver as Ring
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans; subst)
import DASHI.Physics.YangMills.BalabanPhysicalBlockFibreSumsExact as S
import DASHI.Physics.YangMills.BalabanP33EffectiveSchurGapStepExact as Schur
open import DASHI.Physics.YangMills.CompactLieProofLevel using (ProofLevel; conditional)

sumMono : ∀ {A : Set} (as : List A) (f g : A → ℚ) →
  (∀ a → f a ≤ g a) → S.sumRational as f ≤ S.sumRational as g
sumMono [] f g le = P.≤-refl
sumMono (a ∷ as) f g le = P.+-mono-≤ (le a) (sumMono as f g le)

sumAdd : ∀ {A : Set} (as : List A) (f g : A → ℚ) →
  S.sumRational as (λ a → f a + g a) ≡ S.sumRational as f + S.sumRational as g
sumAdd [] f g = sym (P.+-identityˡ 0ℚ)
sumAdd (a ∷ as) f g rewrite sumAdd as f g =
  Ring.solve-∀ (f a) (g a) (S.sumRational as f) (S.sumRational as g)

sumConstant : ∀ {A : Set} (as : List A) c →
  S.sumRational as (λ _ → c) ≡ S.natAsRational (length as) * c
sumConstant [] c = sym (P.*-zeroˡ c)
sumConstant (a ∷ as) c rewrite sumConstant as c =
  Ring.solve-∀ c (S.natAsRational (length as))

sumSwap : ∀ {A B : Set} (as : List A) (bs : List B) (f : A → B → ℚ) →
  S.sumRational as (λ a → S.sumRational bs (f a)) ≡
  S.sumRational bs (λ b → S.sumRational as (λ a → f a b))
sumSwap [] bs f = sym (trans (sumConstant bs 0ℚ) (P.*-zeroʳ _))
sumSwap (a ∷ as) bs f rewrite sumSwap as bs f =
  sym (sumAdd bs (f a) (λ b → S.sumRational as (λ r → f r b)))

-- The actual selected rows are normalized by their source row-mass cap.
-- This is the column charge seen by a fine plaquette, before division by D.
columnCharge : ∀ {R P : Set} → List R → (R → P → ℚ) → P → ℚ
columnCharge roots w p = S.sumRational roots (λ r → w r p)

rowCharge : ∀ {R P : Set} → List P → (R → P → ℚ) → (P → ℚ) → R → ℚ
rowCharge ps w x r = S.sumRational ps (λ p → w r p * x p)

chargeInterchange : ∀ {R P : Set} (rs : List R) (ps : List P) w x →
  S.sumRational rs (rowCharge ps w x) ≡
  S.sumRational ps (λ p → columnCharge rs w p * x p)
chargeInterchange rs ps w x =
  trans (sumSwap rs ps (λ r p → w r p * x p))
    (S.sumRationalCong ps _ _ (λ p →
      trans (S.sumRationalCong rs _ _ (λ r → P.*-comm (w r p) (x p)))
        (trans (S.sumRationalScale (x p) rs (λ r → w r p))
          (P.*-comm (x p) (columnCharge rs w p)))))

-- Selected root thresholds imply a lower bound on total fine charge.
selectedThresholdCharge : ∀ {R P : Set} (rs : List R) (ps : List P) w x u →
  (∀ r → u ≤ rowCharge ps w x r) →
  S.natAsRational (length rs) * u ≤
  S.sumRational ps (λ p → columnCharge rs w p * x p)
selectedThresholdCharge rs ps w x u le =
  subst (λ lower → lower ≤ S.sumRational ps (λ p → columnCharge rs w p * x p))
    (sumConstant rs u)
    (subst (λ upper → S.sumRational rs (λ _ → u) ≤ upper)
      (chargeInterchange rs ps w x) (sumMono rs (λ _ → u) (rowCharge ps w x) le))

-- One per root with normalized row mass at most one implies total mass at
-- most the number of roots. Column overlap is geometrically supplied by §35.
selectedRowMassBudget : ∀ {R P : Set} (rs : List R) (ps : List P) w →
  (∀ r → S.sumRational ps (w r) ≤ 1ℚ) →
  S.sumRational ps (columnCharge rs w) ≤ S.natAsRational (length rs) * 1ℚ
selectedRowMassBudget rs ps w le =
  subst (λ upper → S.sumRational ps (columnCharge rs w) ≤ upper)
    (sumConstant rs 1ℚ)
    (subst (λ lower → lower ≤ S.sumRational rs (λ _ → 1ℚ))
      (sumSwap rs ps w) (sumMono rs (λ r → S.sumRational ps (w r)) (λ _ → 1ℚ) le))

-- A nonnegative fine energy and a column overlap cap D bound the same charge.
columnEnergyBudget : ∀ {R P : Set} (rs : List R) (ps : List P) w x D →
  (∀ p → 0ℚ ≤ x p) → (∀ p → columnCharge rs w p ≤ D) →
  S.sumRational ps (λ p → columnCharge rs w p * x p) ≤ D * S.sumRational ps x
columnEnergyBudget rs ps w x D nonneg cap =
  subst (λ upper → S.sumRational ps (λ p → columnCharge rs w p * x p) ≤ upper)
    (S.sumRationalScale D ps x)
    (sumMono ps _ _ (λ p →
      subst (λ lower → lower ≤ D * x p) (P.*-comm (x p) (columnCharge rs w p))
        (subst (λ upper → x p * columnCharge rs w p ≤ upper) (P.*-comm (x p) D)
          (Schur.scaleNonnegativeLeft (x p) (nonneg p) (cap p)))))

-- Pending local Agda replay; do not mark machineChecked.
terminalRootChargeLevel : ProofLevel
terminalRootChargeLevel = conditional
