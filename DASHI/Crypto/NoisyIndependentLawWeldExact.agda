module DASHI.Crypto.NoisyIndependentLawWeldExact where

-- Independent finite factors are sufficient for the joint transport
-- premise, but independence must be established for the actual law.
-- This is an equality of supplied weights, not a sampler or inverter.
open import DASHI.Core.Prelude
open import Data.List.Base using (map)
import Data.List.Relation.Binary.Permutation.Propositional as Perm
import DASHI.Crypto.MLWEKeyStateResidualExact as K
import DASHI.Crypto.NoisyResidualChartTransportExact as C
import DASHI.Crypto.NoisyJointLawTransportExact as J
import DASHI.Mathematics.NumberTheory.FiniteWeightedReindexExact as R

module Independent {A B : K.NoisyLinearKeyState} (chart : C.Chart A B) where
  module Joint = J.JointChart chart

  productWeight : (K.Secret A → Nat) → (K.Error A → Nat) → Joint.Source → Nat
  productWeight s e (x , y) = s x * e y

  targetWeight : (K.Secret B → Nat) → (K.Error B → Nat) → Joint.Target → Nat
  targetWeight s e (x , y) = s x * e y

  productAgreement :
    (s : K.Secret A → Nat) (e : K.Error A → Nat)
    (s' : K.Secret B → Nat) (e' : K.Error B → Nat) →
    (∀ x → s x ≡ s' (C.secret chart x)) →
    (∀ y → e y ≡ e' (C.error chart y)) →
    ∀ z → productWeight s e z ≡ targetWeight s' e' (Joint.jointMap z)
  productAgreement s e s' e' hs he (x , y) = cong₂ _*_ (hs x) (he y)

  independentPublicEvent :
    (s : K.Secret A → Nat) (e : K.Error A → Nat)
    (s' : K.Secret B → Nat) (e' : K.Error B → Nat)
    (xs : List Joint.Source) {ys : List Joint.Target} →
    (∀ x → s x ≡ s' (C.secret chart x)) →
    (∀ y → e y ≡ e' (C.error chart y)) →
    map Joint.jointMap xs Perm.↭ ys →
    (event : K.Public B → Bool) →
    J.eventMass (productWeight s e)
      (λ x → event (C.pubMap chart (Joint.sourcePublic x))) xs ≡
    J.eventMass (targetWeight s' e')
      (λ y → event (Joint.targetPublic y)) ys
  independentPublicEvent s e s' e' xs hs he p event =
    Joint.publicEventTransport (productWeight s e) (targetWeight s' e')
      xs (productAgreement s e s' e' hs he) p event

  independentTotal :
    (s : K.Secret A → Nat) (e : K.Error A → Nat)
    (s' : K.Secret B → Nat) (e' : K.Error B → Nat)
    (xs : List Joint.Source) {ys : List Joint.Target} →
    (∀ x → s x ≡ s' (C.secret chart x)) →
    (∀ y → e y ≡ e' (C.error chart y)) →
    map Joint.jointMap xs Perm.↭ ys →
    R.foldNat (productWeight s e) xs ≡ R.foldNat (targetWeight s' e') ys
  independentTotal s e s' e' xs hs he p =
    Joint.totalTransport (productWeight s e) (targetWeight s' e') xs
      (productAgreement s e s' e' hs he) p

-- A common positive scaling of unnormalized finite weights changes
-- no normalized probability. The proofs do not require division.
scaleFold : ∀ {A : Set} (k : Nat) (w : A → Nat) (xs : List A) →
  R.foldNat (λ x → k * w x) xs ≡ k * R.foldNat w xs
scaleFold k w [] = sym (*-zeroʳ k)
scaleFold k w (x ∷ xs) =
  trans (cong (k * w x +_) (scaleFold k w xs))
    (sym (*-distribˡ-+ k (w x) (R.foldNat w xs)))

scaleTerm : ∀ {A : Set} (k : Nat) (w : A → Nat) (p : A → Bool) x →
  J.eventTerm (λ y → k * w y) p x ≡ k * J.eventTerm w p x
scaleTerm k w p x with p x
... | true = refl
... | false = sym (*-zeroʳ k)

scaleEvent : ∀ {A : Set} (k : Nat) (w : A → Nat) (p : A → Bool) xs →
  J.eventMass (λ x → k * w x) p xs ≡ k * J.eventMass w p xs
scaleEvent k w p xs =
  trans (R.foldPointwise (J.eventTerm (λ x → k * w x) p)
    (λ x → k * J.eventTerm w p x) xs (scaleTerm k w p))
    (scaleFold k (J.eventTerm w p) xs)

crossScale : ∀ k a b → a * (k * b) ≡ (k * a) * b
crossScale k a b =
  trans (sym (*-assoc a k b)) (cong (_* b) (*-comm a k))

normalizedScale : ∀ {A : Set} (k : Nat) (w : A → Nat) (p : A → Bool) xs →
  J.eventMass w p xs * R.foldNat (λ x → k * w x) xs ≡
  J.eventMass (λ x → k * w x) p xs * R.foldNat w xs
normalizedScale k w p xs rewrite scaleFold k w xs | scaleEvent k w p xs =
  crossScale k (J.eventMass w p xs) (R.foldNat w xs)
