module DASHI.Core.FactorsThroughCompletenessExact where

-- Attribution: Giacobazzi, Ranzato, Scozzari, Making Abstract
-- Interpretations Complete, JACM 47(2), 2000, doi:10.1145/333979.333989.
-- Almeida, Goulet-Ouellet, Klima, What makes a Stone topological
-- algebra profinite, Algebra universalis 84, 2023,
-- doi:10.1007/s00012-023-00804-w, Lemma 3.1 and Remark 3.2.
-- Restricted constructive pointwise/direct-image partition crosswalk,
-- NOT unrestricted abstract domains, fixpoint completeness or a Stone
-- topological theorem. Reuse the canonical inquiry and context owners.

open import DASHI.Core.Prelude using
  (_≡_; refl; cong; sym; trans; Σ; _×_; _,_; ⊤; tt; List)
import DASHI.Core.QueryFactorisationSufficiency as Q
import DASHI.Core.SectionedProjectionProvenanceBridgeExact as S
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ResidualAlgebraTransportExact as T

Saturates : ∀ {A O : Set} → (A → O) → (A → Set) → A → Set
Saturates P X x = Σ _ (λ y → X y × (P y ≡ P x))

-- Observation of a direct image; avoids extensional equality of subsets.
Seen : ∀ {A O : Set} → (A → O) → (A → A) → (A → Set) → O → Set
Seen P f X o = Σ _ (λ x → X x × (P (f x) ≡ o))

PartitionComplete : ∀ {A O : Set} → (A → O) → (A → A) → Set₁
PartitionComplete {A} {O} P f =
  (X : A → Set) (o : O) → Seen P f (Saturates P X) o → Seen P f X o

-- The other inclusion is automatic from extensivity.
seenExtensive : ∀ {A O : Set} (P : A → O) (f : A → A) X o →
  Seen P f X o → Seen P f (Saturates P X) o
seenExtensive P f X o (x , (hx , eq)) =
  x , ((x , (hx , refl)) , eq)

kernelToComplete : ∀ {A O : Set} (P : A → O) (f : A → A) →
  D.ConsumerSufficient P (λ x → P (f x)) → PartitionComplete P f
kernelToComplete P f law X o (x , ((y , (hy , same)) , out)) =
  y , (hy , trans (law y x same) out)

completeToKernel : ∀ {A O : Set} (P : A → O) (f : A → A) →
  PartitionComplete P f → D.ConsumerSufficient P (λ x → P (f x))
completeToKernel P f complete x y same
  with complete (λ z → z ≡ x) (P (f y))
         (y , ((x , (refl , same)) , refl))
... | z , (eq , out) = trans (sym (cong (λ w → P (f w)) eq)) out

stepQuestions : ∀ {A O : Set} → (A → O) → (A → A) → Q.InquiryQuestionFamily A ⊤
stepQuestions {O = O} P f =
  Q.inquiryQuestionFamily (λ _ → O) (λ _ x → P (f x))

factorsToKernel : ∀ {A O : Set} (P : A → O) (f : A → A) →
  Q.FactorsThrough (stepQuestions P f) P tt →
  D.ConsumerSufficient P (λ x → P (f x))
factorsToKernel P f factor x y same =
  trans (Q.factorisation factor x)
    (trans (cong (Q.quotientAnswer factor) same)
      (sym (Q.factorisation factor y)))

factorsToComplete : ∀ {A O : Set} (P : A → O) (f : A → A) →
  Q.FactorsThrough (stepQuestions P f) P tt → PartitionComplete P f
factorsToComplete P f factor = kernelToComplete P f (factorsToKernel P f factor)

completeToFactors : ∀ {A O : Set} (p : S.SectionedProjection A O) (f : A → A) →
  PartitionComplete (S.project p) f →
  Q.FactorsThrough (stepQuestions (S.project p) f) (S.project p) tt
completeToFactors p f complete =
  Q.factorsThrough
    (λ o → S.project p (f (S.representative p o)))
    (S.fibreConstantObservableReconstructsFromSection p
      (λ x → S.project p (f x))
      (completeToKernel (S.project p) f complete))

module ContextQueries {A O U B : Set}
    (observe : A → O) (un : U → A → A) (bin : B → A → A → A) where
  module C = T.Contexts observe un bin

  questions : Q.InquiryQuestionFamily A (List C.Frame)
  questions = Q.inquiryQuestionFamily (λ _ → O) (λ fs x → observe (C.eval fs x))

  profile : A → (List C.Frame → O)
  profile x fs = observe (C.eval fs x)

  profileSufficient : Q.StaticSufficient questions profile
  profileSufficient = Q.staticSufficient
    (λ fs → Q.factorsThrough (λ code → code fs) (λ x → refl))

  sufficientToContextEq : ∀ {Srf : Set} (P : A → Srf) →
    Q.StaticSufficient questions P →
    ∀ x y → P x ≡ P y → C.ContextEq x y
  sufficientToContextEq P sufficient x y same fs =
    trans (Q.factorisation (Q.factorFor sufficient fs) x)
      (trans (cong (Q.quotientAnswer (Q.factorFor sufficient fs)) same)
        (sym (Q.factorisation (Q.factorFor sufficient fs) y)))

  contextEqToSufficient : ∀ {Srf : Set} (p : S.SectionedProjection A Srf) →
    (∀ x y → S.project p x ≡ S.project p y → C.ContextEq x y) →
    Q.StaticSufficient questions (S.project p)
  contextEqToSufficient p law = Q.staticSufficient
    (λ fs → Q.factorsThrough
      (λ o → observe (C.eval fs (S.representative p o)))
      (λ x → law x (S.representative p (S.project p x))
                   (sym (S.section p (S.project p x))) fs))

  -- Intersection of the syntactic equivalences of all observation fibres.
  -- This uses membership implications (both directions follow from equality).
  fibreTests : A → A → Set
  fibreTests x y = ∀ fs o →
    observe (C.eval fs x) ≡ o → observe (C.eval fs y) ≡ o

  contextEqToFibreTests : ∀ {x y} → C.ContextEq x y → fibreTests x y
  contextEqToFibreTests h fs o member = trans (sym (h fs)) member

  fibreTestsToContextEq : ∀ {x y} → fibreTests x y → C.ContextEq x y
  fibreTestsToContextEq {x} h fs = sym (h fs (observe (C.eval fs x)) refl)
