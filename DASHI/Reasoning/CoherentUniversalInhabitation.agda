module DASHI.Reasoning.CoherentUniversalInhabitation where

open import DASHI.Core.Prelude
import DASHI.Reasoning.TypedHyperfabricCore as H

-- Johl Brown / DASHI, ChatGPT-assisted, 13 December 2026.
-- Repository extension of TypedHyperfabricCore and GlobalAmbiguityBoundary.
-- Classical global section / inverse-limit construction, here in the
-- setoid of section CONTENT, not equality of administrative receipts.
-- No existence, uniqueness, acquisition complexity or physical gap assumed.

record SectionAgreement {V E : Set}
    {F : H.TypedHyperfabric V E}
    (x y : H.GlobalSection F) : Set where
  field
    verticesAgree : (v : V) →
      H.vertexValue x v ≡ H.vertexValue y v
    edgesAgree : (e : E) →
      H.edgeValue x e ≡ H.edgeValue y e

open SectionAgreement public

agreementRefl : ∀ {V E} {F : H.TypedHyperfabric V E}
  (x : H.GlobalSection F) → SectionAgreement x x
agreementRefl x = record
  { verticesAgree = λ _ → refl
  ; edgesAgree = λ _ → refl
  }

agreementSym : ∀ {V E} {F : H.TypedHyperfabric V E}
  {x y : H.GlobalSection F} → SectionAgreement x y → SectionAgreement y x
agreementSym a = record
  { verticesAgree = λ v → sym (verticesAgree a v)
  ; edgesAgree = λ e → sym (edgesAgree a e)
  }

agreementTrans : ∀ {V E} {F : H.TypedHyperfabric V E}
  {x y z : H.GlobalSection F} →
  SectionAgreement x y → SectionAgreement y z → SectionAgreement x z
agreementTrans a b = record
  { verticesAgree = λ v → trans (verticesAgree a v) (verticesAgree b v)
  ; edgesAgree = λ e → trans (edgesAgree a e) (edgesAgree b e)
  }

record ContextCategory : Set₁ where
  field
    Context : Set
    Arrow : Context → Context → Set
    identity : (c : Context) → Arrow c c
    compose : ∀ {a b c} → Arrow b c → Arrow a b → Arrow a c
    leftUnit : ∀ {a b} (f : Arrow a b) → compose (identity b) f ≡ f
    rightUnit : ∀ {a b} (f : Arrow a b) → compose f (identity a) ≡ f
    associative : ∀ {a b c d} (f : Arrow a b) (g : Arrow b c)
      (h : Arrow c d) → compose h (compose g f) ≡ compose (compose h g) f

record ContextualFabric (C : ContextCategory) : Set₁ where
  open ContextCategory C
  field
    vertices edges : Context → Set
    fabricAt : (c : Context) → H.TypedHyperfabric (vertices c) (edges c)
    pullback : ∀ {a b} → Arrow a b →
      H.GlobalSection (fabricAt b) → H.GlobalSection (fabricAt a)
    preservesAgreement : ∀ {a b} (f : Arrow a b)
      {x y : H.GlobalSection (fabricAt b)} →
      SectionAgreement x y → SectionAgreement (pullback f x) (pullback f y)
    identityAgreement : ∀ {a} (x : H.GlobalSection (fabricAt a)) →
      SectionAgreement (pullback (identity a) x) x
    compositionAgreement : ∀ {a b c} (f : Arrow a b) (g : Arrow b c)
      (x : H.GlobalSection (fabricAt c)) →
      SectionAgreement (pullback (compose g f) x) (pullback f (pullback g x))

record CoherentUniversalInhabitation {C : ContextCategory}
    (F : ContextualFabric C) : Set₁ where
  open ContextCategory C
  open ContextualFabric F
  field
    sectionAt : (c : Context) → H.GlobalSection (fabricAt c)
    coherentAcross : ∀ {a b} (f : Arrow a b) →
      SectionAgreement (pullback f (sectionAt b)) (sectionAt a)

-- Compatibility of consecutive restrictions composes without identifying
-- witnesses by their receipt strings.
composeCoherence : ∀ {C : ContextCategory} (F : ContextualFabric C)
  {a b c : ContextCategory.Context C}
  (f : ContextCategory.Arrow C a b) (g : ContextCategory.Arrow C b c)
  {x : H.GlobalSection (ContextualFabric.fabricAt F a)}
  {y : H.GlobalSection (ContextualFabric.fabricAt F b)}
  {z : H.GlobalSection (ContextualFabric.fabricAt F c)} →
  SectionAgreement (ContextualFabric.pullback F f y) x →
  SectionAgreement (ContextualFabric.pullback F g z) y →
  SectionAgreement
    (ContextualFabric.pullback F (ContextCategory.compose C g f) z) x
composeCoherence F f g {z = z} a b =
  agreementTrans (ContextualFabric.compositionAgreement F f g z)
    (agreementTrans (ContextualFabric.preservesAgreement F f b) a)

-- Finite obstruction supplied by the motivating three-context example.
-- Each Boolean fibre is inhabited; all three interface maps are bijective,
-- yet the closed path flips the sign. This is a cycle of restrictions,
-- not an asserted strict category with a flip equal to its identity.
flip : Bool → Bool
flip false = true
flip true = false

flipInvolutive : (b : Bool) → flip (flip b) ≡ b
flipInvolutive false = refl
flipInvolutive true = refl

flipNoFixed : (b : Bool) → flip b ≡ b → ⊥
flipNoFixed false ()
flipNoFixed true ()

record CycleCompatible : Set where
  field
    a b c : Bool
    ab : a ≡ b
    bc : b ≡ c
    back : flip a ≡ c

noCoherentFlipCycle : CycleCompatible → ⊥
noCoherentFlipCycle w =
  flipNoFixed (CycleCompatible.a w)
    (trans (CycleCompatible.back w)
      (sym (trans (CycleCompatible.ab w) (CycleCompatible.bc w))))
