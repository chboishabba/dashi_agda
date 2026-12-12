module DASHI.Core.ResidualAlgebraTransportExact where

-- Reuse the original CoarseFineReopening; this is an operation-law
-- consumer, not a replacement quotient or observer hierarchy.
-- Context closure below is the classical syntactic congruence construction
-- (unary polynomial contexts); compare ConsumerKernelQuotientPresentationExact
-- and FutureObservationLanguageQuotientExact for existing DASHI owners.
-- Source-written; pinned kernel acceptance remains separate.

open import DASHI.Core.Prelude using
  (_≡_; refl; cong; cong₂; sym; trans; _×_; _,_; List; []; _∷_; ⊥)
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ConsumerDescentMinimalObserverExact as D

module Transport {A : Set} (g : F.CoarseFineReopening A) where
  Code : Set
  Code = F.Coarse g × F.RelativeFine g

  encode : A → Code
  encode = F.coarseFineObserver g

  decode : Code → A
  decode (c , r) = F.reopen g c r

  decodeEncode : ∀ x → decode (encode x) ≡ x
  decodeEncode = F.reopenExact g

  canonical : Code → Code
  canonical x = encode (decode x)

  canonicalIdempotent : ∀ x → canonical (canonical x) ≡ canonical x
  canonicalIdempotent x rewrite decodeEncode (decode x) = refl

  lift1 : (A → A) → Code → Code
  lift1 f x = encode (f (decode x))

  lift2 : (A → A → A) → Code → Code → Code
  lift2 f x y = encode (f (decode x) (decode y))

  encodeUnary : ∀ f x → lift1 f (encode x) ≡ encode (f x)
  encodeUnary f x rewrite decodeEncode x = refl

  encodeBinary : ∀ f x y → lift2 f (encode x) (encode y) ≡ encode (f x y)
  encodeBinary f x y rewrite decodeEncode x | decodeEncode y = refl

  associative : ∀ op →
    (∀ x y z → op (op x y) z ≡ op x (op y z)) →
    ∀ x y z → lift2 op (lift2 op x y) z ≡ lift2 op x (lift2 op y z)
  associative op law x y z
    rewrite decodeEncode (op (decode x) (decode y))
          | decodeEncode (op (decode y) (decode z))
          | law (decode x) (decode y) (decode z) = refl

  commutative : ∀ op →
    (∀ x y → op x y ≡ op y x) →
    ∀ x y → lift2 op x y ≡ lift2 op y x
  commutative op law x y = cong encode (law (decode x) (decode y))

  leftDistributive : ∀ plus times →
    (∀ x y z → times x (plus y z) ≡ plus (times x y) (times x z)) →
    ∀ x y z → lift2 times x (lift2 plus y z)
            ≡ lift2 plus (lift2 times x y) (lift2 times x z)
  leftDistributive plus times law x y z
    rewrite decodeEncode (plus (decode y) (decode z))
          | decodeEncode (times (decode x) (decode y))
          | decodeEncode (times (decode x) (decode z))
          | law (decode x) (decode y) (decode z) = refl

  leftUnitCanonical : ∀ op e →
    (∀ x → op e x ≡ x) →
    ∀ x → lift2 op (encode e) x ≡ canonical x
  leftUnitCanonical op e law x
    rewrite decodeEncode e | law (decode x) = refl

  rightUnitCanonical : ∀ op e →
    (∀ x → op x e ≡ x) →
    ∀ x → lift2 op x (encode e) ≡ canonical x
  rightUnitCanonical op e law x
    rewrite decodeEncode e | law (decode x) = refl

  inverseCanonical : ∀ op inv e →
    (∀ x → op x (inv x) ≡ e) →
    ∀ x → lift2 op x (lift1 inv x) ≡ encode e
  inverseCanonical op inv e law x
    rewrite decodeEncode (inv (decode x)) | law (decode x) = refl

-- Contexts are finite words of elementary unary polynomial frames,
-- applied innermost-first. U and B name the selected unary/binary
-- operations. No claim of computable finite quotient enumeration.
module Contexts {A O U B : Set}
    (observe : A → O) (un : U → A → A) (bin : B → A → A → A) where

  data Frame : Set where
    unary : U → Frame
    leftArg : B → A → Frame
    rightArg : B → A → Frame

  step : Frame → A → A
  step (unary u) x = un u x
  step (leftArg b y) x = bin b x y
  step (rightArg b y) x = bin b y x

  eval : List Frame → A → A
  eval [] x = x
  eval (f ∷ fs) x = eval fs (step f x)

  ContextEq : A → A → Set
  ContextEq x y = ∀ fs → observe (eval fs x) ≡ observe (eval fs y)

  ctxRefl : ∀ x → ContextEq x x
  ctxRefl x fs = refl

  ctxSym : ∀ {x y} → ContextEq x y → ContextEq y x
  ctxSym h fs = sym (h fs)

  ctxTrans : ∀ {x y z} → ContextEq x y → ContextEq y z → ContextEq x z
  ctxTrans h k fs = trans (h fs) (k fs)

  refinesObservation : ∀ {x y} → ContextEq x y → observe x ≡ observe y
  refinesObservation h = h []

  frameStable : ∀ f {x y} → ContextEq x y → ContextEq (step f x) (step f y)
  frameStable f h fs = h (f ∷ fs)

  binaryCongruence : ∀ b {x x' y y'} →
    ContextEq x x' → ContextEq y y' → ContextEq (bin b x y) (bin b x' y')
  binaryCongruence b {x} {x'} {y} {y'} h k fs =
    trans (h (leftArg b y ∷ fs)) (k (rightArg b x' ∷ fs))

  -- Every relation stable under the elementary frames and contained in
  -- observation equality is contained in this context equivalence.
  largestStable : (R : A → A → Set) →
    (∀ {x y} → R x y → observe x ≡ observe y) →
    (∀ f {x y} → R x y → R (step f x) (step f y)) →
    ∀ {x y} → R x y → ContextEq x y
  largestStable R visible stable h [] = visible h
  largestStable R visible stable h (f ∷ fs) =
    largestStable R visible stable (stable f h) fs

  -- A refinement adequate for every selected context can identify no
  -- more than ContextEq. Reuse existing consumer sufficiency definition.
  sufficientRefinesContexts : ∀ {S : Set} (refine : A → S) →
    (∀ fs → D.ConsumerSufficient refine (λ x → observe (eval fs x))) →
    ∀ x y → refine x ≡ refine y → ContextEq x y
  sufficientRefinesContexts refine sufficient x y same fs =
    sufficient fs x y same
