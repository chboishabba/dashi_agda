module DASHI.Analysis.InvariantSubspaceConsumerPolynomialTransportExact where

-- Johl Brown / DASHI integration. Classical polynomial intertwining.
-- Actual single-generator syntax and canonical consumer owner; no hidden
-- Hilbert, ring or infinite-dimensional assumptions. Kernel pending.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
open import DASHI.Analysis.InvariantSubspacePolynomialReopeningExact
  using (PolynomialAction; zeroAction; identityAction; multiplyT; addAction; scaleAction)
import DASHI.Analysis.InvariantSubspacePolynomialReopeningExact as I
import DASHI.Core.ReopenableConsumerInterventionKernelExact as K

module Transport {Scalar V W : Set}
  (zeroV : V) (addV : V → V → V) (scaleV : Scalar → V → V) (T : V → V)
  (zeroW : W) (addW : W → W → W) (scaleW : Scalar → W → W) (S : W → W)
  (f : V → W)
  (zeroLaw : f zeroV ≡ zeroW)
  (addLaw : ∀ x y → f (addV x y) ≡ addW (f x) (f y))
  (scaleLaw : ∀ a x → f (scaleV a x) ≡ scaleW a (f x)) where

  module Fine = I.SingleOperator zeroV addV scaleV T
  module Coarse = I.SingleOperator zeroW addW scaleW S

  polynomialTransport : K.Intertwiner f f T S →
    (p : PolynomialAction Scalar) → K.Intertwiner f f (Fine.eval p) (Coarse.eval p)
  polynomialTransport t zeroAction = K.intertwiner (λ _ → zeroLaw)
  polynomialTransport t identityAction = K.intertwiner (λ _ → refl)
  polynomialTransport t (multiplyT p) =
    K.intertwiner (λ x → trans (K.commutes t (Fine.eval p x))
      (cong S (K.commutes (polynomialTransport t p) x)))
  polynomialTransport t (addAction p q) =
    K.intertwiner (λ x → trans (addLaw (Fine.eval p x) (Fine.eval q x))
      (cong₂ addW (K.commutes (polynomialTransport t p) x)
                  (K.commutes (polynomialTransport t q) x)))
  polynomialTransport t (scaleAction a p) =
    K.intertwiner (λ x → trans (scaleLaw a (Fine.eval p x))
      (cong (scaleW a) (K.commutes (polynomialTransport t p) x)))

  generatorNecessary :
    ((p : PolynomialAction Scalar) → K.Intertwiner f f (Fine.eval p) (Coarse.eval p)) →
    K.Intertwiner f f T S
  generatorNecessary all = all (multiplyT identityAction)

  polynomialConsumer : K.Intertwiner f f T S → (p : PolynomialAction Scalar) →
    K.ConsumerDescent f (λ x → f (Fine.eval p x))
  polynomialConsumer t p = K.consumerDescent (Coarse.eval p)
    (K.commutes (polynomialTransport t p))
