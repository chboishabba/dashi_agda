module DASHI.Foundations.Paper9SPVNTTArbitraryPeriodExact where

-- Johl Brown / DASHI. Euclidean descent of the retained phase period.
-- Original Paper9 prime-field and power algebra; no Fourier axiom.
-- A proper-divisor word certificate is the only root-specific premise.
open import DASHI.Core.Prelude
open import Data.Nat.DivMod using (m%n<n)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)
import DASHI.Foundations.BishopPiDecimalSourceCarryExact as E
import DASHI.Foundations.Paper9SPVNTTCharacterHistoryExact as History

data Trace : Nat → Nat → Nat → Set where
  stop : ∀ {a} → Trace a zero a
  step : ∀ {a b g} → Trace (suc b) (E.rem a b) g → Trace a (suc b) g

dropSuc : ∀ {a b} → suc a ≤ suc b → a ≤ b
dropSuc (s≤s h) = h

build : ∀ fuel a b → b ≤ fuel → Σ Nat (Trace a b)
build zero a zero h = a , stop
build zero a (suc b) ()
build (suc fuel) a zero h = a , stop
build (suc fuel) a (suc b) h with
  build fuel (suc b) (E.rem a b)
    (≤-trans (dropSuc (m%n<n a (suc b))) (dropSuc h))
... | g , receipt = g , step receipt

Multiple : Nat → Nat → Set
Multiple g a = Σ Nat (λ q → a ≡ q * g)

sumProduct : ∀ r q s g → r * g + q * (s * g) ≡ (r + q * s) * g
sumProduct r q s g = solve 4
  (λ r q s g → r :* g :+ q :* (s :* g) := (r :+ q :* s) :* g) refl r q s g

traceDivides : ∀ {a b g} → Trace a b g → Multiple g a × Multiple g b
traceDivides {a} stop = (1 , sym (*-identityˡ a)) , (0 , refl)
traceDivides {a} {suc b} {g} (step t) with traceDivides t
... | (s , sb) , (r , rb) =
  ((r + E.quot a b * s) ,
    trans (E.decompose a b)
      (trans (cong₂ _+_ rb (cong (E.quot a b *_) sb))
             (sumProduct r (E.quot a b) s g))) , (s , sb)

tracePositive : ∀ {a b g} → Trace (suc a) b g → zero < g
tracePositive stop = s≤s z≤n
tracePositive (step t) = tracePositive t

multipleBound : ∀ g a → Multiple g (suc a) → g ≤ suc a
multipleBound g a (zero , ())
multipleBound g a (suc q , eq) =
  subst (g ≤_) (sym eq) (m≤m+n g (q * g))

module Character (pPred : Nat) (prime : Prime (suc (suc pPred))) where
  module H = History.Character pPred prime
  module F = H.F
  module N = H.N

  tracePeriod : ∀ {a b g} w → Trace a b g →
    N.pow w a ≡ F.oneR → N.pow w b ≡ F.oneR → N.pow w g ≡ F.oneR
  tracePeriod w stop ap bp = ap
  tracePeriod {a} {suc b} w (step t) ap bp =
    tracePeriod w t bp (trans (sym (H.reducePower w b a bp)) ap)

  ProperDivisorWords : Nat → F.Residue → Set
  ProperDivisorWords n w =
    ∀ g q → n ≡ q * g → zero < g → g < n → N.pow w g ≡ F.oneR → ⊥

  -- Binary certificate for an excluded divisor. The caller supplies
  -- actual field word, exponent bits and non-one word comparison.
  excludeWords : ∀ w g v bs → F.exponent bs ≡ g →
    F.raw (F.binaryPow w bs) ≡ F.raw v →
    (F.raw v ≡ F.raw F.oneR → ⊥) → N.pow w g ≡ F.oneR → ⊥
  excludeWords w g v bs ex checked nonone eq =
    nonone (cong F.raw (trans (sym (F.certPow w v g bs ex checked)) eq))

  -- The period of a collision descends to a positive proper divisor
  -- of n. No enumeration of all n phase powers is used by this proof.
  separate : ∀ d w → N.pow w (suc d) ≡ F.oneR →
    ProperDivisorWords (suc d) w →
    ∀ k → (k ≡ zero → ⊥) → k < suc d → N.pow w k ≡ F.oneR → ⊥
  separate d w full excluded zero nz kb eq = nz refl
  separate d w full excluded (suc k) nz kb eq with build (suc k) (suc d) (suc k) ≤-refl
  ... | g , t with traceDivides t
  ...   | (q , nq) , km =
    excluded g q nq (tracePositive t)
      (≤-<-trans (multipleBound g k km) kb) (tracePeriod w t full eq)

  inverseSeparate : ∀ d w v → F.mulR w v ≡ F.oneR →
    N.pow w (suc d) ≡ F.oneR → ProperDivisorWords (suc d) w →
    ∀ k → (k ≡ zero → ⊥) → k < suc d → N.pow v k ≡ F.oneR → ⊥
  inverseSeparate d w v inv full excluded k nz kb eq =
    separate d w full excluded k nz kb
      (N.inverseFull v w k (trans (F.mulComm v w) inv) eq)

  kernel : ∀ d norm w v t i j →
    N.pow w (suc d) ≡ F.oneR → ProperDivisorWords (suc d) w →
    F.mulR w v ≡ F.oneR →
    F.mulR norm (N.sum (suc d) (λ _ → F.oneR)) ≡ F.oneR →
    t < suc d → i + j < suc d →
    N.kernel (suc d) norm w v t i j ≡ N.indicator (i + j) t
  kernel d norm w v t i j full excluded inv normal tb sb with N.compareGap (i + j) t
  ... | N.equal eq =
    N.kernelOne (suc d) norm w v t i j (N.pairDiagonal w v t i j inv eq) normal
  ... | N.below k eq =
    N.kernelZero (suc d) norm w v t i j
      (trans (cong (λ x → N.pow x (suc d)) (N.pairBelow w v t i j (suc k) inv eq))
        (N.powerRoot (suc d) v (suc k) (N.inverseFull w v (suc d) inv full)))
      (λ h → inverseSeparate d w v inv full excluded (suc k) (N.nonzeroSuc k)
        (N.gapLess (i + j) t k (suc d) eq tb)
        (trans (sym (N.pairBelow w v t i j (suc k) inv eq)) h))
  ... | N.above k eq =
    N.kernelZero (suc d) norm w v t i j
      (trans (cong (λ x → N.pow x (suc d)) (N.pairAbove w v t i j (suc k) inv eq))
        (N.powerRoot (suc d) w (suc k) full))
      (λ h → separate d w full excluded (suc k) (N.nonzeroSuc k)
        (N.gapLess t (i + j) k (suc d) eq sb)
        (trans (sym (N.pairAbove w v t i j (suc k) inv eq)) h))

  convolution : ∀ d m l norm w v f g t →
    N.pow w (suc d) ≡ F.oneR → ProperDivisorWords (suc d) w →
    F.mulR w v ≡ F.oneR →
    F.mulR norm (N.sum (suc d) (λ _ → F.oneR)) ≡ F.oneR →
    t < suc d → m + l ≤ suc (suc d) →
    N.inverseProduct (suc d) m l norm w v f g t ≡
    N.sum m (λ i → N.sum l (λ j → F.mulR (N.indicator (i + j) t) (F.mulR (f i) (g j))))
  convolution d m l norm w v f g t full excluded inv normal tb shape =
    N.convolutionFromKernel (suc d) m l norm w v f g t (λ i j → N.indicator (i + j) t)
      (λ i j ib jb → kernel d norm w v t i j full excluded inv normal tb
        (N.paddedSupport m l (suc d) i j shape ib jb))
