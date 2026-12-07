module DASHI.Cognition.Teleodynamics.T5E8OriginalFieldRingExact where

-- Johl Brown / DASHI: finite algebra laws on the existing F81
-- polynomial chart, transported back to the original E8 quotient.
-- Classical polynomial quotient arithmetic. No postulates or receipt
-- promotion. Closed reduction cost and kernel acceptance remain open.

open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import DASHI.Algebra.Trit using (Trit; zer; pos; neg)
import DASHI.Biology.IITF81F9ConcreteQuarticTowerExact as T
import DASHI.Analysis.RiemannQuarticTriadicCodecKernelBridgeExact as K
open import Data.Product using (proj₁)
import DASHI.Cognition.Teleodynamics.ExceptionalE6E8PluckerDualityExact as P
import DASHI.Cognition.Teleodynamics.T5E8GoldenQuotientExact as G
import DASHI.Cognition.Teleodynamics.T5E8OriginalFieldTraceExact as F
open F using (sum4; polynomialMultiply; all4; all4Sound; eq4; eq4Sound)

coord : P.Symplectic4 → P.Symplectic4
coord = G.quotientToQuartic

coordInjective : ∀ x y → coord x ≡ coord y → x ≡ y
coordInjective x y p = trans (sym (G.quarticRight x))
  (trans (cong G.quarticToQuotient p) (G.quarticRight y))

mulCoord : ∀ x y → coord (F.multiply x y) ≡ polynomialMultiply (coord x) (coord y)
mulCoord x y = trans (G.quarticLeft (F.unpack (T.quarticMultiply (F.toField x) (F.toField y))))
  (F.polynomialExact (coord x) (coord y))

-- Use the original tower addition itself as source, with an independently
-- evaluated coordinatewise sum in the quartic chart.
addCheck : P.Symplectic4 → P.Symplectic4 → Bool
addCheck x y = eq4 (F.unpack (T.quarticAdd (F.pack x) (F.pack y))) (sum4 x y)

addRows : (x : P.Symplectic4) → all4 (addCheck x) ≡ true
addRows (P.s4 zer zer zer zer) = refl
addRows (P.s4 pos zer zer zer) = refl
addRows (P.s4 neg zer zer zer) = refl
addRows (P.s4 zer pos zer zer) = refl
addRows (P.s4 pos pos zer zer) = refl
addRows (P.s4 neg pos zer zer) = refl
addRows (P.s4 zer neg zer zer) = refl
addRows (P.s4 pos neg zer zer) = refl
addRows (P.s4 neg neg zer zer) = refl
addRows (P.s4 zer zer pos zer) = refl
addRows (P.s4 pos zer pos zer) = refl
addRows (P.s4 neg zer pos zer) = refl
addRows (P.s4 zer pos pos zer) = refl
addRows (P.s4 pos pos pos zer) = refl
addRows (P.s4 neg pos pos zer) = refl
addRows (P.s4 zer neg pos zer) = refl
addRows (P.s4 pos neg pos zer) = refl
addRows (P.s4 neg neg pos zer) = refl
addRows (P.s4 zer zer neg zer) = refl
addRows (P.s4 pos zer neg zer) = refl
addRows (P.s4 neg zer neg zer) = refl
addRows (P.s4 zer pos neg zer) = refl
addRows (P.s4 pos pos neg zer) = refl
addRows (P.s4 neg pos neg zer) = refl
addRows (P.s4 zer neg neg zer) = refl
addRows (P.s4 pos neg neg zer) = refl
addRows (P.s4 neg neg neg zer) = refl
addRows (P.s4 zer zer zer pos) = refl
addRows (P.s4 pos zer zer pos) = refl
addRows (P.s4 neg zer zer pos) = refl
addRows (P.s4 zer pos zer pos) = refl
addRows (P.s4 pos pos zer pos) = refl
addRows (P.s4 neg pos zer pos) = refl
addRows (P.s4 zer neg zer pos) = refl
addRows (P.s4 pos neg zer pos) = refl
addRows (P.s4 neg neg zer pos) = refl
addRows (P.s4 zer zer pos pos) = refl
addRows (P.s4 pos zer pos pos) = refl
addRows (P.s4 neg zer pos pos) = refl
addRows (P.s4 zer pos pos pos) = refl
addRows (P.s4 pos pos pos pos) = refl
addRows (P.s4 neg pos pos pos) = refl
addRows (P.s4 zer neg pos pos) = refl
addRows (P.s4 pos neg pos pos) = refl
addRows (P.s4 neg neg pos pos) = refl
addRows (P.s4 zer zer neg pos) = refl
addRows (P.s4 pos zer neg pos) = refl
addRows (P.s4 neg zer neg pos) = refl
addRows (P.s4 zer pos neg pos) = refl
addRows (P.s4 pos pos neg pos) = refl
addRows (P.s4 neg pos neg pos) = refl
addRows (P.s4 zer neg neg pos) = refl
addRows (P.s4 pos neg neg pos) = refl
addRows (P.s4 neg neg neg pos) = refl
addRows (P.s4 zer zer zer neg) = refl
addRows (P.s4 pos zer zer neg) = refl
addRows (P.s4 neg zer zer neg) = refl
addRows (P.s4 zer pos zer neg) = refl
addRows (P.s4 pos pos zer neg) = refl
addRows (P.s4 neg pos zer neg) = refl
addRows (P.s4 zer neg zer neg) = refl
addRows (P.s4 pos neg zer neg) = refl
addRows (P.s4 neg neg zer neg) = refl
addRows (P.s4 zer zer pos neg) = refl
addRows (P.s4 pos zer pos neg) = refl
addRows (P.s4 neg zer pos neg) = refl
addRows (P.s4 zer pos pos neg) = refl
addRows (P.s4 pos pos pos neg) = refl
addRows (P.s4 neg pos pos neg) = refl
addRows (P.s4 zer neg pos neg) = refl
addRows (P.s4 pos neg pos neg) = refl
addRows (P.s4 neg neg pos neg) = refl
addRows (P.s4 zer zer neg neg) = refl
addRows (P.s4 pos zer neg neg) = refl
addRows (P.s4 neg zer neg neg) = refl
addRows (P.s4 zer pos neg neg) = refl
addRows (P.s4 pos pos neg neg) = refl
addRows (P.s4 neg pos neg neg) = refl
addRows (P.s4 zer neg neg neg) = refl
addRows (P.s4 pos neg neg neg) = refl
addRows (P.s4 neg neg neg neg) = refl

addCoord : ∀ x y → coord (F.add x y) ≡ sum4 (coord x) (coord y)
addCoord x y = trans (G.quarticLeft (F.unpack (T.quarticAdd (F.toField x) (F.toField y))))
  (eq4Sound (F.unpack (T.quarticAdd (F.pack (coord x)) (F.pack (coord y))))
    (sum4 (coord x) (coord y)) (all4Sound (addCheck (coord x)) (addRows (coord x)) (coord y)))

mulAssocCheck : P.Symplectic4 → P.Symplectic4 → P.Symplectic4 → Bool
mulAssocCheck x y z = eq4 (polynomialMultiply (polynomialMultiply x y) z) (polynomialMultiply x (polynomialMultiply y z))

mulAssocRows : (x : P.Symplectic4) → all4 (λ y → all4 (mulAssocCheck x y)) ≡ true
mulAssocRows (P.s4 zer zer zer zer) = refl
mulAssocRows (P.s4 pos zer zer zer) = refl
mulAssocRows (P.s4 neg zer zer zer) = refl
mulAssocRows (P.s4 zer pos zer zer) = refl
mulAssocRows (P.s4 pos pos zer zer) = refl
mulAssocRows (P.s4 neg pos zer zer) = refl
mulAssocRows (P.s4 zer neg zer zer) = refl
mulAssocRows (P.s4 pos neg zer zer) = refl
mulAssocRows (P.s4 neg neg zer zer) = refl
mulAssocRows (P.s4 zer zer pos zer) = refl
mulAssocRows (P.s4 pos zer pos zer) = refl
mulAssocRows (P.s4 neg zer pos zer) = refl
mulAssocRows (P.s4 zer pos pos zer) = refl
mulAssocRows (P.s4 pos pos pos zer) = refl
mulAssocRows (P.s4 neg pos pos zer) = refl
mulAssocRows (P.s4 zer neg pos zer) = refl
mulAssocRows (P.s4 pos neg pos zer) = refl
mulAssocRows (P.s4 neg neg pos zer) = refl
mulAssocRows (P.s4 zer zer neg zer) = refl
mulAssocRows (P.s4 pos zer neg zer) = refl
mulAssocRows (P.s4 neg zer neg zer) = refl
mulAssocRows (P.s4 zer pos neg zer) = refl
mulAssocRows (P.s4 pos pos neg zer) = refl
mulAssocRows (P.s4 neg pos neg zer) = refl
mulAssocRows (P.s4 zer neg neg zer) = refl
mulAssocRows (P.s4 pos neg neg zer) = refl
mulAssocRows (P.s4 neg neg neg zer) = refl
mulAssocRows (P.s4 zer zer zer pos) = refl
mulAssocRows (P.s4 pos zer zer pos) = refl
mulAssocRows (P.s4 neg zer zer pos) = refl
mulAssocRows (P.s4 zer pos zer pos) = refl
mulAssocRows (P.s4 pos pos zer pos) = refl
mulAssocRows (P.s4 neg pos zer pos) = refl
mulAssocRows (P.s4 zer neg zer pos) = refl
mulAssocRows (P.s4 pos neg zer pos) = refl
mulAssocRows (P.s4 neg neg zer pos) = refl
mulAssocRows (P.s4 zer zer pos pos) = refl
mulAssocRows (P.s4 pos zer pos pos) = refl
mulAssocRows (P.s4 neg zer pos pos) = refl
mulAssocRows (P.s4 zer pos pos pos) = refl
mulAssocRows (P.s4 pos pos pos pos) = refl
mulAssocRows (P.s4 neg pos pos pos) = refl
mulAssocRows (P.s4 zer neg pos pos) = refl
mulAssocRows (P.s4 pos neg pos pos) = refl
mulAssocRows (P.s4 neg neg pos pos) = refl
mulAssocRows (P.s4 zer zer neg pos) = refl
mulAssocRows (P.s4 pos zer neg pos) = refl
mulAssocRows (P.s4 neg zer neg pos) = refl
mulAssocRows (P.s4 zer pos neg pos) = refl
mulAssocRows (P.s4 pos pos neg pos) = refl
mulAssocRows (P.s4 neg pos neg pos) = refl
mulAssocRows (P.s4 zer neg neg pos) = refl
mulAssocRows (P.s4 pos neg neg pos) = refl
mulAssocRows (P.s4 neg neg neg pos) = refl
mulAssocRows (P.s4 zer zer zer neg) = refl
mulAssocRows (P.s4 pos zer zer neg) = refl
mulAssocRows (P.s4 neg zer zer neg) = refl
mulAssocRows (P.s4 zer pos zer neg) = refl
mulAssocRows (P.s4 pos pos zer neg) = refl
mulAssocRows (P.s4 neg pos zer neg) = refl
mulAssocRows (P.s4 zer neg zer neg) = refl
mulAssocRows (P.s4 pos neg zer neg) = refl
mulAssocRows (P.s4 neg neg zer neg) = refl
mulAssocRows (P.s4 zer zer pos neg) = refl
mulAssocRows (P.s4 pos zer pos neg) = refl
mulAssocRows (P.s4 neg zer pos neg) = refl
mulAssocRows (P.s4 zer pos pos neg) = refl
mulAssocRows (P.s4 pos pos pos neg) = refl
mulAssocRows (P.s4 neg pos pos neg) = refl
mulAssocRows (P.s4 zer neg pos neg) = refl
mulAssocRows (P.s4 pos neg pos neg) = refl
mulAssocRows (P.s4 neg neg pos neg) = refl
mulAssocRows (P.s4 zer zer neg neg) = refl
mulAssocRows (P.s4 pos zer neg neg) = refl
mulAssocRows (P.s4 neg zer neg neg) = refl
mulAssocRows (P.s4 zer pos neg neg) = refl
mulAssocRows (P.s4 pos pos neg neg) = refl
mulAssocRows (P.s4 neg pos neg neg) = refl
mulAssocRows (P.s4 zer neg neg neg) = refl
mulAssocRows (P.s4 pos neg neg neg) = refl
mulAssocRows (P.s4 neg neg neg neg) = refl

mulAssoc : (x y z : P.Symplectic4) → polynomialMultiply (polynomialMultiply x y) z ≡ polynomialMultiply x (polynomialMultiply y z)
mulAssoc x y z = eq4Sound (polynomialMultiply (polynomialMultiply x y) z) (polynomialMultiply x (polynomialMultiply y z))
  (all4Sound (mulAssocCheck x y) (all4Sound (λ y → all4 (mulAssocCheck x y)) (mulAssocRows x) y) z)

leftDistribCheck : P.Symplectic4 → P.Symplectic4 → P.Symplectic4 → Bool
leftDistribCheck x y z = eq4 (polynomialMultiply x (sum4 y z)) (sum4 (polynomialMultiply x y) (polynomialMultiply x z))

leftDistribRows : (x : P.Symplectic4) → all4 (λ y → all4 (leftDistribCheck x y)) ≡ true
leftDistribRows (P.s4 zer zer zer zer) = refl
leftDistribRows (P.s4 pos zer zer zer) = refl
leftDistribRows (P.s4 neg zer zer zer) = refl
leftDistribRows (P.s4 zer pos zer zer) = refl
leftDistribRows (P.s4 pos pos zer zer) = refl
leftDistribRows (P.s4 neg pos zer zer) = refl
leftDistribRows (P.s4 zer neg zer zer) = refl
leftDistribRows (P.s4 pos neg zer zer) = refl
leftDistribRows (P.s4 neg neg zer zer) = refl
leftDistribRows (P.s4 zer zer pos zer) = refl
leftDistribRows (P.s4 pos zer pos zer) = refl
leftDistribRows (P.s4 neg zer pos zer) = refl
leftDistribRows (P.s4 zer pos pos zer) = refl
leftDistribRows (P.s4 pos pos pos zer) = refl
leftDistribRows (P.s4 neg pos pos zer) = refl
leftDistribRows (P.s4 zer neg pos zer) = refl
leftDistribRows (P.s4 pos neg pos zer) = refl
leftDistribRows (P.s4 neg neg pos zer) = refl
leftDistribRows (P.s4 zer zer neg zer) = refl
leftDistribRows (P.s4 pos zer neg zer) = refl
leftDistribRows (P.s4 neg zer neg zer) = refl
leftDistribRows (P.s4 zer pos neg zer) = refl
leftDistribRows (P.s4 pos pos neg zer) = refl
leftDistribRows (P.s4 neg pos neg zer) = refl
leftDistribRows (P.s4 zer neg neg zer) = refl
leftDistribRows (P.s4 pos neg neg zer) = refl
leftDistribRows (P.s4 neg neg neg zer) = refl
leftDistribRows (P.s4 zer zer zer pos) = refl
leftDistribRows (P.s4 pos zer zer pos) = refl
leftDistribRows (P.s4 neg zer zer pos) = refl
leftDistribRows (P.s4 zer pos zer pos) = refl
leftDistribRows (P.s4 pos pos zer pos) = refl
leftDistribRows (P.s4 neg pos zer pos) = refl
leftDistribRows (P.s4 zer neg zer pos) = refl
leftDistribRows (P.s4 pos neg zer pos) = refl
leftDistribRows (P.s4 neg neg zer pos) = refl
leftDistribRows (P.s4 zer zer pos pos) = refl
leftDistribRows (P.s4 pos zer pos pos) = refl
leftDistribRows (P.s4 neg zer pos pos) = refl
leftDistribRows (P.s4 zer pos pos pos) = refl
leftDistribRows (P.s4 pos pos pos pos) = refl
leftDistribRows (P.s4 neg pos pos pos) = refl
leftDistribRows (P.s4 zer neg pos pos) = refl
leftDistribRows (P.s4 pos neg pos pos) = refl
leftDistribRows (P.s4 neg neg pos pos) = refl
leftDistribRows (P.s4 zer zer neg pos) = refl
leftDistribRows (P.s4 pos zer neg pos) = refl
leftDistribRows (P.s4 neg zer neg pos) = refl
leftDistribRows (P.s4 zer pos neg pos) = refl
leftDistribRows (P.s4 pos pos neg pos) = refl
leftDistribRows (P.s4 neg pos neg pos) = refl
leftDistribRows (P.s4 zer neg neg pos) = refl
leftDistribRows (P.s4 pos neg neg pos) = refl
leftDistribRows (P.s4 neg neg neg pos) = refl
leftDistribRows (P.s4 zer zer zer neg) = refl
leftDistribRows (P.s4 pos zer zer neg) = refl
leftDistribRows (P.s4 neg zer zer neg) = refl
leftDistribRows (P.s4 zer pos zer neg) = refl
leftDistribRows (P.s4 pos pos zer neg) = refl
leftDistribRows (P.s4 neg pos zer neg) = refl
leftDistribRows (P.s4 zer neg zer neg) = refl
leftDistribRows (P.s4 pos neg zer neg) = refl
leftDistribRows (P.s4 neg neg zer neg) = refl
leftDistribRows (P.s4 zer zer pos neg) = refl
leftDistribRows (P.s4 pos zer pos neg) = refl
leftDistribRows (P.s4 neg zer pos neg) = refl
leftDistribRows (P.s4 zer pos pos neg) = refl
leftDistribRows (P.s4 pos pos pos neg) = refl
leftDistribRows (P.s4 neg pos pos neg) = refl
leftDistribRows (P.s4 zer neg pos neg) = refl
leftDistribRows (P.s4 pos neg pos neg) = refl
leftDistribRows (P.s4 neg neg pos neg) = refl
leftDistribRows (P.s4 zer zer neg neg) = refl
leftDistribRows (P.s4 pos zer neg neg) = refl
leftDistribRows (P.s4 neg zer neg neg) = refl
leftDistribRows (P.s4 zer pos neg neg) = refl
leftDistribRows (P.s4 pos pos neg neg) = refl
leftDistribRows (P.s4 neg pos neg neg) = refl
leftDistribRows (P.s4 zer neg neg neg) = refl
leftDistribRows (P.s4 pos neg neg neg) = refl
leftDistribRows (P.s4 neg neg neg neg) = refl

leftDistrib : (x y z : P.Symplectic4) → polynomialMultiply x (sum4 y z) ≡ sum4 (polynomialMultiply x y) (polynomialMultiply x z)
leftDistrib x y z = eq4Sound (polynomialMultiply x (sum4 y z)) (sum4 (polynomialMultiply x y) (polynomialMultiply x z))
  (all4Sound (leftDistribCheck x y) (all4Sound (λ y → all4 (leftDistribCheck x y)) (leftDistribRows x) y) z)

addAssocCheck : P.Symplectic4 → P.Symplectic4 → P.Symplectic4 → Bool
addAssocCheck x y z = eq4 (sum4 (sum4 x y) z) (sum4 x (sum4 y z))

addAssocRows : (x : P.Symplectic4) → all4 (λ y → all4 (addAssocCheck x y)) ≡ true
addAssocRows (P.s4 zer zer zer zer) = refl
addAssocRows (P.s4 pos zer zer zer) = refl
addAssocRows (P.s4 neg zer zer zer) = refl
addAssocRows (P.s4 zer pos zer zer) = refl
addAssocRows (P.s4 pos pos zer zer) = refl
addAssocRows (P.s4 neg pos zer zer) = refl
addAssocRows (P.s4 zer neg zer zer) = refl
addAssocRows (P.s4 pos neg zer zer) = refl
addAssocRows (P.s4 neg neg zer zer) = refl
addAssocRows (P.s4 zer zer pos zer) = refl
addAssocRows (P.s4 pos zer pos zer) = refl
addAssocRows (P.s4 neg zer pos zer) = refl
addAssocRows (P.s4 zer pos pos zer) = refl
addAssocRows (P.s4 pos pos pos zer) = refl
addAssocRows (P.s4 neg pos pos zer) = refl
addAssocRows (P.s4 zer neg pos zer) = refl
addAssocRows (P.s4 pos neg pos zer) = refl
addAssocRows (P.s4 neg neg pos zer) = refl
addAssocRows (P.s4 zer zer neg zer) = refl
addAssocRows (P.s4 pos zer neg zer) = refl
addAssocRows (P.s4 neg zer neg zer) = refl
addAssocRows (P.s4 zer pos neg zer) = refl
addAssocRows (P.s4 pos pos neg zer) = refl
addAssocRows (P.s4 neg pos neg zer) = refl
addAssocRows (P.s4 zer neg neg zer) = refl
addAssocRows (P.s4 pos neg neg zer) = refl
addAssocRows (P.s4 neg neg neg zer) = refl
addAssocRows (P.s4 zer zer zer pos) = refl
addAssocRows (P.s4 pos zer zer pos) = refl
addAssocRows (P.s4 neg zer zer pos) = refl
addAssocRows (P.s4 zer pos zer pos) = refl
addAssocRows (P.s4 pos pos zer pos) = refl
addAssocRows (P.s4 neg pos zer pos) = refl
addAssocRows (P.s4 zer neg zer pos) = refl
addAssocRows (P.s4 pos neg zer pos) = refl
addAssocRows (P.s4 neg neg zer pos) = refl
addAssocRows (P.s4 zer zer pos pos) = refl
addAssocRows (P.s4 pos zer pos pos) = refl
addAssocRows (P.s4 neg zer pos pos) = refl
addAssocRows (P.s4 zer pos pos pos) = refl
addAssocRows (P.s4 pos pos pos pos) = refl
addAssocRows (P.s4 neg pos pos pos) = refl
addAssocRows (P.s4 zer neg pos pos) = refl
addAssocRows (P.s4 pos neg pos pos) = refl
addAssocRows (P.s4 neg neg pos pos) = refl
addAssocRows (P.s4 zer zer neg pos) = refl
addAssocRows (P.s4 pos zer neg pos) = refl
addAssocRows (P.s4 neg zer neg pos) = refl
addAssocRows (P.s4 zer pos neg pos) = refl
addAssocRows (P.s4 pos pos neg pos) = refl
addAssocRows (P.s4 neg pos neg pos) = refl
addAssocRows (P.s4 zer neg neg pos) = refl
addAssocRows (P.s4 pos neg neg pos) = refl
addAssocRows (P.s4 neg neg neg pos) = refl
addAssocRows (P.s4 zer zer zer neg) = refl
addAssocRows (P.s4 pos zer zer neg) = refl
addAssocRows (P.s4 neg zer zer neg) = refl
addAssocRows (P.s4 zer pos zer neg) = refl
addAssocRows (P.s4 pos pos zer neg) = refl
addAssocRows (P.s4 neg pos zer neg) = refl
addAssocRows (P.s4 zer neg zer neg) = refl
addAssocRows (P.s4 pos neg zer neg) = refl
addAssocRows (P.s4 neg neg zer neg) = refl
addAssocRows (P.s4 zer zer pos neg) = refl
addAssocRows (P.s4 pos zer pos neg) = refl
addAssocRows (P.s4 neg zer pos neg) = refl
addAssocRows (P.s4 zer pos pos neg) = refl
addAssocRows (P.s4 pos pos pos neg) = refl
addAssocRows (P.s4 neg pos pos neg) = refl
addAssocRows (P.s4 zer neg pos neg) = refl
addAssocRows (P.s4 pos neg pos neg) = refl
addAssocRows (P.s4 neg neg pos neg) = refl
addAssocRows (P.s4 zer zer neg neg) = refl
addAssocRows (P.s4 pos zer neg neg) = refl
addAssocRows (P.s4 neg zer neg neg) = refl
addAssocRows (P.s4 zer pos neg neg) = refl
addAssocRows (P.s4 pos pos neg neg) = refl
addAssocRows (P.s4 neg pos neg neg) = refl
addAssocRows (P.s4 zer neg neg neg) = refl
addAssocRows (P.s4 pos neg neg neg) = refl
addAssocRows (P.s4 neg neg neg neg) = refl

addAssoc : (x y z : P.Symplectic4) → sum4 (sum4 x y) z ≡ sum4 x (sum4 y z)
addAssoc x y z = eq4Sound (sum4 (sum4 x y) z) (sum4 x (sum4 y z))
  (all4Sound (addAssocCheck x y) (all4Sound (λ y → all4 (addAssocCheck x y)) (addAssocRows x) y) z)

mulCommCheck : P.Symplectic4 → P.Symplectic4 → Bool
mulCommCheck x y = eq4 (polynomialMultiply x y) (polynomialMultiply y x)

mulCommRows : (x : P.Symplectic4) → all4 (mulCommCheck x) ≡ true
mulCommRows (P.s4 zer zer zer zer) = refl
mulCommRows (P.s4 pos zer zer zer) = refl
mulCommRows (P.s4 neg zer zer zer) = refl
mulCommRows (P.s4 zer pos zer zer) = refl
mulCommRows (P.s4 pos pos zer zer) = refl
mulCommRows (P.s4 neg pos zer zer) = refl
mulCommRows (P.s4 zer neg zer zer) = refl
mulCommRows (P.s4 pos neg zer zer) = refl
mulCommRows (P.s4 neg neg zer zer) = refl
mulCommRows (P.s4 zer zer pos zer) = refl
mulCommRows (P.s4 pos zer pos zer) = refl
mulCommRows (P.s4 neg zer pos zer) = refl
mulCommRows (P.s4 zer pos pos zer) = refl
mulCommRows (P.s4 pos pos pos zer) = refl
mulCommRows (P.s4 neg pos pos zer) = refl
mulCommRows (P.s4 zer neg pos zer) = refl
mulCommRows (P.s4 pos neg pos zer) = refl
mulCommRows (P.s4 neg neg pos zer) = refl
mulCommRows (P.s4 zer zer neg zer) = refl
mulCommRows (P.s4 pos zer neg zer) = refl
mulCommRows (P.s4 neg zer neg zer) = refl
mulCommRows (P.s4 zer pos neg zer) = refl
mulCommRows (P.s4 pos pos neg zer) = refl
mulCommRows (P.s4 neg pos neg zer) = refl
mulCommRows (P.s4 zer neg neg zer) = refl
mulCommRows (P.s4 pos neg neg zer) = refl
mulCommRows (P.s4 neg neg neg zer) = refl
mulCommRows (P.s4 zer zer zer pos) = refl
mulCommRows (P.s4 pos zer zer pos) = refl
mulCommRows (P.s4 neg zer zer pos) = refl
mulCommRows (P.s4 zer pos zer pos) = refl
mulCommRows (P.s4 pos pos zer pos) = refl
mulCommRows (P.s4 neg pos zer pos) = refl
mulCommRows (P.s4 zer neg zer pos) = refl
mulCommRows (P.s4 pos neg zer pos) = refl
mulCommRows (P.s4 neg neg zer pos) = refl
mulCommRows (P.s4 zer zer pos pos) = refl
mulCommRows (P.s4 pos zer pos pos) = refl
mulCommRows (P.s4 neg zer pos pos) = refl
mulCommRows (P.s4 zer pos pos pos) = refl
mulCommRows (P.s4 pos pos pos pos) = refl
mulCommRows (P.s4 neg pos pos pos) = refl
mulCommRows (P.s4 zer neg pos pos) = refl
mulCommRows (P.s4 pos neg pos pos) = refl
mulCommRows (P.s4 neg neg pos pos) = refl
mulCommRows (P.s4 zer zer neg pos) = refl
mulCommRows (P.s4 pos zer neg pos) = refl
mulCommRows (P.s4 neg zer neg pos) = refl
mulCommRows (P.s4 zer pos neg pos) = refl
mulCommRows (P.s4 pos pos neg pos) = refl
mulCommRows (P.s4 neg pos neg pos) = refl
mulCommRows (P.s4 zer neg neg pos) = refl
mulCommRows (P.s4 pos neg neg pos) = refl
mulCommRows (P.s4 neg neg neg pos) = refl
mulCommRows (P.s4 zer zer zer neg) = refl
mulCommRows (P.s4 pos zer zer neg) = refl
mulCommRows (P.s4 neg zer zer neg) = refl
mulCommRows (P.s4 zer pos zer neg) = refl
mulCommRows (P.s4 pos pos zer neg) = refl
mulCommRows (P.s4 neg pos zer neg) = refl
mulCommRows (P.s4 zer neg zer neg) = refl
mulCommRows (P.s4 pos neg zer neg) = refl
mulCommRows (P.s4 neg neg zer neg) = refl
mulCommRows (P.s4 zer zer pos neg) = refl
mulCommRows (P.s4 pos zer pos neg) = refl
mulCommRows (P.s4 neg zer pos neg) = refl
mulCommRows (P.s4 zer pos pos neg) = refl
mulCommRows (P.s4 pos pos pos neg) = refl
mulCommRows (P.s4 neg pos pos neg) = refl
mulCommRows (P.s4 zer neg pos neg) = refl
mulCommRows (P.s4 pos neg pos neg) = refl
mulCommRows (P.s4 neg neg pos neg) = refl
mulCommRows (P.s4 zer zer neg neg) = refl
mulCommRows (P.s4 pos zer neg neg) = refl
mulCommRows (P.s4 neg zer neg neg) = refl
mulCommRows (P.s4 zer pos neg neg) = refl
mulCommRows (P.s4 pos pos neg neg) = refl
mulCommRows (P.s4 neg pos neg neg) = refl
mulCommRows (P.s4 zer neg neg neg) = refl
mulCommRows (P.s4 pos neg neg neg) = refl
mulCommRows (P.s4 neg neg neg neg) = refl

mulComm : (x y : P.Symplectic4) → polynomialMultiply x y ≡ polynomialMultiply y x
mulComm x y = eq4Sound (polynomialMultiply x y) (polynomialMultiply y x) (all4Sound (mulCommCheck x) (mulCommRows x) y)

addCommCheck : P.Symplectic4 → P.Symplectic4 → Bool
addCommCheck x y = eq4 (sum4 x y) (sum4 y x)

addCommRows : (x : P.Symplectic4) → all4 (addCommCheck x) ≡ true
addCommRows (P.s4 zer zer zer zer) = refl
addCommRows (P.s4 pos zer zer zer) = refl
addCommRows (P.s4 neg zer zer zer) = refl
addCommRows (P.s4 zer pos zer zer) = refl
addCommRows (P.s4 pos pos zer zer) = refl
addCommRows (P.s4 neg pos zer zer) = refl
addCommRows (P.s4 zer neg zer zer) = refl
addCommRows (P.s4 pos neg zer zer) = refl
addCommRows (P.s4 neg neg zer zer) = refl
addCommRows (P.s4 zer zer pos zer) = refl
addCommRows (P.s4 pos zer pos zer) = refl
addCommRows (P.s4 neg zer pos zer) = refl
addCommRows (P.s4 zer pos pos zer) = refl
addCommRows (P.s4 pos pos pos zer) = refl
addCommRows (P.s4 neg pos pos zer) = refl
addCommRows (P.s4 zer neg pos zer) = refl
addCommRows (P.s4 pos neg pos zer) = refl
addCommRows (P.s4 neg neg pos zer) = refl
addCommRows (P.s4 zer zer neg zer) = refl
addCommRows (P.s4 pos zer neg zer) = refl
addCommRows (P.s4 neg zer neg zer) = refl
addCommRows (P.s4 zer pos neg zer) = refl
addCommRows (P.s4 pos pos neg zer) = refl
addCommRows (P.s4 neg pos neg zer) = refl
addCommRows (P.s4 zer neg neg zer) = refl
addCommRows (P.s4 pos neg neg zer) = refl
addCommRows (P.s4 neg neg neg zer) = refl
addCommRows (P.s4 zer zer zer pos) = refl
addCommRows (P.s4 pos zer zer pos) = refl
addCommRows (P.s4 neg zer zer pos) = refl
addCommRows (P.s4 zer pos zer pos) = refl
addCommRows (P.s4 pos pos zer pos) = refl
addCommRows (P.s4 neg pos zer pos) = refl
addCommRows (P.s4 zer neg zer pos) = refl
addCommRows (P.s4 pos neg zer pos) = refl
addCommRows (P.s4 neg neg zer pos) = refl
addCommRows (P.s4 zer zer pos pos) = refl
addCommRows (P.s4 pos zer pos pos) = refl
addCommRows (P.s4 neg zer pos pos) = refl
addCommRows (P.s4 zer pos pos pos) = refl
addCommRows (P.s4 pos pos pos pos) = refl
addCommRows (P.s4 neg pos pos pos) = refl
addCommRows (P.s4 zer neg pos pos) = refl
addCommRows (P.s4 pos neg pos pos) = refl
addCommRows (P.s4 neg neg pos pos) = refl
addCommRows (P.s4 zer zer neg pos) = refl
addCommRows (P.s4 pos zer neg pos) = refl
addCommRows (P.s4 neg zer neg pos) = refl
addCommRows (P.s4 zer pos neg pos) = refl
addCommRows (P.s4 pos pos neg pos) = refl
addCommRows (P.s4 neg pos neg pos) = refl
addCommRows (P.s4 zer neg neg pos) = refl
addCommRows (P.s4 pos neg neg pos) = refl
addCommRows (P.s4 neg neg neg pos) = refl
addCommRows (P.s4 zer zer zer neg) = refl
addCommRows (P.s4 pos zer zer neg) = refl
addCommRows (P.s4 neg zer zer neg) = refl
addCommRows (P.s4 zer pos zer neg) = refl
addCommRows (P.s4 pos pos zer neg) = refl
addCommRows (P.s4 neg pos zer neg) = refl
addCommRows (P.s4 zer neg zer neg) = refl
addCommRows (P.s4 pos neg zer neg) = refl
addCommRows (P.s4 neg neg zer neg) = refl
addCommRows (P.s4 zer zer pos neg) = refl
addCommRows (P.s4 pos zer pos neg) = refl
addCommRows (P.s4 neg zer pos neg) = refl
addCommRows (P.s4 zer pos pos neg) = refl
addCommRows (P.s4 pos pos pos neg) = refl
addCommRows (P.s4 neg pos pos neg) = refl
addCommRows (P.s4 zer neg pos neg) = refl
addCommRows (P.s4 pos neg pos neg) = refl
addCommRows (P.s4 neg neg pos neg) = refl
addCommRows (P.s4 zer zer neg neg) = refl
addCommRows (P.s4 pos zer neg neg) = refl
addCommRows (P.s4 neg zer neg neg) = refl
addCommRows (P.s4 zer pos neg neg) = refl
addCommRows (P.s4 pos pos neg neg) = refl
addCommRows (P.s4 neg pos neg neg) = refl
addCommRows (P.s4 zer neg neg neg) = refl
addCommRows (P.s4 pos neg neg neg) = refl
addCommRows (P.s4 neg neg neg neg) = refl

addComm : (x y : P.Symplectic4) → sum4 x y ≡ sum4 y x
addComm x y = eq4Sound (sum4 x y) (sum4 y x) (all4Sound (addCommCheck x) (addCommRows x) y)


quotientMulAssoc : ∀ x y z → F.multiply (F.multiply x y) z ≡ F.multiply x (F.multiply y z)
quotientMulAssoc x y z = coordInjective _ _
  (trans (mulCoord (F.multiply x y) z)
    (trans (cong (λ q → polynomialMultiply q (coord z)) (mulCoord x y))
      (trans (mulAssoc (coord x) (coord y) (coord z))
        (trans (cong (polynomialMultiply (coord x)) (sym (mulCoord y z)))
          (sym (mulCoord x (F.multiply y z)))))))

quotientAddAssoc : ∀ x y z → F.add (F.add x y) z ≡ F.add x (F.add y z)
quotientAddAssoc x y z = coordInjective _ _
  (trans (addCoord (F.add x y) z)
    (trans (cong (λ q → sum4 q (coord z)) (addCoord x y))
      (trans (addAssoc (coord x) (coord y) (coord z))
        (trans (cong (sum4 (coord x)) (sym (addCoord y z)))
          (sym (addCoord x (F.add y z)))))))

quotientMulComm : ∀ x y → F.multiply x y ≡ F.multiply y x
quotientMulComm x y = coordInjective _ _
  (trans (mulCoord x y) (trans (mulComm (coord x) (coord y)) (sym (mulCoord y x))))

quotientAddComm : ∀ x y → F.add x y ≡ F.add y x
quotientAddComm x y = coordInjective _ _
  (trans (addCoord x y) (trans (addComm (coord x) (coord y)) (sym (addCoord y x))))

quotientDistrib : ∀ x y z → F.multiply x (F.add y z) ≡ F.add (F.multiply x y) (F.multiply x z)
quotientDistrib x y z = coordInjective _ _
  (trans (mulCoord x (F.add y z))
    (trans (cong (polynomialMultiply (coord x)) (addCoord y z))
      (trans (leftDistrib (coord x) (coord y) (coord z))
        (trans (cong₂ sum4 (sym (mulCoord x y)) (sym (mulCoord x z)))
          (sym (addCoord (F.multiply x y) (F.multiply x z)))))))

addZero : (x : P.Symplectic4) → F.add x F.zero ≡ x
addZero (P.s4 zer zer zer zer) = refl
addZero (P.s4 pos zer zer zer) = refl
addZero (P.s4 neg zer zer zer) = refl
addZero (P.s4 zer pos zer zer) = refl
addZero (P.s4 pos pos zer zer) = refl
addZero (P.s4 neg pos zer zer) = refl
addZero (P.s4 zer neg zer zer) = refl
addZero (P.s4 pos neg zer zer) = refl
addZero (P.s4 neg neg zer zer) = refl
addZero (P.s4 zer zer pos zer) = refl
addZero (P.s4 pos zer pos zer) = refl
addZero (P.s4 neg zer pos zer) = refl
addZero (P.s4 zer pos pos zer) = refl
addZero (P.s4 pos pos pos zer) = refl
addZero (P.s4 neg pos pos zer) = refl
addZero (P.s4 zer neg pos zer) = refl
addZero (P.s4 pos neg pos zer) = refl
addZero (P.s4 neg neg pos zer) = refl
addZero (P.s4 zer zer neg zer) = refl
addZero (P.s4 pos zer neg zer) = refl
addZero (P.s4 neg zer neg zer) = refl
addZero (P.s4 zer pos neg zer) = refl
addZero (P.s4 pos pos neg zer) = refl
addZero (P.s4 neg pos neg zer) = refl
addZero (P.s4 zer neg neg zer) = refl
addZero (P.s4 pos neg neg zer) = refl
addZero (P.s4 neg neg neg zer) = refl
addZero (P.s4 zer zer zer pos) = refl
addZero (P.s4 pos zer zer pos) = refl
addZero (P.s4 neg zer zer pos) = refl
addZero (P.s4 zer pos zer pos) = refl
addZero (P.s4 pos pos zer pos) = refl
addZero (P.s4 neg pos zer pos) = refl
addZero (P.s4 zer neg zer pos) = refl
addZero (P.s4 pos neg zer pos) = refl
addZero (P.s4 neg neg zer pos) = refl
addZero (P.s4 zer zer pos pos) = refl
addZero (P.s4 pos zer pos pos) = refl
addZero (P.s4 neg zer pos pos) = refl
addZero (P.s4 zer pos pos pos) = refl
addZero (P.s4 pos pos pos pos) = refl
addZero (P.s4 neg pos pos pos) = refl
addZero (P.s4 zer neg pos pos) = refl
addZero (P.s4 pos neg pos pos) = refl
addZero (P.s4 neg neg pos pos) = refl
addZero (P.s4 zer zer neg pos) = refl
addZero (P.s4 pos zer neg pos) = refl
addZero (P.s4 neg zer neg pos) = refl
addZero (P.s4 zer pos neg pos) = refl
addZero (P.s4 pos pos neg pos) = refl
addZero (P.s4 neg pos neg pos) = refl
addZero (P.s4 zer neg neg pos) = refl
addZero (P.s4 pos neg neg pos) = refl
addZero (P.s4 neg neg neg pos) = refl
addZero (P.s4 zer zer zer neg) = refl
addZero (P.s4 pos zer zer neg) = refl
addZero (P.s4 neg zer zer neg) = refl
addZero (P.s4 zer pos zer neg) = refl
addZero (P.s4 pos pos zer neg) = refl
addZero (P.s4 neg pos zer neg) = refl
addZero (P.s4 zer neg zer neg) = refl
addZero (P.s4 pos neg zer neg) = refl
addZero (P.s4 neg neg zer neg) = refl
addZero (P.s4 zer zer pos neg) = refl
addZero (P.s4 pos zer pos neg) = refl
addZero (P.s4 neg zer pos neg) = refl
addZero (P.s4 zer pos pos neg) = refl
addZero (P.s4 pos pos pos neg) = refl
addZero (P.s4 neg pos pos neg) = refl
addZero (P.s4 zer neg pos neg) = refl
addZero (P.s4 pos neg pos neg) = refl
addZero (P.s4 neg neg pos neg) = refl
addZero (P.s4 zer zer neg neg) = refl
addZero (P.s4 pos zer neg neg) = refl
addZero (P.s4 neg zer neg neg) = refl
addZero (P.s4 zer pos neg neg) = refl
addZero (P.s4 pos pos neg neg) = refl
addZero (P.s4 neg pos neg neg) = refl
addZero (P.s4 zer neg neg neg) = refl
addZero (P.s4 pos neg neg neg) = refl
addZero (P.s4 neg neg neg neg) = refl

mulOne : (x : P.Symplectic4) → F.multiply x F.one ≡ x
mulOne (P.s4 zer zer zer zer) = refl
mulOne (P.s4 pos zer zer zer) = refl
mulOne (P.s4 neg zer zer zer) = refl
mulOne (P.s4 zer pos zer zer) = refl
mulOne (P.s4 pos pos zer zer) = refl
mulOne (P.s4 neg pos zer zer) = refl
mulOne (P.s4 zer neg zer zer) = refl
mulOne (P.s4 pos neg zer zer) = refl
mulOne (P.s4 neg neg zer zer) = refl
mulOne (P.s4 zer zer pos zer) = refl
mulOne (P.s4 pos zer pos zer) = refl
mulOne (P.s4 neg zer pos zer) = refl
mulOne (P.s4 zer pos pos zer) = refl
mulOne (P.s4 pos pos pos zer) = refl
mulOne (P.s4 neg pos pos zer) = refl
mulOne (P.s4 zer neg pos zer) = refl
mulOne (P.s4 pos neg pos zer) = refl
mulOne (P.s4 neg neg pos zer) = refl
mulOne (P.s4 zer zer neg zer) = refl
mulOne (P.s4 pos zer neg zer) = refl
mulOne (P.s4 neg zer neg zer) = refl
mulOne (P.s4 zer pos neg zer) = refl
mulOne (P.s4 pos pos neg zer) = refl
mulOne (P.s4 neg pos neg zer) = refl
mulOne (P.s4 zer neg neg zer) = refl
mulOne (P.s4 pos neg neg zer) = refl
mulOne (P.s4 neg neg neg zer) = refl
mulOne (P.s4 zer zer zer pos) = refl
mulOne (P.s4 pos zer zer pos) = refl
mulOne (P.s4 neg zer zer pos) = refl
mulOne (P.s4 zer pos zer pos) = refl
mulOne (P.s4 pos pos zer pos) = refl
mulOne (P.s4 neg pos zer pos) = refl
mulOne (P.s4 zer neg zer pos) = refl
mulOne (P.s4 pos neg zer pos) = refl
mulOne (P.s4 neg neg zer pos) = refl
mulOne (P.s4 zer zer pos pos) = refl
mulOne (P.s4 pos zer pos pos) = refl
mulOne (P.s4 neg zer pos pos) = refl
mulOne (P.s4 zer pos pos pos) = refl
mulOne (P.s4 pos pos pos pos) = refl
mulOne (P.s4 neg pos pos pos) = refl
mulOne (P.s4 zer neg pos pos) = refl
mulOne (P.s4 pos neg pos pos) = refl
mulOne (P.s4 neg neg pos pos) = refl
mulOne (P.s4 zer zer neg pos) = refl
mulOne (P.s4 pos zer neg pos) = refl
mulOne (P.s4 neg zer neg pos) = refl
mulOne (P.s4 zer pos neg pos) = refl
mulOne (P.s4 pos pos neg pos) = refl
mulOne (P.s4 neg pos neg pos) = refl
mulOne (P.s4 zer neg neg pos) = refl
mulOne (P.s4 pos neg neg pos) = refl
mulOne (P.s4 neg neg neg pos) = refl
mulOne (P.s4 zer zer zer neg) = refl
mulOne (P.s4 pos zer zer neg) = refl
mulOne (P.s4 neg zer zer neg) = refl
mulOne (P.s4 zer pos zer neg) = refl
mulOne (P.s4 pos pos zer neg) = refl
mulOne (P.s4 neg pos zer neg) = refl
mulOne (P.s4 zer neg zer neg) = refl
mulOne (P.s4 pos neg zer neg) = refl
mulOne (P.s4 neg neg zer neg) = refl
mulOne (P.s4 zer zer pos neg) = refl
mulOne (P.s4 pos zer pos neg) = refl
mulOne (P.s4 neg zer pos neg) = refl
mulOne (P.s4 zer pos pos neg) = refl
mulOne (P.s4 pos pos pos neg) = refl
mulOne (P.s4 neg pos pos neg) = refl
mulOne (P.s4 zer neg pos neg) = refl
mulOne (P.s4 pos neg pos neg) = refl
mulOne (P.s4 neg neg pos neg) = refl
mulOne (P.s4 zer zer neg neg) = refl
mulOne (P.s4 pos zer neg neg) = refl
mulOne (P.s4 neg zer neg neg) = refl
mulOne (P.s4 zer pos neg neg) = refl
mulOne (P.s4 pos pos neg neg) = refl
mulOne (P.s4 neg pos neg neg) = refl
mulOne (P.s4 zer neg neg neg) = refl
mulOne (P.s4 pos neg neg neg) = refl
mulOne (P.s4 neg neg neg neg) = refl

addInverse : (x : P.Symplectic4) → F.add x (G.antipode x) ≡ F.zero
addInverse (P.s4 zer zer zer zer) = refl
addInverse (P.s4 pos zer zer zer) = refl
addInverse (P.s4 neg zer zer zer) = refl
addInverse (P.s4 zer pos zer zer) = refl
addInverse (P.s4 pos pos zer zer) = refl
addInverse (P.s4 neg pos zer zer) = refl
addInverse (P.s4 zer neg zer zer) = refl
addInverse (P.s4 pos neg zer zer) = refl
addInverse (P.s4 neg neg zer zer) = refl
addInverse (P.s4 zer zer pos zer) = refl
addInverse (P.s4 pos zer pos zer) = refl
addInverse (P.s4 neg zer pos zer) = refl
addInverse (P.s4 zer pos pos zer) = refl
addInverse (P.s4 pos pos pos zer) = refl
addInverse (P.s4 neg pos pos zer) = refl
addInverse (P.s4 zer neg pos zer) = refl
addInverse (P.s4 pos neg pos zer) = refl
addInverse (P.s4 neg neg pos zer) = refl
addInverse (P.s4 zer zer neg zer) = refl
addInverse (P.s4 pos zer neg zer) = refl
addInverse (P.s4 neg zer neg zer) = refl
addInverse (P.s4 zer pos neg zer) = refl
addInverse (P.s4 pos pos neg zer) = refl
addInverse (P.s4 neg pos neg zer) = refl
addInverse (P.s4 zer neg neg zer) = refl
addInverse (P.s4 pos neg neg zer) = refl
addInverse (P.s4 neg neg neg zer) = refl
addInverse (P.s4 zer zer zer pos) = refl
addInverse (P.s4 pos zer zer pos) = refl
addInverse (P.s4 neg zer zer pos) = refl
addInverse (P.s4 zer pos zer pos) = refl
addInverse (P.s4 pos pos zer pos) = refl
addInverse (P.s4 neg pos zer pos) = refl
addInverse (P.s4 zer neg zer pos) = refl
addInverse (P.s4 pos neg zer pos) = refl
addInverse (P.s4 neg neg zer pos) = refl
addInverse (P.s4 zer zer pos pos) = refl
addInverse (P.s4 pos zer pos pos) = refl
addInverse (P.s4 neg zer pos pos) = refl
addInverse (P.s4 zer pos pos pos) = refl
addInverse (P.s4 pos pos pos pos) = refl
addInverse (P.s4 neg pos pos pos) = refl
addInverse (P.s4 zer neg pos pos) = refl
addInverse (P.s4 pos neg pos pos) = refl
addInverse (P.s4 neg neg pos pos) = refl
addInverse (P.s4 zer zer neg pos) = refl
addInverse (P.s4 pos zer neg pos) = refl
addInverse (P.s4 neg zer neg pos) = refl
addInverse (P.s4 zer pos neg pos) = refl
addInverse (P.s4 pos pos neg pos) = refl
addInverse (P.s4 neg pos neg pos) = refl
addInverse (P.s4 zer neg neg pos) = refl
addInverse (P.s4 pos neg neg pos) = refl
addInverse (P.s4 neg neg neg pos) = refl
addInverse (P.s4 zer zer zer neg) = refl
addInverse (P.s4 pos zer zer neg) = refl
addInverse (P.s4 neg zer zer neg) = refl
addInverse (P.s4 zer pos zer neg) = refl
addInverse (P.s4 pos pos zer neg) = refl
addInverse (P.s4 neg pos zer neg) = refl
addInverse (P.s4 zer neg zer neg) = refl
addInverse (P.s4 pos neg zer neg) = refl
addInverse (P.s4 neg neg zer neg) = refl
addInverse (P.s4 zer zer pos neg) = refl
addInverse (P.s4 pos zer pos neg) = refl
addInverse (P.s4 neg zer pos neg) = refl
addInverse (P.s4 zer pos pos neg) = refl
addInverse (P.s4 pos pos pos neg) = refl
addInverse (P.s4 neg pos pos neg) = refl
addInverse (P.s4 zer neg pos neg) = refl
addInverse (P.s4 pos neg pos neg) = refl
addInverse (P.s4 neg neg pos neg) = refl
addInverse (P.s4 zer zer neg neg) = refl
addInverse (P.s4 pos zer neg neg) = refl
addInverse (P.s4 neg zer neg neg) = refl
addInverse (P.s4 zer pos neg neg) = refl
addInverse (P.s4 pos pos neg neg) = refl
addInverse (P.s4 neg pos neg neg) = refl
addInverse (P.s4 zer neg neg neg) = refl
addInverse (P.s4 pos neg neg neg) = refl
addInverse (P.s4 neg neg neg neg) = refl

-- Existing T.quarticPuncturedInverse79 and Fermat80 are retained on
-- the original Kernel4 subtype. No new nonzero subtype or field axiom.

-- Transport the existing inverse proof from the actual punctured source,
-- including its original support witness rather than inventing a subtype.
inverseOf : K.PuncturedKernel4 → P.Symplectic4
inverseOf p = F.fromField (T.toOriginalKernel4 (T.power79 (T.fromOriginalKernel4 (proj₁ p))))

inverseExact : (p : K.PuncturedKernel4) → F.multiply (F.fromField (proj₁ p)) (inverseOf p) ≡ F.one
inverseExact p =
  trans (cong₂ (λ a b → F.fromField (T.quarticMultiply a b))
    (F.fieldRight (proj₁ p))
    (F.fieldRight (T.toOriginalKernel4 (T.power79 (T.fromOriginalKernel4 (proj₁ p))))))
    (cong F.fromField
      (cong T.toOriginalKernel4
        (trans (cong (T.times81 (T.fromOriginalKernel4 (proj₁ p)))
          (T.fromAfterToTower (T.power79 (T.fromOriginalKernel4 (proj₁ p)))))
          (T.quarticPuncturedInverse79 p))))

inverseExactLeft : (p : K.PuncturedKernel4) → F.multiply (inverseOf p) (F.fromField (proj₁ p)) ≡ F.one
inverseExactLeft p = trans (quotientMulComm (inverseOf p) (F.fromField (proj₁ p))) (inverseExact p)
