module DASHI.Cognition.Teleodynamics.E8PhaseMarkedFibreReopeningExact where

-- Johl Brown / DASHI, ChatGPT-assisted; classical C3 DFT and torus
-- characters retain their prior art. Native local coefficient reopening,
-- not a new Fourier implementation. Concrete root-fibre selection is
-- audited separately by check_e8_phase_marked_fibre.cjs.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; -_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import Data.Rational.Tactic.RingSolver as Ring
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Physics.Closure.SSPPrimeLane369DepthWheelCantorBridge as P
import DASHI.Core.CoarseFineRelativeFibreExact as Fibre
import DASHI.Cognition.Teleodynamics.E8RamifiedDepthAverageExact as Wave

Signal : Set
Signal = C.Triple C.Cyclotomic3

-- Each affine line has an offset a and nonzero direction d.
data Direction : Set where
  positive negative : Direction

-- Raw marked sums: unmarked, positive covector, negative covector.
-- The row formulas deliberately use actual phases, not inferred DFT rows.
marked : C.Phase → Direction → Signal → Signal
marked a positive (C.triple x y z) = C.triple
  (x C.+C y C.+C z)
  (C.root a C.*C (x C.+C (C.omega C.*C y) C.+C (C.omega2 C.*C z)))
  (C.conjC (C.root a) C.*C (x C.+C (C.omega2 C.*C y) C.+C (C.omega C.*C z)))
marked a negative (C.triple x y z) = C.triple
  (x C.+C y C.+C z)
  (C.root a C.*C (x C.+C (C.omega2 C.*C y) C.+C (C.omega C.*C z)))
  (C.conjC (C.root a) C.*C (x C.+C (C.omega C.*C y) C.+C (C.omega2 C.*C z)))

-- Dephase and put the two nontrivial rows in the original forward1 order.
unmark : C.Phase → Direction → Signal → Signal
unmark a positive (C.triple s p q) =
  C.triple s (C.root a C.*C q) (C.conjC (C.root a) C.*C p)
unmark a negative (C.triple s p q) =
  C.triple s (C.conjC (C.root a) C.*C p) (C.root a C.*C q)

dephase : (a : C.Phase) (d : Direction) (f : Signal) →
  unmark a d (marked a d f) ≡ C.forward1 f
dephase P.phase-0 positive (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
dephase P.phase-0 negative (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
dephase P.phase-1 positive (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
dephase P.phase-1 negative (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
dephase P.phase-2 positive (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
dephase P.phase-2 negative (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)

reopen : C.Phase → Direction → Signal → Signal
reopen a d f = C.inverse1 (unmark a d f)

markedReopen : (a : C.Phase) (d : Direction) (f : Signal) →
  reopen a d (marked a d f) ≡ f
markedReopen a d f =
  trans (cong C.inverse1 (dephase a d f)) (C.oneDimensionalFourierInversion f)

coarse : Signal → C.Cyclotomic3
coarse f = C.t0 (C.forward1 f)

residual : C.Phase → Direction → Signal → C.Cyclotomic3 × C.Cyclotomic3
residual a d f = C.t1 (marked a d f) , C.t2 (marked a d f)

coarseMarked : (a : C.Phase) (d : Direction) (f : Signal) →
  C.t0 (marked a d f) ≡ coarse f
coarseMarked a positive (C.triple x y z) = refl
coarseMarked a negative (C.triple x y z) = refl

assemble : (a : C.Phase) (d : Direction) (f : Signal) →
  C.triple (coarse f) (proj₁ (residual a d f)) (proj₂ (residual a d f))
  ≡ marked a d f
assemble a positive (C.triple x y z) = refl
assemble a negative (C.triple x y z) = refl

-- Actual J+1-style acquisition receiver: the retained unmarked
-- coefficient plus BOTH marked residuals determines any complex triple.
-- The consumer must acquire the marks; the coarse sum does not imply them.
fibre : C.Phase → Direction → Fibre.CoarseFineReopening Signal
fibre a d = Fibre.coarseFineReopening
  C.Cyclotomic3 (C.Cyclotomic3 × C.Cyclotomic3)
  coarse (residual a d)
  (λ s r → reopen a d (C.triple s (proj₁ r) (proj₂ r)))
  (λ f → trans (cong (reopen a d) (assemble a d f)) (markedReopen a d f))

consumerReopens : ∀ {Y : Set} (a : C.Phase) (d : Direction)
  (consumer : Signal → Y) (f : Signal) →
  consumer (reopen a d (marked a d f)) ≡ consumer f
consumerReopens a d consumer f = cong consumer (markedReopen a d f)

-- Full six-root-of-unity gauges consume the original Q(ω) scalar ring.
data Unit6 : Set where
  u0 u1 u2 u3 u4 u5 : Unit6

unit : Unit6 → C.Cyclotomic3
unit u0 = C.oneC
unit u1 = C.cyc 1ℚ 1ℚ
unit u2 = C.omega
unit u3 = C.cyc (- 1ℚ) 0ℚ
unit u4 = C.omega2
unit u5 = C.cyc 0ℚ (- 1ℚ)

unitNorm : (u : Unit6) → C.conjC (unit u) C.*C unit u ≡ C.oneC
unitNorm u0 = C.cyc-ext Ring.solve-∀ Ring.solve-∀
unitNorm u1 = C.cyc-ext Ring.solve-∀ Ring.solve-∀
unitNorm u2 = C.cyc-ext Ring.solve-∀ Ring.solve-∀
unitNorm u3 = C.cyc-ext Ring.solve-∀ Ring.solve-∀
unitNorm u4 = C.cyc-ext Ring.solve-∀ Ring.solve-∀
unitNorm u5 = C.cyc-ext Ring.solve-∀ Ring.solve-∀

oneLeft : (x : C.Cyclotomic3) → C.oneC C.*C x ≡ x
oneLeft (C.cyc a b) = C.cyc-ext Ring.solve-∀ Ring.solve-∀

-- P'_{σi,σj}=s_i P_ij conj(s_j); arbitrary cyclotomic entries.
gauge : Unit6 → Unit6 → C.Cyclotomic3 → C.Cyclotomic3
gauge i j p = (unit i C.*C p) C.*C C.conjC (unit j)

gaugeIntertwines : (i j : Unit6) (p x : C.Cyclotomic3) →
  gauge i j p C.*C (unit j C.*C x) ≡ unit i C.*C (p C.*C x)
gaugeIntertwines i j p x =
  trans (C.mulAssociative (unit i C.*C p) (C.conjC (unit j)) (unit j C.*C x))
    (trans (cong (λ t → (unit i C.*C p) C.*C t)
                 (sym (C.mulAssociative (C.conjC (unit j)) (unit j) x)))
      (trans (cong (λ t → (unit i C.*C p) C.*C (t C.*C x)) (unitNorm j))
        (trans (cong (λ t → (unit i C.*C p) C.*C t) (oneLeft x))
          (C.mulAssociative (unit i) p x))))

-- A normalizer reversing the C3 orbit exchanges the two nontrivial
-- modes. This is linear permutation of coefficients, not scalar conjugation.
reverseOrbit : Signal → Signal
reverseOrbit (C.triple x y z) = C.triple x z y

reverseFourier : (f : Signal) →
  C.forward1 (reverseOrbit f) ≡ reverseOrbit (C.forward1 f)
reverseFourier (C.triple (C.cyc a b) (C.cyc c d) (C.cyc e f)) =
  C.triple-ext (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
    (C.cyc-ext Ring.solve-∀ Ring.solve-∀)
