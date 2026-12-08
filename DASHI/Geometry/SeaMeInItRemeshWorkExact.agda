module DASHI.Geometry.SeaMeInItRemeshWorkExact where

open import DASHI.Core.Prelude
import DASHI.Core.ObserverIncomparabilityTypedJoinExact as Join
import DASHI.Core.ObserverRefinementLatticeExact as Obs

-- JMD / DASHI integration. Classical common refinement and adjoint
-- work transport are prior art. The joint address does not identify
-- the two carriers or assert that every observation is invertible.
commonAddress : ∀ {X A B : Set}
  (source : X → A) (target : X → B) →
  Join.LeastTypedObservationJoin source target
commonAddress = Join.canonicalLeastTypedObservationJoin

addressRefinement : ∀ {X A B C : Set}
  (source : X → A) (target : X → B) (fine : X → C) →
  Obs.Refines source fine → Obs.Refines target fine →
  Obs.Refines (Obs.pairObserver source target) fine
addressRefinement = Join.jointLeastCommonRefinement

-- Concrete nonnegative finite three-corner work identity. Rational/
-- signed real arithmetic and moving-normal differentiation are separate
-- analytic producers; this is not a proof of the floating FEM kernel.
weightedPoint : Nat → Nat → Nat → Nat → Nat → Nat → Nat
weightedPoint a b c x y z = a * x + (b * y + c * z)

threeCornerWork :
  (q a b c x y z : Nat) →
  q * weightedPoint a b c x y z ≡
  weightedPoint (q * a) (q * b) (q * c) x y z
threeCornerWork q a b c x y z =
  trans (*-distribˡ-+ q (a * x) (b * y + c * z))
    (cong₂ _+_ (sym (*-assoc q a x))
      (trans (*-distribˡ-+ q (b * y) (c * z))
        (cong₂ _+_ (sym (*-assoc q b y)) (sym (*-assoc q c z)))))

-- Once the producer pays the actual dual laws, composition requires
-- no additional independence, isometry, or inverse hypothesis.
record WorkDual (V F W G R : Set)
  (pairV : F → V → R) (pairW : G → W → R) : Set where
  field
    tangent : V → W
    pullback : G → F
    work : (g : G) (v : V) → pairW g (tangent v) ≡ pairV (pullback g) v

open WorkDual public

composeWork : ∀ {V F W G U H R : Set}
  {pv : F → V → R} {pw : G → W → R} {pu : H → U → R} →
  WorkDual V F W G R pv pw → WorkDual W G U H R pw pu →
  WorkDual V F U H R pv pu
composeWork a b = record
  { tangent = λ v → tangent b (tangent a v)
  ; pullback = λ h → pullback a (pullback b h)
  ; work = λ h v → trans (work b h (tangent a v)) (work a (pullback b h) v)
  }

-- Two source fields can agree at the coarse observer and differ on
-- fine material detail. A reverse projection is not thereby an inverse.
data Detail : Set where
  flat ridge : Detail

coarse : Detail → Nat
coarse _ = 1

fine : Detail → Nat
fine flat = 0
fine ridge = 2

coarseDoesNotRecover : (r : Nat → Detail) →
  ((x : Detail) → r (coarse x) ≡ x) → ⊥
coarseDoesNotRecover r law with trans (sym (law flat)) (law ridge)
... | ()
