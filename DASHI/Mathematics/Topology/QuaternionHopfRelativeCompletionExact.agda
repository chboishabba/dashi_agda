module DASHI.Mathematics.Topology.QuaternionHopfRelativeCompletionExact where

-- Classical normalized quaternion-column Gram projection. JMD/DASHI:
-- reuse the actual Wilson quaternion, Hopf radius and unit-orbit owners.
-- Division-free relative witness; no pole case and no new real axioms.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _/_)
open import Data.Integer.Base using (+_)
import Data.Rational.Tactic.RingSolver as Ring
open import DASHI.Physics.YangMills.BalabanP33RationalQuaternionWilsonSecondVariationExact as Q using
  (RationalQuaternion; _*q_; _+q_)
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as C
import DASHI.Mathematics.Topology.QuaternionHopfRadiusExact as H
import DASHI.Mathematics.Topology.QuaternionHopfUnitOrbitExact as O

N : RationalQuaternion → ℚ
N = C.quaternionNormSq
bar : RationalQuaternion → RationalQuaternion
bar = C.quaternionConjugate
assoc : (a b c : RationalQuaternion) → (a *q b) *q c ≡ a *q (b *q c)
assoc = Q.quaternionMultiplyAssociative

half : ℚ
half = + 1 / 2

firstFromSumDiff : (a b : ℚ) → half * ((a + b) + (a - b)) ≡ a
firstFromSumDiff = Ring.solve-∀

secondFromSumDiff : (a b : ℚ) → half * ((a + b) - (a - b)) ≡ b
secondFromSumDiff = Ring.solve-∀

halfDouble : (x : RationalQuaternion) →
  H.scaleQuaternion half (H.scaleQuaternion (+ 2 / 1) x) ≡ x
halfDouble (Q.quat a b c d) = Q.quaternionExt
  (Ring.solve-∀ a) (Ring.solve-∀ b) (Ring.solve-∀ c) (Ring.solve-∀ d)

record GramEqual (a b c d : RationalQuaternion) : Set where
  field
    firstNorm : N a ≡ N c
    secondNorm : N b ≡ N d
    cross : a *q bar b ≡ c *q bar d
open GramEqual

fromHopf : (a b c d : RationalQuaternion) →
  N a + N b ≡ 1ℚ → N c + N d ≡ 1ℚ →
  H.hopfScalar a b ≡ H.hopfScalar c d →
  H.hopfQuaternion a b ≡ H.hopfQuaternion c d →
  GramEqual a b c d
fromHopf a b c d ab cd s q = record
  { firstNorm = trans (sym (firstFromSumDiff (N a) (N b)))
      (trans (cong (half *_) (cong₂ _+_ (trans ab (sym cd)) s))
        (firstFromSumDiff (N c) (N d)))
  ; secondNorm = trans (sym (secondFromSumDiff (N a) (N b)))
      (trans (cong (half *_) (cong₂ _-_ (trans ab (sym cd)) s))
        (secondFromSumDiff (N c) (N d)))
  ; cross = trans (sym (halfDouble (a *q bar b)))
      (trans (cong (H.scaleQuaternion half) q) (halfDouble (c *q bar d)))
  }

reverseCross : (a b c d : RationalQuaternion) →
  a *q bar b ≡ c *q bar d → b *q bar a ≡ d *q bar c
reverseCross a b c d e =
  trans (sym (trans (C.quaternionConjugateReversesProduct a (bar b))
    (cong (λ x → x *q bar a) (C.quaternionConjugateInvolutive b))))
  (trans (cong bar e)
    (trans (C.quaternionConjugateReversesProduct c (bar d))
      (cong (λ x → x *q bar c) (C.quaternionConjugateInvolutive d))))

relative : RationalQuaternion → RationalQuaternion → RationalQuaternion → RationalQuaternion → RationalQuaternion
relative a b c d = (bar a *q c) +q (bar b *q d)

expandRow : (x a b c d : RationalQuaternion) →
  x *q relative a b c d ≡ ((x *q bar a) *q c) +q ((x *q bar b) *q d)
expandRow x a b c d =
  trans (Q.quaternionMultiplyDistributesLeft x (bar a *q c) (bar b *q d))
    (cong₂ _+q_ (sym (assoc x (bar a) c)) (sym (assoc x (bar b) d)))

scalarSum : (p q : ℚ) →
  H.scalarQuaternion p +q H.scalarQuaternion q ≡ H.scalarQuaternion (p + q)
scalarSum p q = Q.quaternionExt (Ring.solve-∀ p q) (Ring.solve-∀)
  (Ring.solve-∀) (Ring.solve-∀)

rightOne : (x : RationalQuaternion) → x *q H.scalarQuaternion 1ℚ ≡ x
rightOne (Q.quat a b c d) = Q.quaternionExt
  (Ring.solve-∀ a b c d) (Ring.solve-∀ a b c d)
  (Ring.solve-∀ a b c d) (Ring.solve-∀ a b c d)

leftOne : (x : RationalQuaternion) → H.scalarQuaternion 1ℚ *q x ≡ x
leftOne (Q.quat a b c d) = Q.quaternionExt
  (Ring.solve-∀ a b c d) (Ring.solve-∀ a b c d)
  (Ring.solve-∀ a b c d) (Ring.solve-∀ a b c d)

unitRow : (x c d : RationalQuaternion) → N c + N d ≡ 1ℚ →
  ((x *q bar c) *q c) +q ((x *q bar d) *q d) ≡ x
unitRow x c d e =
  trans (cong₂ _+q_ (assoc x (bar c) c) (assoc x (bar d) d))
    (trans (sym (Q.quaternionMultiplyDistributesLeft x (bar c *q c) (bar d *q d)))
      (trans (cong (x *q_) (cong₂ _+q_ (H.conjugateTimesQuaternion c) (H.conjugateTimesQuaternion d)))
        (trans (cong (x *q_) (scalarSum (N c) (N d)))
          (trans (cong (λ n → x *q H.scalarQuaternion n) e) (rightOne x)))))

reopenFirst : (a b c d : RationalQuaternion) → GramEqual a b c d →
  N c + N d ≡ 1ℚ → a *q relative a b c d ≡ c
reopenFirst a b c d g cd =
  trans (expandRow a a b c d)
    (trans (cong₂ _+q_
      (cong (_*q c)
        (trans (H.quaternionTimesConjugate a)
          (trans (cong H.scalarQuaternion (firstNorm g)) (sym (H.quaternionTimesConjugate c)))))
      (cong (_*q d) (cross g)))
      (unitRow c c d cd))

reopenSecond : (a b c d : RationalQuaternion) → GramEqual a b c d →
  N c + N d ≡ 1ℚ → b *q relative a b c d ≡ d
reopenSecond a b c d g cd =
  trans (expandRow b a b c d)
    (trans (cong₂ _+q_ (cong (_*q c) (reverseCross a b c d (cross g)))
      (cong (_*q d)
        (trans (H.quaternionTimesConjugate b)
          (trans (cong H.scalarQuaternion (secondNorm g)) (sym (H.quaternionTimesConjugate d))))))
      (unitRow d c d cd))

factorNorm : (a b u : ℚ) → (a + b) * u ≡ a * u + b * u
factorNorm = Ring.solve-∀

relativeUnit : (a b c d : RationalQuaternion) →
  N a + N b ≡ 1ℚ → N c + N d ≡ 1ℚ → GramEqual a b c d →
  N (relative a b c d) ≡ 1ℚ
relativeUnit a b c d ab cd g =
  let u = relative a b c d
      unitLeft : 1ℚ * N u ≡ N u
      unitLeft = Ring.solve-∀ (N u)
  in trans (sym unitLeft)
    (trans (cong (_* N u) (sym ab))
      (trans (factorNorm (N a) (N b) (N u))
        (trans (cong₂ _+_ (sym (C.quaternionNormMultiplicative a u))
                          (sym (C.quaternionNormMultiplicative b u)))
          (trans (cong₂ _+_ (cong N (reopenFirst a b c d g cd))
                            (cong N (reopenSecond a b c d g cd))) cd))))

record ReopenedOrbit (a b c d : RationalQuaternion) : Set where
  field
    witness : O.UnitQuaternion
    relates : O.rightMultiplyPair (O.quaternionPair a b) (O.quaternionValue witness) ≡ O.quaternionPair c d

sameHopfImpliesOrbit : (a b c d : RationalQuaternion) →
  N a + N b ≡ 1ℚ → N c + N d ≡ 1ℚ →
  H.hopfScalar a b ≡ H.hopfScalar c d →
  H.hopfQuaternion a b ≡ H.hopfQuaternion c d → ReopenedOrbit a b c d
sameHopfImpliesOrbit a b c d ab cd s q =
  let g = fromHopf a b c d ab cd s q
  in record
    { witness = O.unitQuaternion (relative a b c d) (relativeUnit a b c d ab cd g)
    ; relates = O.quaternionPairExt (reopenFirst a b c d g cd) (reopenSecond a b c d g cd)
    }

relativeOfAction : (a b u : RationalQuaternion) → N a + N b ≡ 1ℚ →
  relative a b (a *q u) (b *q u) ≡ u
relativeOfAction a b u e =
  trans (cong₂ _+q_ (sym (assoc (bar a) a u)) (sym (assoc (bar b) b u)))
    (trans (sym (Q.quaternionMultiplyDistributesRight (bar a *q a) (bar b *q b) u))
      (trans (cong (_*q u) (cong₂ _+q_ (H.conjugateTimesQuaternion a) (H.conjugateTimesQuaternion b)))
        (trans (cong (_*q u) (scalarSum (N a) (N b)))
          (trans (cong (λ n → H.scalarQuaternion n *q u) e) (leftOne u)))))

uniqueRelative : (a b c d u : RationalQuaternion) → N a + N b ≡ 1ℚ →
  a *q u ≡ c → b *q u ≡ d → relative a b c d ≡ u
uniqueRelative a b c d u e p q =
  trans (cong₂ _+q_ (cong (bar a *q_) (sym p)) (cong (bar b *q_) (sym q)))
    (relativeOfAction a b u e)
