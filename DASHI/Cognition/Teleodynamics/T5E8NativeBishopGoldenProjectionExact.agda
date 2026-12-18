module DASHI.Cognition.Teleodynamics.T5E8NativeBishopGoldenProjectionExact where

-- Johl Brown / DASHI. Complementary exact projectors on the original
-- native eight-mode geometry, using both inverse directions and the
-- original golden eigenmode partition. Classical E8/H4 and
-- Elser--Sloane projection geometry retain credit.
-- This is NOT yet literal Voronoi-window membership.
-- Source-written; kernel acceptance pending.
open import Agda.Builtin.Bool using (Bool; true; false)
import Data.Fin.Base as Fin
import DASHI.Analysis.BishopSetoidComplexExact as C
import DASHI.Analysis.BishopRationalPolynomialEvaluationExact as A
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMetricDataExact as D
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopMatrixExact as M
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopReadbackExact as Read
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopTraceExact as T
import DASHI.Cognition.Teleodynamics.T5E8CoxeterCyclotomicChartExact as Chart
import DASHI.Physics.YangMills.YangMillsSubmissionBishopCutsetExact as Round11
open C using (BishopComplex; zeroC; _+C_; _*C_; _≈C_; ≈C-refl; ≈C-trans; ≈C-sym; addCongruent; mulCongruent)

physicalMode : D.I → Bool
physicalMode Fin.zero = true
physicalMode (Fin.suc Fin.zero) = false
physicalMode (Fin.suc (Fin.suc Fin.zero)) = true
physicalMode (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = false
physicalMode (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = false
physicalMode (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = true
physicalMode (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = false
physicalMode (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = true

keepPhysical keepInternal : M.Vector → M.Vector
keepPhysical x i with physicalMode i
... | true = x i
... | false = zeroC
keepInternal x i with physicalMode i
... | true = zeroC
... | false = x i

physicalCong : ∀ {x y} → (∀ i → x i ≈C y i) → ∀ i → keepPhysical x i ≈C keepPhysical y i
physicalCong eq i with physicalMode i
... | true = eq i
... | false = ≈C-refl zeroC

internalCong : ∀ {x y} → (∀ i → x i ≈C y i) → ∀ i → keepInternal x i ≈C keepInternal y i
internalCong eq i with physicalMode i
... | true = ≈C-refl zeroC
... | false = eq i

physicalIdem : ∀ x i → keepPhysical (keepPhysical x) i ≈C keepPhysical x i
internalIdem : ∀ x i → keepInternal (keepInternal x) i ≈C keepInternal x i
physicalInternalZero : ∀ x i → keepPhysical (keepInternal x) i ≈C zeroC
internalPhysicalZero : ∀ x i → keepInternal (keepPhysical x) i ≈C zeroC
partition : ∀ x i → keepPhysical x i +C keepInternal x i ≈C x i
physicalIdem x Fin.zero = ≈C-refl (x Fin.zero)
physicalIdem x (Fin.suc Fin.zero) = ≈C-refl (zeroC)
physicalIdem x (Fin.suc (Fin.suc Fin.zero)) = ≈C-refl (x (Fin.suc (Fin.suc Fin.zero)))
physicalIdem x (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-refl (zeroC)
physicalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-refl (zeroC)
physicalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
physicalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-refl (zeroC)
physicalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))
internalIdem x Fin.zero = ≈C-refl (zeroC)
internalIdem x (Fin.suc Fin.zero) = ≈C-refl (x (Fin.suc Fin.zero))
internalIdem x (Fin.suc (Fin.suc Fin.zero)) = ≈C-refl (zeroC)
internalIdem x (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-refl (x (Fin.suc (Fin.suc (Fin.suc Fin.zero))))
internalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))
internalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-refl (zeroC)
internalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-refl (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))
internalIdem x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-refl (zeroC)
physicalInternalZero x Fin.zero = ≈C-refl zeroC
physicalInternalZero x (Fin.suc Fin.zero) = ≈C-refl zeroC
physicalInternalZero x (Fin.suc (Fin.suc Fin.zero)) = ≈C-refl zeroC
physicalInternalZero x (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-refl zeroC
physicalInternalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-refl zeroC
physicalInternalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-refl zeroC
physicalInternalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-refl zeroC
physicalInternalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-refl zeroC
internalPhysicalZero x Fin.zero = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc Fin.zero) = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc (Fin.suc Fin.zero)) = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-refl zeroC
internalPhysicalZero x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = ≈C-refl zeroC
partition x Fin.zero = A.addZeroR (x Fin.zero)
partition x (Fin.suc Fin.zero) = A.addZeroL (x (Fin.suc Fin.zero))
partition x (Fin.suc (Fin.suc Fin.zero)) = A.addZeroR (x (Fin.suc (Fin.suc Fin.zero)))
partition x (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = A.addZeroL (x (Fin.suc (Fin.suc (Fin.suc Fin.zero))))
partition x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = A.addZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))
partition x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.addZeroR (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
partition x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = A.addZeroL (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))
partition x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.addZeroR (x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))

-- Since opposite mode is in the same golden sector, all cross-sector
-- metric summands are exactly zero, without a sign approximation.
crossTerm : ∀ z x y i → (T.weightB z i *C keepPhysical x i) *C keepInternal y (T.opposite i) ≈C zeroC
crossTerm z x y Fin.zero = A.mulZeroR (T.weightB z Fin.zero *C x Fin.zero)
crossTerm z x y (Fin.suc Fin.zero) = ≈C-trans (mulCongruent (A.mulZeroR (T.weightB z (Fin.suc Fin.zero))) (≈C-refl (y (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))) (A.mulZeroL (y (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))
crossTerm z x y (Fin.suc (Fin.suc Fin.zero)) = A.mulZeroR (T.weightB z (Fin.suc (Fin.suc Fin.zero)) *C x (Fin.suc (Fin.suc Fin.zero)))
crossTerm z x y (Fin.suc (Fin.suc (Fin.suc Fin.zero))) = ≈C-trans (mulCongruent (A.mulZeroR (T.weightB z (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) (≈C-refl (y (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) (A.mulZeroL (y (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
crossTerm z x y (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))) = ≈C-trans (mulCongruent (A.mulZeroR (T.weightB z (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (≈C-refl (y (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) (A.mulZeroL (y (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))
crossTerm z x y (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) = A.mulZeroR (T.weightB z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))) *C x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))
crossTerm z x y (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))) = ≈C-trans (mulCongruent (A.mulZeroR (T.weightB z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero)))))))) (≈C-refl (y (Fin.suc Fin.zero)))) (A.mulZeroL (y (Fin.suc Fin.zero)))
crossTerm z x y (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) = A.mulZeroR (T.weightB z (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))) *C x (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc (Fin.suc Fin.zero))))))))

crossMetricZero : ∀ z x y →
  M.sumN 8 (λ i → (T.weightB z i *C keepPhysical x i) *C keepInternal y (T.opposite i)) ≈C zeroC
crossMetricZero z x y = ≈C-trans (M.sumCong 8 (crossTerm z x y)) (M.sumZero 8)

module Native (inputs : Round11.BishopCutset) where
  module N = Read.Native inputs
  zeta : BishopComplex
  zeta = N.B.Phase.zeta

  forward inverse : M.Vector → M.Vector
  forward = M.forwardMap zeta
  inverse = M.inverseMap zeta

  inverseCong : ∀ {x y} → (∀ i → x i ≈C y i) → ∀ i → inverse x i ≈C inverse y i
  inverseCong eq i =
    mulCongruent (≈C-refl M.inv15)
      (M.sumCong 8 (λ j → mulCongruent (≈C-refl _) (eq j)))

  inverseAdd : ∀ x y i → inverse (λ j → x j +C y j) i ≈C inverse x i +C inverse y i
  inverseAdd x y i =
    ≈C-trans (mulCongruent (≈C-refl M.inv15)
      (≈C-trans (M.sumCong 8 (λ j → M.distL (M.evaluate zeta D.inverse15 i j) (x j) (y j)))
        (M.sumAdd 8 (λ j → M.evaluate zeta D.inverse15 i j *C x j)
          (λ j → M.evaluate zeta D.inverse15 i j *C y j))))
      (M.distL M.inv15 (M.act (M.evaluate zeta D.inverse15) x i) (M.act (M.evaluate zeta D.inverse15) y i))

  physical internal : M.Vector → M.Vector
  physical x = inverse (keepPhysical (forward x))
  internal x = inverse (keepInternal (forward x))

  physicalRead : ∀ x i → forward (physical x) i ≈C keepPhysical (forward x) i
  physicalRead x = M.rightInverse zeta N.root (keepPhysical (forward x))

  internalRead : ∀ x i → forward (internal x) i ≈C keepInternal (forward x) i
  internalRead x = M.rightInverse zeta N.root (keepInternal (forward x))

  physicalProjection : ∀ x i → physical (physical x) i ≈C physical x i
  physicalProjection x = inverseCong (λ j →
    ≈C-trans (physicalCong (physicalRead x) j) (physicalIdem (forward x) j))

  internalProjection : ∀ x i → internal (internal x) i ≈C internal x i
  internalProjection x = inverseCong (λ j →
    ≈C-trans (internalCong (internalRead x) j) (internalIdem (forward x) j))

  recombine : ∀ x i → physical x i +C internal x i ≈C x i
  recombine x i =
    ≈C-trans (≈C-sym (inverseAdd (keepPhysical (forward x)) (keepInternal (forward x)) i))
      (≈C-trans (inverseCong (partition (forward x)) i)
        (M.leftInverse zeta N.root x i))

  physicalOriginal internalOriginal : Chart.Lattice → M.Vector
  physicalOriginal x = inverse (keepPhysical (N.originalRead x))
  internalOriginal x = inverse (keepInternal (N.originalRead x))

  originalRecombine : ∀ x i → physicalOriginal x i +C internalOriginal x i ≈C Read.coeffVector (Chart.fromLattice x) i
  originalRecombine x i =
    ≈C-trans (≈C-sym (inverseAdd (keepPhysical (N.originalRead x)) (keepInternal (N.originalRead x)) i))
      (≈C-trans (inverseCong (partition (N.originalRead x)) i) (N.originalReconstruction x i))
