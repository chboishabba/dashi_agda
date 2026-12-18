module DASHI.Foundations.GoldenIcosahedralCutProjectActionExact where

-- Classical icosahedral cut-and-project (physical and perpendicular
-- Galois conjugate 3-spaces). Reuses the actual previous golden matrices
-- and their signed six-axis lift, not a second independent frame.
-- Exact unnormalised block orthogonality. Window selection/Delone
-- structure and physical compactification are not claimed here.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Integer using (+_)
import DASHI.Foundations.IcosahedralSO3RestrictionJ0To35Exact as G
import DASHI.Foundations.GoldenIcosahedralAxisActionExact as A
open A using (P; V3; M3; vec; matrix; l0; l1; l2; l3; l4; l5)

conjugateV : V3 → V3
conjugateV (vec a b c) = vec (A.conjugate a) (A.conjugate b) (A.conjugate c)

conjugateM : M3 → M3
conjugateM (matrix a b c) = matrix (conjugateV a) (conjugateV b) (conjugateV c)

internal : A.Line → V3
internal l = conjugateV (A.axis l)

-- Same integer lattice signs on the physical and internal charts.
internalR : (l : A.Line) →
  A.apply (conjugateM A.R2) (internal l) ≡ A.scaleV (A.liftR l) (internal (A.rotateR l))
internalR l0 = refl
internalR l1 = refl
internalR l2 = refl
internalR l3 = refl
internalR l4 = refl
internalR l5 = refl

internalB : (l : A.Line) →
  A.apply A.B (internal l) ≡ A.scaleV (A.liftB l) (internal (A.rotateB l))
internalB l0 = refl
internalB l1 = refl
internalB l2 = refl
internalB l3 = refl
internalB l4 = refl
internalB l5 = refl

addV : V3 → V3 → V3
addV (vec a b c) (vec d e f) = vec (A.addP a d) (A.addP b e) (A.addP c f)

addM : M3 → M3 → M3
addM (matrix a b c) (matrix d e f) = matrix (addV a d) (addV b e) (addV c f)

sumSix : (A.Line → M3) → M3
sumSix f = addM (f l0) (addM (f l1) (addM (f l2) (addM (f l3) (addM (f l4) (f l5)))))

-- A A^t=2(1+phi^2)I, B B^t=2(1+phi'^2)I, A B^t=0.
physicalGram : sumSix (λ l → A.outer (A.axis l) (A.axis l)) ≡
  A.scalarMatrix (A.scale (+ 2) A.normSquared)
physicalGram = refl

internalGram : sumSix (λ l → A.outer (internal l) (internal l)) ≡
  A.scalarMatrix (A.scale (+ 2) (A.conjugate A.normSquared))
internalGram = refl

crossGramZero : sumSix (λ l → A.outer (A.axis l) (internal l)) ≡ A.scalarMatrix G.phiZero
crossGramZero = refl

reverseCrossGramZero : sumSix (λ l → A.outer (internal l) (A.axis l)) ≡ A.scalarMatrix G.phiZero
reverseCrossGramZero = refl

internalRorthogonal : A.product (A.transpose (conjugateM A.R2)) (conjugateM A.R2) ≡
  A.scaleM (+ 4) A.identity
internalRorthogonal = refl

internalFifthCharacter : A.trace (conjugateM A.R2) ≡
  A.scale (+ 2) (G.irrepCharacter G.I3Prime G.fifthTurnClass)
internalFifthCharacter = refl
