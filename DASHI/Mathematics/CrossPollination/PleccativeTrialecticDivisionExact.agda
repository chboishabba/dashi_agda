module DASHI.Mathematics.CrossPollination.PleccativeTrialecticDivisionExact where

-- JMD/DASHI, proposed double-division chart, not a transcription of a reel.
-- Original Eisenstein arithmetic and directional observer are reused.
-- Classical cyclotomic conjugation and p-adic geometric sums retain attribution.
-- This is exact logarithmic-coordinate algebra, not an analytic exponential
-- or a new field. Kernel replay is still required.

open import DASHI.Core.Prelude using (_≡_; refl; cong; cong₂; trans; sym; ⊥; _×_; _,_)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Analysis.ThreeAdicGeometricSeries as S
import DASHI.Core.Q as CQ
import DASHI.Foundations.OperationalQ3GeometricSeries as O
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent

chart : E.Eisenstein → ℚ × ℚ
chart (E.eisenstein a b) = (a - b) , a

reopen : ℚ × ℚ → E.Eisenstein
reopen (u , v) = E.eisenstein v (v - u)

recoverB : ∀ (a b : ℚ) → a - (a - b) ≡ b
recoverB = Q.solve-∀

recoverU : ∀ (u v : ℚ) → v - (v - u) ≡ u
recoverU = Q.solve-∀

reopenChart : ∀ x → reopen (chart x) ≡ x
reopenChart (E.eisenstein a b) = D.ext refl (recoverB a b)

chartReopen : ∀ p → chart (reopen p) ≡ p
chartReopen (u , v) = cong (λ w → w , v) (recoverU u v)

pairAdd : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ
pairAdd (u , v) (w , z) = (u + w) , (v + z)

addFirst : ∀ (a b c d : ℚ) →
  (a + c) - (b + d) ≡ (a - b) + (c - d)
addFirst = Q.solve-∀

chartAdd : ∀ x y → chart (E.add x y) ≡ pairAdd (chart x) (chart y)
chartAdd (E.eisenstein a b) (E.eisenstein c d) =
  cong (λ w → w , (a + c)) (addFirst a b c d)

swap : ℚ × ℚ → ℚ × ℚ
swap (u , v) = v , u

conjugateFirst : ∀ (a b : ℚ) → (a - b) - (0ℚ - b) ≡ a
conjugateFirst = Q.solve-∀

conjugateSwaps : ∀ x → chart (E.conjugate x) ≡ swap (chart x)
conjugateSwaps (E.eisenstein a b) =
  cong (λ w → w , (a - b)) (conjugateFirst a b)

trace : E.Eisenstein → ℚ
trace (E.eisenstein a b) = (a - b) + a

traceCollision : trace E.omega ≡ trace E.omegaSquared
traceCollision = refl

chartDistinguishes : chart E.omega ≡ chart E.omegaSquared → ⊥
chartDistinguishes ()

traceNonDescent : Descent.ConsumerNonDescentWitness trace chart
traceNonDescent = Descent.consumerNonDescentWitness
  E.omega E.omegaSquared traceCollision chartDistinguishes

-- The three roles are independently weighted; their common translation is
-- redundant. Both contractions are required to cancel a diagonal expansion.
synthesis : ℚ → ℚ → ℚ → E.Eisenstein
synthesis p n t = E.add (D.rayOne p)
  (E.add (D.rayOmega n) (D.rayOmegaSquared t))

synthesisFirst : ∀ (p n t : ℚ) →
  (p + (0ℚ + (0ℚ - t))) - (0ℚ + (n + (0ℚ - t))) ≡ p - n
synthesisFirst = Q.solve-∀

synthesisSecond : ∀ (p t : ℚ) → p + (0ℚ + (0ℚ - t)) ≡ p - t
synthesisSecond = Q.solve-∀

synthesisChart : ∀ p n t → chart (synthesis p n t) ≡ ((p - n) , (p - t))
synthesisChart p n t =
  cong₂ _,_ (synthesisFirst p n t) (synthesisSecond p t)

selfDiff : ∀ (p : ℚ) → p - p ≡ 0ℚ
selfDiff = Q.solve-∀

equalRolesClose : ∀ p → chart (synthesis p p p) ≡ (0ℚ , 0ℚ)
equalRolesClose p = trans (synthesisChart p p p)
  (cong₂ _,_ (selfDiff p) (selfDiff p))

-- The arithmetic finite invariant belongs to the existing 3-adic prefix.
-- This relates the recursive prefix to the already-owned operational closed
-- form; it does not instantiate the abstract metric/convergence witness.
prefixStep : ∀ (h t : ℚ) →
  E.qTwo * (h + t) + 1ℚ ≡ (E.qTwo * h + 1ℚ) + E.qTwo * t
prefixStep = Q.solve-∀

prefixFinish : ∀ (t : ℚ) → t + E.qTwo * t ≡ CQ.threeℚ * t
prefixFinish = Q.solve-∀

prefixInvariant : ∀ n → E.qTwo * S.partialSum3 n + 1ℚ ≡ S.pow3 n
prefixInvariant zero = refl
prefixInvariant (suc n) =
  trans (prefixStep (S.partialSum3 n) (S.pow3 n))
    (trans (cong (λ w → w + E.qTwo * S.pow3 n) (prefixInvariant n))
      (prefixFinish (S.pow3 n)))

powComm : ∀ (t : ℚ) → CQ.threeℚ * t ≡ t * O.threeQ
powComm = Q.solve-∀

powParity : ∀ n → S.pow3 n ≡ O.pow3Q n
powParity zero = refl
powParity (suc n) =
  trans (cong (λ w → CQ.threeℚ * w) (powParity n))
    (powComm (O.pow3Q n))

recoverPrefix : ∀ (h : ℚ) →
  (E.qTwo * h + 1ℚ + O.minusOneQ) * O.halfQ ≡ h
recoverPrefix = Q.solve-∀

prefixSameSource : ∀ n → S.partialSum3 n ≡ O.geometricPartial n
prefixSameSource n =
  trans (sym (recoverPrefix (S.partialSum3 n)))
    (cong (λ w → (w + O.minusOneQ) * O.halfQ)
      (trans (prefixInvariant n) (powParity n)))

-- Rotation is the original Eisenstein multiplication by omega transported
-- through the chart, not a permutation inferred from the three labels.
rotate : ℚ × ℚ → ℚ × ℚ
rotate (u , v) = (0ℚ - v) , (u - v)

rotateFirst : ∀ (a b : ℚ) →
  (0ℚ * a - E.qOne * b) -
    (0ℚ * b + E.qOne * a - E.qOne * b) ≡ 0ℚ - a
rotateFirst = Q.solve-∀

rotateSecond : ∀ (a b : ℚ) →
  0ℚ * a - E.qOne * b ≡ (a - b) - a
rotateSecond = Q.solve-∀

rotateSameSource : ∀ x → chart (E.multiply E.omega x) ≡ rotate (chart x)
rotateSameSource (E.eisenstein a b) =
  cong₂ _,_ (rotateFirst a b) (rotateSecond a b)

rotationCubeFirst : ∀ (u v : ℚ) →
  0ℚ - ((0ℚ - v) - (u - v)) ≡ u
rotationCubeFirst = Q.solve-∀

rotationCubeSecond : ∀ (u v : ℚ) →
  (0ℚ - (u - v)) - ((0ℚ - v) - (u - v)) ≡ v
rotationCubeSecond = Q.solve-∀

rotateCube : ∀ p → rotate (rotate (rotate p)) ≡ p
rotateCube (u , v) =
  cong₂ _,_ (rotationCubeFirst u v) (rotationCubeSecond u v)

reflectionFirst : ∀ (u v : ℚ) → v - u ≡ 0ℚ - (u - v)
reflectionFirst = Q.solve-∀

reflectionSecond : ∀ (u v : ℚ) → 0ℚ - u ≡ (0ℚ - v) - (u - v)
reflectionSecond = Q.solve-∀

dihedralSquare : ∀ p → swap (rotate (swap p)) ≡ rotate (rotate p)
dihedralSquare (u , v) =
  cong₂ _,_ (reflectionFirst u v) (reflectionSecond u v)

-- Commuting square of independent directional contractions in log space.
contractFirst : ℚ → ℚ × ℚ → ℚ × ℚ
contractFirst d (u , v) = (u - d) , v

contractSecond : ℚ → ℚ × ℚ → ℚ × ℚ
contractSecond d (u , v) = u , (v - d)

contractSquare : ∀ d e p →
  contractFirst d (contractSecond e p) ≡
  contractSecond e (contractFirst d p)
contractSquare d e (u , v) = refl

undoExpansionFirst : ∀ (d u : ℚ) → (u + d) - d ≡ u
undoExpansionFirst = Q.solve-∀

jointContractionsUndoExpansion : ∀ d u v →
  contractSecond d (contractFirst d ((u + d) , (v + d))) ≡ (u , v)
jointContractionsUndoExpansion d u v =
  cong₂ _,_ (undoExpansionFirst d u) (undoExpansionFirst d v)


-- Imaginary direction recovered from the two original conjugate phases.
-- K is the integral unnormalised complex structure; K/sqrt(3) requires
-- scalar extension and is not asserted to preserve the integral lattice.
imaginaryDifference : E.Eisenstein
imaginaryDifference = D.sub E.omega E.omegaSquared

negativeFromPair : E.add E.omega E.omegaSquared ≡
  E.eisenstein (0ℚ - 1ℚ) 0ℚ
negativeFromPair = refl

imaginaryDifferenceSquare : E.multiply imaginaryDifference imaginaryDifference ≡
  E.eisenstein (0ℚ - E.qThree) 0ℚ
imaginaryDifferenceSquare = refl

skew : ℚ × ℚ → ℚ × ℚ
skew (u , v) = (u - E.qTwo * v) , (E.qTwo * u - v)

skewSourceFirst : ∀ (a b : ℚ) →
  E.realCoordinate (E.multiply imaginaryDifference (E.eisenstein a b)) -
  E.omegaCoordinate (E.multiply imaginaryDifference (E.eisenstein a b))
  ≡ (a - b) - E.qTwo * a
skewSourceFirst = Q.solve-∀

skewSourceSecond : ∀ (a b : ℚ) →
  E.realCoordinate (E.multiply imaginaryDifference (E.eisenstein a b))
  ≡ E.qTwo * (a - b) - a
skewSourceSecond = Q.solve-∀

skewSameSource : ∀ x → chart (E.multiply imaginaryDifference x) ≡ skew (chart x)
skewSameSource (E.eisenstein a b) =
  cong₂ _,_ (skewSourceFirst a b) (skewSourceSecond a b)

pairSub : ℚ × ℚ → ℚ × ℚ → ℚ × ℚ
pairSub (u , v) (w , z) = (u - w) , (v - z)

skewDifferenceFirst : ∀ (u v : ℚ) →
  (0ℚ - v) - (0ℚ - (u - v)) ≡ u - E.qTwo * v
skewDifferenceFirst = Q.solve-∀

skewDifferenceSecond : ∀ (u v : ℚ) →
  (u - v) - ((0ℚ - v) - (u - v)) ≡ E.qTwo * u - v
skewDifferenceSecond = Q.solve-∀

skewFromRotation : ∀ p → pairSub (rotate p) (rotate (rotate p)) ≡ skew p
skewFromRotation (u , v) =
  cong₂ _,_ (skewDifferenceFirst u v) (skewDifferenceSecond u v)

refinement : ℚ × ℚ → ℚ × ℚ
refinement p = pairSub p (rotate p)

skewRefineFirst : ∀ (u v : ℚ) →
  0ℚ - (v - (u - v)) ≡ u - E.qTwo * v
skewRefineFirst = Q.solve-∀

skewRefineSecond : ∀ (u v : ℚ) →
  (u - (0ℚ - v)) - (v - (u - v)) ≡ E.qTwo * u - v
skewRefineSecond = Q.solve-∀

skewIsRotatedRefinement : ∀ p → rotate (refinement p) ≡ skew p
skewIsRotatedRefinement (u , v) =
  cong₂ _,_ (skewRefineFirst u v) (skewRefineSecond u v)

skewSquareFirst : ∀ (u v : ℚ) →
  (u - E.qTwo * v) - E.qTwo * (E.qTwo * u - v) ≡ (0ℚ - E.qThree) * u
skewSquareFirst = Q.solve-∀

skewSquareSecond : ∀ (u v : ℚ) →
  E.qTwo * (u - E.qTwo * v) - (E.qTwo * u - v) ≡ (0ℚ - E.qThree) * v
skewSquareSecond = Q.solve-∀

skewSquare : ∀ u v → skew (skew (u , v)) ≡
  ((0ℚ - E.qThree) * u , (0ℚ - E.qThree) * v)
skewSquare u v = cong₂ _,_ (skewSquareFirst u v) (skewSquareSecond u v)

skewReflectFirst : ∀ (u v : ℚ) →
  E.qTwo * u - v ≡ 0ℚ - (v - E.qTwo * u)
skewReflectFirst = Q.solve-∀

skewReflectSecond : ∀ (u v : ℚ) →
  u - E.qTwo * v ≡ 0ℚ - (E.qTwo * v - u)
skewReflectSecond = Q.solve-∀

skewReflection : ∀ p → swap (skew p) ≡ pairSub (0ℚ , 0ℚ) (skew (swap p))
skewReflection (u , v) =
  cong₂ _,_ (skewReflectFirst u v) (skewReflectSecond u v)

pairNorm : ℚ × ℚ → ℚ
pairNorm (u , v) = u * u - u * v + v * v

pairNormSource : ∀ (a b : ℚ) →
  (a - b) * (a - b) - (a - b) * a + a * a ≡ a * a - a * b + b * b
pairNormSource = Q.solve-∀

normSameSource : ∀ x → pairNorm (chart x) ≡ E.norm x
normSameSource (E.eisenstein a b) = pairNormSource a b

skewNormCoeff : ∀ (u v : ℚ) →
  pairNorm (skew (u , v)) ≡ E.qThree * pairNorm (u , v)
skewNormCoeff = Q.solve-∀

skewNorm : ∀ p → pairNorm (skew p) ≡ E.qThree * pairNorm p
skewNorm (u , v) = skewNormCoeff u v
