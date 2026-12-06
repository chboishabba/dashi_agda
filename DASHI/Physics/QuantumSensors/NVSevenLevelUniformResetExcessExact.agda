module DASHI.Physics.QuantumSensors.NVSevenLevelUniformResetExcessExact where

-- Positive uniform/reset-excess splitting on the SAME nine selected
-- optical path amplitudes. No spectral theorem or subtraction of
-- arbitrary positive matrices. The remaining tree regrouping is
-- explicitly separate from this finite path-list identity.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _≤_)
import Data.Rational.Properties as P
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVSevenLevelAncillaryGramChannelExact as G
import DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact as K
import DASHI.Physics.QuantumSensors.NVSevenLevelShelfResetExact as R
import DASHI.Physics.QuantumSensors.NVSevenLevelShelfPathFactorizationExact as F
import DASHI.Physics.QuantumSensors.NVSevenLevelTaggedKrausPartitionExact as T
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
open S using (Level; gp; gz; gm; ep; ez; em; shelf)

data Route : Set where
  pump isc return : F.Branch → Route

routes : List Route
routes = pump F.plusB ∷ pump F.zeroB ∷ pump F.minusB ∷
  isc F.plusB ∷ isc F.zeroB ∷ isc F.minusB ∷
  return F.plusB ∷ return F.zeroB ∷ return F.minusB ∷ []

-- Pull scalar hold amplitudes into nonnegative route probabilities.
module _ (i : G.Interval) where
  path : Route → R.Path
  path (pump b) = F.groundPath b
  path (isc b) = F.excitedPath b
  path (return b) = F.returnPath b

  paths : List Route → List R.Path
  paths [] = []
  paths (r ∷ rs) = path r ∷ paths rs

  actualLabels : paths routes ≡ R.selected
  actualLabels = refl

  U : G.Vector → G.Vector
  U = R.U i

  amplitude : Route → G.Vector → Q.Cℚ
  amplitude (pump b) x = U x (F.ground b)
  amplitude (isc b) x = U x (F.level (F.excited b))
  amplitude (return b) x = R.shelfGround i (U x) (F.ground b)

  coefficient : Route → ℚ
  coefficient (pump b) = R.groundRoute i (F.ground b) (F.level (F.excited b))
  coefficient (isc b) = R.excitedRoute i (F.level (F.excited b))
  coefficient (return b) = R.returnRoute i (F.ground b) (F.level (F.excited b))

  delta : R.PositiveRoutes i → ℚ
  delta b = R.epsilon b * R.epsilon b * R.epsilon b

  deltaNN : (b : R.PositiveRoutes i) → 0ℚ ≤ delta b
  deltaNN b = P.0≤*0≤ (P.0≤*0≤ e e) e
    where
      e = P.<⇒≤ (R.epsilonPositive b)

  routeLower : (b : R.PositiveRoutes i) (r : Route) → delta b ≤ coefficient r
  routeLower b (pump F.plusB) = R.boundGround i b gp ep (R.pumpPlus b) (R.iscPlus b)
  routeLower b (pump F.zeroB) = R.boundGround i b gz ez (R.pumpZero b) (R.iscZero b)
  routeLower b (pump F.minusB) = R.boundGround i b gm em (R.pumpMinus b) (R.iscMinus b)
  routeLower b (isc F.plusB) = R.boundExcited i b ep (R.iscPlus b)
  routeLower b (isc F.zeroB) = R.boundExcited i b ez (R.iscZero b)
  routeLower b (isc F.minusB) = R.boundExcited i b em (R.iscMinus b)
  routeLower b (return F.plusB) = R.boundReturn i b gp ep (R.pumpPlus b) (R.iscPlus b)
  routeLower b (return F.zeroB) = R.boundReturn i b gz ez (R.pumpZero b) (R.iscZero b)
  routeLower b (return F.minusB) = R.boundReturn i b gm em (R.pumpMinus b) (R.iscMinus b)

  coefficientNN : (b : R.PositiveRoutes i) (r : Route) → 0ℚ ≤ coefficient r
  coefficientNN b r = P.≤-trans (deltaNN b) (routeLower b r)

  excess : R.PositiveRoutes i → Route → ℚ
  excess b r = coefficient r - delta b

  excessNN : (b : R.PositiveRoutes i) (r : Route) → 0ℚ ≤ excess b r
  excessNN b r = P.p≤q⇒0≤q-p (routeLower b r)

  vector : Route → G.Vector → G.Vector
  vector r x = F.spike shelf (amplitude r x)

  -- An ancillary block is preserved by using the same route on both
  -- amplitudes. No independent population-slice approximation.
  term : ∀ {A} (w : Route → ℚ) → (∀ r → 0ℚ ≤ w r) →
    Route → (A → G.Vector) → G.Gram A
  term w nn r x = G.weighted (w r) (nn r) (G.pure (λ a → vector r (x a)))

  sum : ∀ {A} (w : Route → ℚ) → (∀ r → 0ℚ ≤ w r) →
    List Route → (A → G.Vector) → G.Gram A
  sum w nn [] x = T.zeroGram x
  sum w nn (r ∷ rs) x = G.plus (term w nn r x) (sum w nn rs x)

  factoredGram uniformGram excessGram : ∀ {A} (b : R.PositiveRoutes i) →
    (A → G.Vector) → G.Gram A
  factoredGram b = sum coefficient (coefficientNN b) routes
  uniformGram b = sum (λ _ → delta b) (λ _ → deltaNN b) routes
  excessGram b = sum (excess b) (excessNN b) routes

  splitCoefficient : (b : R.PositiveRoutes i) (r : Route) →
    delta b + excess b r ≡ coefficient r
  splitCoefficient b r = solve (delta b ∷ coefficient r ∷ [])

  splitScale : (b : R.PositiveRoutes i) (r : Route) (z : Q.Cℚ) →
    C.add (C.scale (delta b) z) (C.scale (excess b r) z) ≡ C.scale (coefficient r) z
  splitScale b r (Q.complex a c) = cong₂ Q.complex
    (solve (delta b ∷ coefficient r ∷ a ∷ []))
    (solve (delta b ∷ coefficient r ∷ c ∷ []))

  splitSum : ∀ {A} (b : R.PositiveRoutes i) (rs : List Route)
    (x : A → G.Vector) (a c : A) (j k : Level) →
    C.add (G.block (sum (λ _ → delta b) (λ _ → deltaNN b) rs x) a c j k)
      (G.block (sum (excess b) (excessNN b) rs x) a c j k) ≡
    G.block (sum coefficient (coefficientNN b) rs x) a c j k
  splitSum b [] x a c j k =
    trans (cong₂ C.add (T.zeroScale _) (T.zeroScale _))
      (trans (T.addZeroL T.zeroC) (sym (T.zeroScale _)))
  splitSum b (r ∷ rs) x a c j k =
    trans (T.shuffle _ _ _ _)
      (cong₂ C.add (splitScale b r _) (splitSum b rs x a c j k))

  positiveSplit : ∀ {A} (b : R.PositiveRoutes i) (x : A → G.Vector)
    (a c : A) (j k : Level) →
    C.add (G.block (uniformGram b x) a c j k) (G.block (excessGram b x) a c j k) ≡
    G.block (factoredGram b x) a c j k
  positiveSplit b = splitSum b routes

  excessPositive : ∀ {A} (b : R.PositiveRoutes i) (x : A → G.Vector)
    (test : (A → G.Vector) → Q.Cℚ) → 0ℚ ≤ G.gramTest test (excessGram b x)
  excessPositive b x test = G.gramTestNN test (excessGram b x)

  -- All nine factored paths retain the original scalar probabilities.
  -- The diagonal mass equality is a direct consequence of the earlier
  -- actual path factorization. Block equality to the labelled tree
  -- remains the next finite regrouping lemma.
  pathMassExact : (r : Route) (x : G.Vector) →
    R.pathMass i (path r) x ≡ coefficient r * Q.modulusSquared (amplitude r x)
  pathMassExact (pump b) x = F.groundMass i b x
  pathMassExact (isc b) x = F.excitedMass i b x
  pathMassExact (return b) x = F.returnMass i b x

  scalar : (Route → ℚ) → List Route → G.Vector → ℚ
  scalar w [] x = 0ℚ
  scalar w (r ∷ rs) x = w r * Q.modulusSquared (amplitude r x) + scalar w rs x

  pathSumExact : (rs : List Route) (x : G.Vector) →
    R.selectedMass i (paths rs) x ≡ scalar coefficient rs x
  pathSumExact [] x = refl
  pathSumExact (r ∷ rs) x = cong₂ _+_ (pathMassExact r x) (pathSumExact rs x)

  termMass : ∀ {A} (w : Route → ℚ) (nn : ∀ r → 0ℚ ≤ w r)
    (r : Route) (x : A → G.Vector) (a : A) →
    G.sliceMass (term w nn r x) a ≡ w r * Q.modulusSquared (amplitude r (x a))
  termMass w nn r x a =
    trans (G.massScale (w r) (G.cross (vector r (x a)) (vector r (x a))))
      (cong (w r *_) (trans (G.outerMass (vector r (x a))) (F.spikeNorm shelf _)))

  sumMass : ∀ {A} (w : Route → ℚ) (nn : ∀ r → 0ℚ ≤ w r)
    (rs : List Route) (x : A → G.Vector) (a : A) →
    G.sliceMass (sum w nn rs x) a ≡ scalar w rs (x a)
  sumMass w nn [] x a =
    trans (G.massScale 0ℚ (G.cross (x a) (x a))) (solve (S.mass (G.cross (x a) (x a)) ∷ []))
  sumMass w nn (r ∷ rs) x a =
    trans (S.massAdd _ _) (cong₂ _+_ (termMass w nn r x a) (sumMass w nn rs x a))

  factoredActualMass : ∀ {A} (b : R.PositiveRoutes i) (x : A → G.Vector) (a : A) →
    G.sliceMass (factoredGram b x) a ≡ R.selectedMass i R.selected (x a)
  factoredActualMass b x a =
    trans (sumMass coefficient (coefficientNN b) routes x a) (sym (pathSumExact routes (x a)))

  uniformScalar : (b : R.PositiveRoutes i) (x : G.Vector) →
    scalar (λ _ → delta b) routes x ≡ delta b * G.norm x
  uniformScalar b x =
    trans (collect b x)
      (trans (cong (λ s → delta b * (K.sum7 (λ j → ifShelf j (U x) s)))
        (R.shelfGroundMass i (U x)))
        (cong (delta b *_) (G.coherentNorm (G.axial i) (G.transverse i) (G.cayleyTime i) x)))
    where
      ifShelf : Level → G.Vector → ℚ → ℚ
      ifShelf shelf y s = s
      ifShelf gp y s = Q.modulusSquared (y gp)
      ifShelf gz y s = Q.modulusSquared (y gz)
      ifShelf gm y s = Q.modulusSquared (y gm)
      ifShelf ep y s = Q.modulusSquared (y ep)
      ifShelf ez y s = Q.modulusSquared (y ez)
      ifShelf em y s = Q.modulusSquared (y em)
      collect : (b : R.PositiveRoutes i) (x : G.Vector) →
        scalar (λ _ → delta b) routes x ≡
        delta b * K.sum7 (λ j → ifShelf j (U x) (R.groundMass (R.shelfGround i (U x))))
      collect b x = solve (delta b ∷ Q.modulusSquared (U x gp) ∷ Q.modulusSquared (U x gz) ∷ Q.modulusSquared (U x gm) ∷ Q.modulusSquared (U x ep) ∷ Q.modulusSquared (U x ez) ∷ Q.modulusSquared (U x em) ∷ Q.modulusSquared (R.shelfGround i (U x) gp) ∷ Q.modulusSquared (R.shelfGround i (U x) gz) ∷ Q.modulusSquared (R.shelfGround i (U x) gm) ∷ [])

  uniformMass : ∀ {A} (b : R.PositiveRoutes i) (x : A → G.Vector) (a : A) →
    G.sliceMass (uniformGram b x) a ≡ delta b * G.sliceMass (G.pure x) a
  uniformMass b x a =
    trans (sumMass (λ _ → delta b) (λ _ → deltaNN b) routes x a)
      (trans (uniformScalar b (x a)) (cong (delta b *_) (sym (G.outerMass (x a)))))

  -- Both the uniform and excess pieces are native positive Gram
  -- maps. UniformMass identifies the exact scalar reset mass.
  -- All output vectors are shelf spikes. To complete the actual
  -- channel theorem: show equality of selected tagged tree to the
  -- factored list on all ancillary blocks, then trace-norm contraction
  -- of the resulting CP remainder. No continuum claim here.


  -- Cross-ancillary version of actual hold-factor extraction.
  -- Every selected path acts on both amplitudes with the SAME weight.
  factor : Route → ℚ
  factor (pump b) = K.stay (G.rates i) (G.jumpTime i) shelf
  factor (isc b) = H.square (K.stay (G.rates i) (G.jumpTime i) shelf)
  factor (return b) = 1ℚ

  spikeScale : (q : ℚ) (z : Q.Cℚ) (j : Level) →
    F.spike shelf (C.scale q z) j ≡ C.scale q (F.spike shelf z j)
  spikeScale q (Q.complex a b) j = cong₂ Q.complex
    (solve (K.same shelf j ∷ q ∷ a ∷ []))
    (solve (K.same shelf j ∷ q ∷ b ∷ []))

  combineScale : (q t : ℚ) (z : Q.Cℚ) →
    C.scale q (C.scale t z) ≡ C.scale (q * t) z
  combineScale q t (Q.complex a b) = cong₂ Q.complex
    (solve (q ∷ t ∷ a ∷ [])) (solve (q ∷ t ∷ b ∷ []))

  actualVectorFactor : (r : Route) (x : G.Vector) (j : Level) →
    R.pathVector i (path r) x j ≡ C.scale (factor r) (vector r x j)
  actualVectorFactor (pump b) x j =
    trans (F.groundVector i b x j) (spikeScale (factor (pump b)) (amplitude (pump b) x) j)
  actualVectorFactor (isc b) x j =
    trans (F.excitedVector i b x j)
      (trans (cong (λ z → F.spike shelf z j)
        (combineScale (K.stay (G.rates i) (G.jumpTime i) shelf)
          (K.stay (G.rates i) (G.jumpTime i) shelf) (amplitude (isc b) x)))
        (spikeScale (factor (isc b)) (amplitude (isc b) x) j))
  actualVectorFactor (return b) x j =
    trans (F.returnVector i b x j) (sym (F.scaleOne (vector (return b) x j)))

  weightFactor : (r : Route) →
    R.pathWeight i (path r) * H.square (factor r) ≡ coefficient r
  weightFactor (pump b) = solve
    (K.weight (G.rates i) (G.jumpTime i) (F.ground b) (F.level (F.excited b)) ∷
     K.weight (G.rates i) (G.jumpTime i) (F.level (F.excited b)) shelf ∷
     K.stay (G.rates i) (G.jumpTime i) shelf ∷ [])
  weightFactor (isc b) = solve
    (K.weight (G.rates i) (G.jumpTime i) (F.level (F.excited b)) shelf ∷
     K.stay (G.rates i) (G.jumpTime i) shelf ∷ [])
  weightFactor (return b) = solve
    (K.weight (G.rates i) (G.jumpTime i) shelf gz ∷
     K.weight (G.rates i) (G.jumpTime i) (F.ground b) (F.level (F.excited b)) ∷
     K.weight (G.rates i) (G.jumpTime i) (F.level (F.excited b)) shelf ∷ [])

  crossWeight : (w q : ℚ) (a b : Q.Cℚ) →
    C.scale w (C.mul (C.scale q a) (C.conjugate (C.scale q b))) ≡
    C.scale (w * H.square q) (C.mul a (C.conjugate b))
  crossWeight w q (Q.complex a b) (Q.complex c d) =
    cong₂ Q.complex (solve (w ∷ q ∷ a ∷ b ∷ c ∷ d ∷ []))
      (solve (w ∷ q ∷ a ∷ b ∷ c ∷ d ∷ []))

  actualPathBlock : (r : Route) (x y : G.Vector) (j k : Level) →
    C.scale (R.pathWeight i (path r))
      (G.cross (R.pathVector i (path r) x) (R.pathVector i (path r) y) j k) ≡
    C.scale (coefficient r) (G.cross (vector r x) (vector r y) j k)
  actualPathBlock r x y j k =
    trans (cong (C.scale (R.pathWeight i (path r)))
      (cong₂ C.mul (actualVectorFactor r x j)
        (cong C.conjugate (actualVectorFactor r y k))))
      (trans (crossWeight (R.pathWeight i (path r)) (factor r) (vector r x j) (vector r y k))
        (cong (λ q → C.scale q (G.cross (vector r x) (vector r y) j k)) (weightFactor r)))

  actualListBlock : List Route → G.Vector → G.Vector → Level → Level → Q.Cℚ
  actualListBlock [] x y j k = T.zeroC
  actualListBlock (r ∷ rs) x y j k = C.add
    (C.scale (R.pathWeight i (path r))
      (G.cross (R.pathVector i (path r) x) (R.pathVector i (path r) y) j k))
    (actualListBlock rs x y j k)

  listBlockExact : ∀ {A} (b : R.PositiveRoutes i) (rs : List Route)
    (x : A → G.Vector) (a c : A) (j k : Level) →
    actualListBlock rs (x a) (x c) j k ≡
    G.block (sum coefficient (coefficientNN b) rs x) a c j k
  listBlockExact b [] x a c j k = sym (T.zeroScale _)
  listBlockExact b (r ∷ rs) x a c j k =
    cong₂ C.add (actualPathBlock r (x a) (x c) j k) (listBlockExact b rs x a c j k)

  actualFactoredBlock : ∀ {A} (b : R.PositiveRoutes i)
    (x : A → G.Vector) (a c : A) (j k : Level) →
    actualListBlock routes (x a) (x c) j k ≡ G.block (factoredGram b x) a c j k
  actualFactoredBlock b = listBlockExact b routes

  actualListPositiveSplit : ∀ {A} (b : R.PositiveRoutes i)
    (x : A → G.Vector) (a c : A) (j k : Level) →
    C.add (G.block (uniformGram b x) a c j k)
      (G.block (excessGram b x) a c j k) ≡ actualListBlock routes (x a) (x c) j k
  actualListPositiveSplit b x a c j k =
    trans (positiveSplit b x a c j k) (sym (actualFactoredBlock b x a c j k))
