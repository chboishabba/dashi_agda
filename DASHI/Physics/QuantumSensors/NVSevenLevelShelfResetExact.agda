module DASHI.Physics.QuantumSensors.NVSevenLevelShelfResetExact where

-- Same source optical graph, same total ground Cayley step. A
-- three-step reset component is obtained from nine disjoint selected
-- Kraus paths. Native lower bound on its factored scalar mass.
-- Full matrix path regrouping and trace-norm Banach contraction
-- are separate native proof obligations; see the roadmap proof.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Rational using (ℚ; 0ℚ; 1ℚ; _+_; _*_; _≤_; _<_; NonNegative; nonNegative)
import Data.Rational.Properties as R
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans; subst)
import DASHI.Physics.QuantumSensors.NVSevenLevelAncillaryGramChannelExact as G
import DASHI.Physics.QuantumSensors.NVSevenLevelRationalChannelExact as K
import DASHI.Physics.QuantumSensors.NVSevenLevelCoherentJumpLiftExact as S
import DASHI.Physics.QuantumSensors.NVCayleyFullHamiltonianStepExact as C
import DASHI.Physics.QuantumSensors.NVCayleyTotalReciprocalExact as T
import DASHI.Physics.QuantumSensors.NVTransversePreparationExact as Q
import DASHI.Physics.QuantumSensors.NVSpinOneAxialExact as NV
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
import DASHI.Physics.QuantumSensors.NVFiveLevelOpticalMasterExact as O
open S using (Level; gp; gz; gm; ep; ez; em; shelf)

data Outcome : Set where
  hold : Outcome
  jump : Level → Level → Outcome

outcomeWeight : O.Rates → ℚ → Outcome → ℚ
outcomeWeight r h hold = 1ℚ
outcomeWeight r h (jump a b) = K.weight r h a b

outcomeVector : O.Rates → ℚ → Outcome → G.Vector → G.Vector
outcomeVector r h hold = K.noJumpVector r h
outcomeVector r h (jump a b) = K.jumpVector a b

record Path : Set where
  constructor path
  field first second third : Outcome
open Path

-- All are disjoint Kraus labels of three actual composed intervals.
-- No postselection on a human signal or detector is involved.
selected : List Path
selected =
  path (jump gp ep) (jump ep shelf) hold ∷
  path (jump gz ez) (jump ez shelf) hold ∷
  path (jump gm em) (jump em shelf) hold ∷
  path (jump ep shelf) hold hold ∷
  path (jump ez shelf) hold hold ∷
  path (jump em shelf) hold hold ∷
  path (jump shelf gz) (jump gp ep) (jump ep shelf) ∷
  path (jump shelf gz) (jump gz ez) (jump ez shelf) ∷
  path (jump shelf gz) (jump gm em) (jump em shelf) ∷ []

advanceOutcome : G.Interval → Outcome → G.Vector → G.Vector
advanceOutcome i o x = outcomeVector (G.rates i) (G.jumpTime i) o
  (G.coherentVector (G.axial i) (G.transverse i) (G.cayleyTime i) x)

pathVector : G.Interval → Path → G.Vector → G.Vector
pathVector i p x = advanceOutcome i (third p)
  (advanceOutcome i (second p) (advanceOutcome i (first p) x))

pathWeight : G.Interval → Path → ℚ
pathWeight i p = outcomeWeight (G.rates i) (G.jumpTime i) (first p) *
  outcomeWeight (G.rates i) (G.jumpTime i) (second p) *
  outcomeWeight (G.rates i) (G.jumpTime i) (third p)

pathMass : G.Interval → Path → G.Vector → ℚ
pathMass i p x = pathWeight i p * G.norm (pathVector i p x)

selectedMass : G.Interval → List Path → G.Vector → ℚ
selectedMass i [] x = 0ℚ
selectedMass i (p ∷ ps) x = pathMass i p x + selectedMass i ps x

module _ (i : G.Interval) where
  r : O.Rates
  r = G.rates i

  h : ℚ
  h = G.jumpTime i

  U : G.Vector → G.Vector
  U = G.coherentVector (G.axial i) (G.transverse i) (G.cayleyTime i)

  weight : Level → Level → ℚ
  weight = K.weight r h

  stayShelf : ℚ
  stayShelf = H.square (K.stay r h shelf)

  record PositiveRoutes : Set where
    field
      epsilon : ℚ
      epsilonPositive : 0ℚ < epsilon
      pumpPlus : epsilon ≤ weight gp ep
      pumpZero : epsilon ≤ weight gz ez
      pumpMinus : epsilon ≤ weight gm em
      iscPlus : epsilon ≤ weight ep shelf
      iscZero : epsilon ≤ weight ez shelf
      iscMinus : epsilon ≤ weight em shelf
      shelfReturn : epsilon ≤ weight shelf gz
      shelfHold : epsilon ≤ stayShelf
  open PositiveRoutes public

  cube : ℚ → ℚ
  cube e = e * e * e

  mulMono : {a b c d : ℚ} → 0ℚ ≤ a → 0ℚ ≤ d →
    a ≤ b → c ≤ d → a * c ≤ b * d
  mulMono {a} {b} {c} {d} aNN dNN ab cd =
    let instance
          aa : NonNegative a
          aa = nonNegative aNN
          dd : NonNegative d
          dd = nonNegative dNN
    in R.≤-trans (R.*-monoˡ-≤-nonNeg a cd) (R.*-monoʳ-≤-nonNeg d ab)

  tripleBound : (e a b c : ℚ) → 0ℚ ≤ e →
    e ≤ a → e ≤ b → e ≤ c → cube e ≤ a * b * c
  tripleBound e a b c eNN ea eb ec =
    mulMono (R.0≤*0≤ eNN eNN) (R.≤-trans eNN ec)
      (mulMono eNN (R.≤-trans eNN eb) ea eb) ec

  scaleMono : (a b q : ℚ) → a ≤ b → 0ℚ ≤ q → a * q ≤ b * q
  scaleMono a b q ab qNN =
    let instance
          qq : NonNegative q
          qq = nonNegative qNN
    in R.*-monoʳ-≤-nonNeg q ab

  pop : G.Vector → Level → ℚ
  pop x j = Q.modulusSquared (x j)

  groundMass : G.Vector → ℚ
  groundMass x = pop x gp + pop x gz + pop x gm

  -- First shelf return is a rank-one jump into g0. The subsequent
  -- actual coherent step preserves its mass in the ground block.
  shelfGround : G.Vector → G.Vector
  shelfGround y = U (K.jumpVector shelf gz y)

  shelfGroundMass : (y : G.Vector) → groundMass (shelfGround y) ≡ pop y shelf
  shelfGroundMass y =
    trans (T.stepNorm (G.axial i) (G.transverse i) (G.cayleyTime i)
      (G.ground (K.jumpVector shelf gz y)))
      (solve (Q.real (y shelf) ∷ Q.imag (y shelf) ∷ []))

  groundRoute : Level → Level → ℚ
  groundRoute j e = weight j e * weight e shelf * stayShelf

  excitedRoute : Level → ℚ
  excitedRoute e = weight e shelf * stayShelf * stayShelf

  returnRoute : Level → Level → ℚ
  returnRoute j e = weight shelf gz * weight j e * weight e shelf

  shelfFactored : G.Vector → ℚ
  shelfFactored y = returnRoute gp ep * pop (shelfGround y) gp +
    returnRoute gz ez * pop (shelfGround y) gz +
    returnRoute gm em * pop (shelfGround y) gm

  -- Factored norm of the nine paths. The source matrix identity
  -- selectedMass i selected x = factored (U x) requires distributing
  -- the actual Cayley over the rank-one reset and hold maps.
  factored : G.Vector → ℚ
  factored y =
    groundRoute gp ep * pop y gp + groundRoute gz ez * pop y gz +
    groundRoute gm em * pop y gm + excitedRoute ep * pop y ep +
    excitedRoute ez * pop y ez + excitedRoute em * pop y em +
    shelfFactored y

  boundGround : (b : PositiveRoutes) (j e : Level) →
    epsilon b ≤ weight j e → epsilon b ≤ weight e shelf →
    cube (epsilon b) ≤ groundRoute j e
  boundGround b j e p q = tripleBound (epsilon b) _ _ _
    (R.<⇒≤ (epsilonPositive b)) p q (shelfHold b)

  boundExcited : (b : PositiveRoutes) (e : Level) →
    epsilon b ≤ weight e shelf → cube (epsilon b) ≤ excitedRoute e
  boundExcited b e q = tripleBound (epsilon b) _ _ _
    (R.<⇒≤ (epsilonPositive b)) q (shelfHold b) (shelfHold b)

  boundReturn : (b : PositiveRoutes) (j e : Level) →
    epsilon b ≤ weight j e → epsilon b ≤ weight e shelf →
    cube (epsilon b) ≤ returnRoute j e
  boundReturn b j e p q = tripleBound (epsilon b) _ _ _
    (R.<⇒≤ (epsilonPositive b)) (shelfReturn b) p q

  weightedBound : (b : PositiveRoutes) (w : ℚ) (y : G.Vector) (j : Level) →
    cube (epsilon b) ≤ w → cube (epsilon b) * pop y j ≤ w * pop y j
  weightedBound b w y j proof = scaleMono _ _ _ proof (G.modulusNN (y j))

  shelfLower : (b : PositiveRoutes) (y : G.Vector) →
    cube (epsilon b) * pop y shelf ≤ shelfFactored y
  shelfLower b y =
    subst (λ z → z ≤ shelfFactored y)
      (trans (solve (cube (epsilon b) ∷ pop (shelfGround y) gp ∷
        pop (shelfGround y) gz ∷ pop (shelfGround y) gm ∷ []))
        (cong (cube (epsilon b) *_) (shelfGroundMass y)))
      (R.+-mono-≤
        (R.+-mono-≤
          (weightedBound b _ (shelfGround y) gp (boundReturn b gp ep (pumpPlus b) (iscPlus b)))
          (weightedBound b _ (shelfGround y) gz (boundReturn b gz ez (pumpZero b) (iscZero b))))
        (weightedBound b _ (shelfGround y) gm (boundReturn b gm em (pumpMinus b) (iscMinus b))))

  factoredLower : (b : PositiveRoutes) (y : G.Vector) →
    cube (epsilon b) * G.norm y ≤ factored y
  factoredLower b y =
    subst (λ z → z ≤ factored y)
      (solve (cube (epsilon b) ∷ pop y gp ∷ pop y gz ∷ pop y gm ∷
        pop y ep ∷ pop y ez ∷ pop y em ∷ pop y shelf ∷ []))
      (R.+-mono-≤
        (R.+-mono-≤
          (R.+-mono-≤
            (R.+-mono-≤
              (R.+-mono-≤
                (R.+-mono-≤
                  (weightedBound b _ y gp (boundGround b gp ep (pumpPlus b) (iscPlus b)))
                  (weightedBound b _ y gz (boundGround b gz ez (pumpZero b) (iscZero b))))
                (weightedBound b _ y gm (boundGround b gm em (pumpMinus b) (iscMinus b))))
              (weightedBound b _ y ep (boundExcited b ep (iscPlus b))))
            (weightedBound b _ y ez (boundExcited b ez (iscZero b))))
          (weightedBound b _ y em (boundExcited b em (iscMinus b))))
        (shelfLower b y))

  -- Same initial trace bound, using actual total Cayley norm.
  initialLower : (b : PositiveRoutes) (x : G.Vector) →
    cube (epsilon b) * G.norm x ≤ factored (U x)
  initialLower b x = subst (λ z → z ≤ factored (U x))
    (cong (cube (epsilon b) *_)
      (G.coherentNorm (G.axial i) (G.transverse i) (G.cayleyTime i) x))
    (factoredLower b (U x))
