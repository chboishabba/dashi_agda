module DASHI.Cognition.PNF.X369TernarySourceMaskPullbackExact where

-- Original Leech-LILA Anatolii Kornienko; DASHI source attachment.
-- Actual coherent c2_c3_residual router in LeechTransformer #5,
-- history_orbit_moe.py and trialectic_wave_prior.py, source commit
-- de585cc19167b26da206658d9ae947d23896b867.
-- Reuse the ORIGINAL phaseTraceSquare and support/sign fibre, not a
-- new ternary type. Only the integer source pullback is introduced.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Integer using (ℤ; _+_; _-_; _*_; +_)
open import Data.Integer.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:-_; _:*_; con; _:=_)
import Base369 as Base
import DASHI.Foundations.Base369TriTruthField as F3
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Codec.BalancedTritBitFibre as B
import DASHI.Cognition.PNF.X369TernarySupportOrientationConsumerExact as O
import DASHI.Cognition.PNF.X369IntegratedCausalCreditExact as IntegratedCredit

bit : Bool → ℤ
bit false = + 0
bit true = + 1

value : S.SSPTrit → ℤ
value S.sspNegOne = (+ 0) - (+ 1)
value S.sspZero = + 0
value S.sspPosOne = + 1

support : S.SSPTrit → ℤ
support t = bit (O.support t)

positive : S.SSPTrit → ℤ
positive t with B.signBit (O.encode t)
... | B.noSignBit = + 0
... | B.someSignBit false = + 1
... | B.someSignBit true = + 0

signedFromMasks : ∀ t → (+ 2) * positive t - support t ≡ value t
signedFromMasks S.sspNegOne = refl
signedFromMasks S.sspZero = refl
signedFromMasks S.sspPosOne = refl

supportFromSquare : ∀ t → support t ≡ value t * value t
supportFromSquare S.sspNegOne = refl
supportFromSquare S.sspZero = refl
supportFromSquare S.sspPosOne = refl

-- Per-lane form of the native popcount identities. XOR on bits p,q
-- is p+q-2pq. The sign on an inactive lane is never consulted.
signedLane : S.SSPTrit → S.SSPTrit → ℤ
signedLane x y =
  support x * support y -
  (+ 2) * ((positive x + positive y - (+ 2) * positive x * positive y)
           * (support x * support y))

signedLaneCorrect : ∀ x y → signedLane x y ≡ value x * value y
signedLaneCorrect S.sspNegOne S.sspNegOne = refl
signedLaneCorrect S.sspNegOne S.sspZero = refl
signedLaneCorrect S.sspNegOne S.sspPosOne = refl
signedLaneCorrect S.sspZero S.sspNegOne = refl
signedLaneCorrect S.sspZero S.sspZero = refl
signedLaneCorrect S.sspZero S.sspPosOne = refl
signedLaneCorrect S.sspPosOne S.sspNegOne = refl
signedLaneCorrect S.sspPosOne S.sspZero = refl
signedLaneCorrect S.sspPosOne S.sspPosOne = refl

evenLane : S.SSPTrit → S.SSPTrit → ℤ
evenLane x y = (+ 2) * (support x * positive y) - support x * support y

evenLaneCorrect : ∀ x y → evenLane x y ≡ support x * value y
evenLaneCorrect S.sspNegOne S.sspNegOne = refl
evenLaneCorrect S.sspNegOne S.sspZero = refl
evenLaneCorrect S.sspNegOne S.sspPosOne = refl
evenLaneCorrect S.sspZero S.sspNegOne = refl
evenLaneCorrect S.sspZero S.sspZero = refl
evenLaneCorrect S.sspZero S.sspPosOne = refl
evenLaneCorrect S.sspPosOne S.sspNegOne = refl
evenLaneCorrect S.sspPosOne S.sspZero = refl
evenLaneCorrect S.sspPosOne S.sspPosOne = refl

-- The exact original ordered channels on rotate3(a,b,c)=(b,c,a).
-- All nine variables are arbitrary integers (including a common
-- dyadic numerator bank), not merely finite fixture coefficients.
sourcePullback : ∀ (a b c A C₁ C₂ u v w : ℤ) →
  u * (b * A + c * C₁ + a * C₂) +
  v * (b * C₁ + c * C₂ + a * A) +
  w * (b * C₂ + c * A + a * C₁)
  ≡ (u * b + v * a + w * c) * A +
    (u * c + v * b + w * a) * C₁ +
    (u * a + v * c + w * b) * C₂
sourcePullback a b c A C₁ C₂ u v w =
  solve 9 (λ a b c A B C u v w →
    ((u :* ((b :* A) :+ (c :* B) :+ (a :* C))) :+
     (v :* ((b :* B) :+ (c :* C) :+ (a :* A))) :+
     (w :* ((b :* C) :+ (c :* A) :+ (a :* B))))
    :=
    (((u :* b :+ v :* a :+ w :* c) :* A) :+
     ((u :* c :+ v :* b :+ w :* a) :* B) :+
     ((u :* a :+ v :* c :+ w :* b) :* C))) refl a b c A C₁ C₂ u v w

commonScoreCancels : ∀ g x y → (g + x) - (g + y) ≡ x - y
commonScoreCancels g x y =
  solve 3 (λ g x y → ((g :+ x) :- (g :+ y)) := (x :- y)) refl g x y

-- Actual source FFT unary score is common; this does not establish
-- FP32 equality, learned FFN descent, mixture or arbitrary recurrence.

-- Arithmetic residue chart, distinct from semantic TriTruth encoding.
residue : S.SSPTrit → Base.TriTruth
residue S.sspNegOne = Base.tri-high
residue S.sspZero = Base.tri-low
residue S.sspPosOne = Base.tri-mid

unresidue : Base.TriTruth → S.SSPTrit
unresidue Base.tri-low = S.sspZero
unresidue Base.tri-mid = S.sspPosOne
unresidue Base.tri-high = S.sspNegOne

negative : S.SSPTrit → ℤ
negative x = support x - positive x

vacancy : S.SSPTrit → ℤ
vacancy x = (+ 1) - support x

addMaskValue : S.SSPTrit → S.SSPTrit → ℤ
addMaskValue x y =
  (positive x * vacancy y + vacancy x * positive y + negative x * negative y) -
  (negative x * vacancy y + vacancy x * negative y + positive x * positive y)

addMaskCorrect : ∀ x y → addMaskValue x y ≡ value (unresidue (F3.triAdd (residue x) (residue y)))
addMaskCorrect S.sspNegOne S.sspNegOne = refl
addMaskCorrect S.sspNegOne S.sspZero = refl
addMaskCorrect S.sspNegOne S.sspPosOne = refl
addMaskCorrect S.sspZero S.sspNegOne = refl
addMaskCorrect S.sspZero S.sspZero = refl
addMaskCorrect S.sspZero S.sspPosOne = refl
addMaskCorrect S.sspPosOne S.sspNegOne = refl
addMaskCorrect S.sspPosOne S.sspZero = refl
addMaskCorrect S.sspPosOne S.sspPosOne = refl

mulMaskCorrect : ∀ x y → signedLane x y ≡ value (unresidue (F3.triMul (residue x) (residue y)))
mulMaskCorrect S.sspNegOne S.sspNegOne = refl
mulMaskCorrect S.sspNegOne S.sspZero = refl
mulMaskCorrect S.sspNegOne S.sspPosOne = refl
mulMaskCorrect S.sspZero S.sspNegOne = refl
mulMaskCorrect S.sspZero S.sspZero = refl
mulMaskCorrect S.sspZero S.sspPosOne = refl
mulMaskCorrect S.sspPosOne S.sspNegOne = refl
mulMaskCorrect S.sspPosOne S.sspZero = refl
mulMaskCorrect S.sspPosOne S.sspPosOne = refl

-- One actual carry step. Euclidean division supplies c+t=r+2q.
-- Lean mirror supplies the scan and remainder bounds.
carryReassociate : ∀ (R P c t : ℤ) → (R + P * c) + P * t ≡ R + P * (c + t)
carryReassociate R P c t =
  solve 4 (λ R P c t → ((R :+ P :* c) :+ P :* t) := (R :+ P :* (c :+ t))) refl R P c t

carrySplit : ∀ (R P r q : ℤ) → R + P * (r + (+ 2) * q) ≡ (R + P * r) + ((+ 2) * P) * q
carrySplit R P r q =
  solve 4 (λ R P r q → (R :+ P :* (r :+ con (+ 2) :* q)) := ((R :+ P :* r) :+ (con (+ 2) :* P) :* q)) refl R P r q

carryStepInvariant : ∀ (R P c t r q : ℤ) → c + t ≡ r + (+ 2) * q →
  (R + P * c) + P * t ≡ (R + P * r) + ((+ 2) * P) * q
carryStepInvariant R P c t r q eq =
  trans (carryReassociate R P c t)
    (trans (cong (λ n → R + P * n) eq) (carrySplit R P r q))


-- Path extension of the same source bank: all ordered cross-depth
-- terms are retained. This is integer arithmetic, not carryless F3.
radixCross : ∀ (a b c d p q : ℤ) →
  (a + p * b) * (c + q * d)
  ≡ a * c + q * (a * d) + p * (b * c) + (p * q) * (b * d)
radixCross a b c d p q =
  solve 6 (λ a b c d p q →
    ((a :+ p :* b) :* (c :+ q :* d)) :=
    (a :* c :+ q :* (a :* d) :+ p :* (b :* c) :+ (p :* q) :* (b :* d)))
    refl a b c d p q

radixSquare : ∀ (a b p : ℤ) →
  (a + p * b) * (a + p * b)
  ≡ a * a + (+ 2) * p * (a * b) + p * p * (b * b)
radixSquare a b p =
  solve 3 (λ a b p →
    ((a :+ p :* b) :* (a :+ p :* b)) :=
    (a :* a :+ con (+ 2) :* p :* (a :* b) :+ p :* p :* (b :* b)))
    refl a b p

-- The third finite difference of any quadratic vanishes.
quadratic : ℤ → ℤ → ℤ → ℤ → ℤ
quadratic c a b t = c + a * t + b * (t * t)

quadraticThirdDifference : ∀ c a b →
  quadratic c a b (+ 3) - (+ 3) * quadratic c a b (+ 2)
  + (+ 3) * quadratic c a b (+ 1) - quadratic c a b (+ 0) ≡ (+ 0)
quadraticThirdDifference c a b =
  solve 3 (λ c a b →
    ((c :+ a :* con (+ 3) :+ b :* (con (+ 3) :* con (+ 3)))
     :- con (+ 3) :* (c :+ a :* con (+ 2) :+ b :* (con (+ 2) :* con (+ 2)))
     :+ con (+ 3) :* (c :+ a :* con (+ 1) :+ b :* (con (+ 1) :* con (+ 1)))
     :- (c :+ a :* con (+ 0) :+ b :* (con (+ 0) :* con (+ 0)))) := con (+ 0))
    refl c a b

import DASHI.Cognition.PNF.X369R4TopKSourceKinkWitnessExact as KinkSource
import DASHI.Cognition.ResponseKink as Kink
import Data.Nat.Base as N
open import Data.Empty using (⊥)

-- Literal original bucket sequence, not a fitted quadratic.
fixtureThirdDifference :
  (+ (KinkSource.r4FixtureNatResponse Kink.overloaded))
  - (+ 3) * (+ (KinkSource.r4FixtureNatResponse Kink.selected))
  + (+ 3) * (+ (KinkSource.r4FixtureNatResponse Kink.recruited))
  - (+ (KinkSource.r4FixtureNatResponse Kink.insufficient))
  ≡ (+ 0) - (+ 21)
fixtureThirdDifference = refl

fixtureNotQuadratic : ∀ c a b →
  quadratic c a b (+ 0) ≡ (+ 0) →
  quadratic c a b (+ 1) ≡ (+ 2) →
  quadratic c a b (+ 2) ≡ (+ 9) →
  quadratic c a b (+ 3) ≡ (+ 0) → ⊥
fixtureNotQuadratic c a b h0 h1 h2 h3 with quadraticThirdDifference c a b
... | eq rewrite h0 | h1 | h2 | h3 = impossible eq
  where
  impossible : (+ 0) - (+ 3) * (+ 9) + (+ 3) * (+ 2) - (+ 0) ≡ (+ 0) → ⊥
  impossible ()

-- A shape-only rational candidate, cleared of denominators.
-- This instantiates the original owner; it is not an R4 fit.
stageLoad : Kink.DriveStage → N.ℕ
stageLoad Kink.insufficient = 0
stageLoad Kink.recruited = 1
stageLoad Kink.selected = 2
stageLoad Kink.overloaded = 3

pathShapeResponse : Kink.DriveStage → N.ℕ
pathShapeResponse t = N._*_ (stageLoad t) (N._∸_ 4 (stageLoad t))

pathShapeProfile : Kink.RecruitmentSuppressionProfile Kink.DriveStage
pathShapeProfile = record
  { lowInput = Kink.insufficient
  ; prePeakInput = Kink.recruited
  ; peakInput = Kink.selected
  ; overloadInput = Kink.overloaded
  ; response = pathShapeResponse
  ; low-to-prePeak-rise = N.s≤s N.z≤n
  ; prePeak-to-peak-rise = N.s≤s (N.s≤s (N.s≤s (N.s≤s N.z≤n)))
  ; overload-below-peak = N.s≤s (N.s≤s (N.s≤s (N.s≤s N.z≤n)))
  }


-- Exact selected four-load bucket readout on the original two digit
-- paths. The pair is (low, high); two is -1 + 3. Off-domain refuses.
open import Data.Maybe.Base using (Maybe; just; nothing)

fixtureBucket : S.SSPTrit → S.SSPTrit → Maybe N.ℕ
fixtureBucket S.sspZero S.sspZero = just 0
fixtureBucket S.sspPosOne S.sspZero = just 2
fixtureBucket S.sspNegOne S.sspPosOne = just 9
fixtureBucket S.sspZero S.sspPosOne = just 0
fixtureBucket _ _ = nothing

fixtureLow : Kink.DriveStage → S.SSPTrit
fixtureLow Kink.insufficient = S.sspZero
fixtureLow Kink.recruited = S.sspPosOne
fixtureLow Kink.selected = S.sspNegOne
fixtureLow Kink.overloaded = S.sspZero

fixtureHigh : Kink.DriveStage → S.SSPTrit
fixtureHigh Kink.insufficient = S.sspZero
fixtureHigh Kink.recruited = S.sspZero
fixtureHigh Kink.selected = S.sspPosOne
fixtureHigh Kink.overloaded = S.sspPosOne

fixturePathReopens : ∀ t →
  fixtureBucket (fixtureLow t) (fixtureHigh t) ≡
  just (KinkSource.r4FixtureNatResponse t)
fixturePathReopens Kink.insufficient = refl
fixturePathReopens Kink.recruited = refl
fixturePathReopens Kink.selected = refl
fixturePathReopens Kink.overloaded = refl

-- Coefficient-side / trace-side contraction is a reindexing of the
-- original compatible pair, not a different solution family. Attach to
-- the existing field chart (tri-low is field zero, NOT SSP -1).
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)

coefficientToTraceFibre : ∀ {C Z : Set} {valid : C → Z → Set} →
  Σ C (λ c → Σ Z (valid c)) → Σ Z (λ z → Σ C (λ c → valid c z))
coefficientToTraceFibre (c , (z , p)) = z , (c , p)

traceFibreToCoefficient : ∀ {C Z : Set} {valid : C → Z → Set} →
  Σ Z (λ z → Σ C (λ c → valid c z)) → Σ C (λ c → Σ Z (valid c))
traceFibreToCoefficient (z , (c , p)) = c , (z , p)

coefficientTraceRoundtrip : ∀ {C Z : Set} {valid : C → Z → Set}
  (p : Σ C (λ c → Σ Z (valid c))) →
  traceFibreToCoefficient {valid = valid}
    (coefficientToTraceFibre {valid = valid} p) ≡ p
coefficientTraceRoundtrip (c , (z , p)) = refl

traceCoefficientRoundtrip : ∀ {C Z : Set} {valid : C → Z → Set}
  (p : Σ Z (λ z → Σ C (λ c → valid c z))) →
  coefficientToTraceFibre {valid = valid}
    (traceFibreToCoefficient {valid = valid} p) ≡ p
traceCoefficientRoundtrip (z , (c , p)) = refl

-- Total relational lift of a selected recurrent update. The latent
-- counterfactual T result for r=0 cannot change the original history.
routeBlend : Base.TriTruth → Base.TriTruth → Base.TriTruth → Base.TriTruth
routeBlend r t h = F3.triAdd (F3.triMul r t)
  (F3.triMul (F3.triAdd F3.triOne (F3.triNeg (F3.triMul r r))) h)

routeBlendInactive : ∀ t h → routeBlend Base.tri-low t h ≡ h
routeBlendInactive t h = F3.triAdd-identityˡ h

routeBlendPositive : ∀ t h → routeBlend Base.tri-mid t h ≡ t
routeBlendPositive t h =
  trans (cong (F3.triAdd t) (F3.triMul-zeroˡ h)) (F3.triAdd-identityʳ t)

routeBlendNegative : ∀ t h → routeBlend Base.tri-high t h ≡ F3.triMul Base.tri-high t
routeBlendNegative t h =
  trans (cong (F3.triAdd (F3.triMul Base.tri-high t)) (F3.triMul-zeroˡ h))
    (F3.triAdd-identityʳ (F3.triMul Base.tri-high t))

-- Persistent reset-window credit is pointwise in the original learned
-- coefficient member; hard obstruction absorbs, ordinary loss adds.
-- Keep these counters outside the primitive ternary learned carrier.
module RetainedCredit where
  open import Relation.Binary.PropositionalEquality using (sym)
  open import Data.Nat using (ℕ; zero) renaming (_+_ to _⊕_)
  open import Data.Nat.Properties using (+-assoc; +-identityˡ)
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)
  open import Data.List.Base using (List; []; _∷_; _++_)

  creditJoin : Maybe ℕ → Maybe ℕ → Maybe ℕ
  creditJoin (just a) (just b) = just (a ⊕ b)
  creditJoin (just a) nothing = nothing
  creditJoin nothing b = nothing

  creditJoinAssoc : ∀ a b c →
    creditJoin (creditJoin a b) c ≡ creditJoin a (creditJoin b c)
  creditJoinAssoc nothing b c = refl
  creditJoinAssoc (just a) nothing c = refl
  creditJoinAssoc (just a) (just b) nothing = refl
  creditJoinAssoc (just a) (just b) (just c) = cong just (+-assoc a b c)

  creditFold : List (Maybe ℕ) → Maybe ℕ
  creditFold [] = just zero
  creditFold (a ∷ as) = creditJoin a (creditFold as)

  creditIdentity : ∀ a → creditJoin (just zero) a ≡ a
  creditIdentity nothing = refl
  creditIdentity (just a) = cong just (+-identityˡ a)

  creditFoldAppend : ∀ xs ys →
    creditFold (xs ++ ys) ≡ creditJoin (creditFold xs) (creditFold ys)
  creditFoldAppend [] ys = sym (creditIdentity (creditFold ys))
  creditFoldAppend (a ∷ as) ys =
    trans (cong (creditJoin a) (creditFoldAppend as ys))
      (sym (creditJoinAssoc a (creditFold as) (creditFold ys)))

  resetWindowCost : ∀ {C Z : Set} (trace : C → Z)
    (cost : C → Z → Maybe ℕ) (c : C) (z : Z) →
    trace c ≡ z → cost c z ≡ cost c (trace c)
  resetWindowCost trace cost c .(trace c) refl = refl

-- Exact carrier for the existing independently addressed SLR support
-- projection. Authentication is a retained source property, NOT truth.
-- The Boolean flags use the existing 0/+1 trit embedding.
module ParallelSupport where
  open import Relation.Binary.PropositionalEquality using (sym)
  data Observation : Set where
    missing : Observation
    observed : Bool → Bool → Bool → Observation

  record Frame : Set where
    constructor frame
    field
      sign : S.SSPTrit
      present positiveFlag negativeFlag authenticatedFlag : Bool

  supportSign : Bool → Bool → S.SSPTrit
  supportSign false false = S.sspZero
  supportSign false true = S.sspNegOne
  supportSign true false = S.sspPosOne
  supportSign true true = S.sspZero

  encodeAxis : Observation → Frame
  encodeAxis missing = frame S.sspZero false false false false
  encodeAxis (observed p n a) = frame (supportSign p n) true p n a

  reopenAxis : Frame → Observation
  reopenAxis (frame _ false _ _ _) = missing
  reopenAxis (frame _ true p n a) = observed p n a

  axisRoundtrip : ∀ o → reopenAxis (encodeAxis o) ≡ o
  axisRoundtrip missing = refl
  axisRoundtrip (observed p n a) = refl

  axisInjective : ∀ x y → encodeAxis x ≡ encodeAxis y → x ≡ y
  axisInjective x y eq =
    trans (sym (axisRoundtrip x)) (trans (cong reopenAxis eq) (axisRoundtrip y))

  zeroProjectionCollision :
    Frame.sign (encodeAxis missing) ≡
    Frame.sign (encodeAxis (observed true true true))
  zeroProjectionCollision = refl

-- A removed deterministic application can be reconstructed from its
-- original coefficient assignment and retained predecessors. The
-- consumer loss depends only on the retained part. Iterating this
-- single unique-extension step along the acyclic unroll preserves the
-- original coefficient fibre, including all unused free coefficients.
module CausalDemand where
  open import Agda.Builtin.Sigma using (Σ; _,_)
  open import Agda.Builtin.Maybe using (Maybe)
  open import Data.Nat using (ℕ)

  extend : ∀ {C D R : Set} (fill : C → D → R) (c : C) →
    (d : D) → Σ D (λ x → Σ R (λ r → fill c x ≡ r))
  extend fill c d = d , (fill c d , refl)

  restrict : ∀ {C D R : Set} (fill : C → D → R) (c : C) →
    Σ D (λ d → Σ R (λ r → fill c d ≡ r)) → D
  restrict fill c (d , r) = d

  restrictExtend : ∀ {C D R : Set} (fill : C → D → R) (c : C) (d : D) →
    restrict fill c (extend fill c d) ≡ d
  restrictExtend fill c d = refl

  extendRestrict : ∀ {C D R : Set} (fill : C → D → R) (c : C)
    (z : Σ D (λ d → Σ R (λ r → fill c d ≡ r))) →
    extend fill c (restrict fill c z) ≡ z
  extendRestrict fill c (d , (.(fill c d) , refl)) = refl

  demandCost : ∀ {C D R : Set} (fill : C → D → R) (c : C)
    (cost : C → D → Maybe ℕ)
    (z : Σ D (λ d → Σ R (λ r → fill c d ≡ r))) →
    cost c (restrict fill c (extend fill c (restrict fill c z))) ≡
    cost c (restrict fill c z)
  demandCost fill c cost z = refl

-- Scalar affine feedback in the existing ternary field: after the
-- first step, six further steps return the same scalar state.
module AffineFeedback where
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  step : Base.TriTruth → Base.TriTruth → Base.TriTruth → Base.TriTruth
  step a b h = F3.triAdd (F3.triMul a h) b

  iterate : Nat → (Base.TriTruth → Base.TriTruth) →
    Base.TriTruth → Base.TriTruth
  iterate zero g h = h
  iterate (suc n) g h = iterate n g (g h)

  affinePeriod : ∀ a b h →
    iterate 7 (step a b) h ≡ step a b h
  affinePeriod Base.tri-low Base.tri-low Base.tri-low = refl
  affinePeriod Base.tri-low Base.tri-low Base.tri-mid = refl
  affinePeriod Base.tri-low Base.tri-low Base.tri-high = refl
  affinePeriod Base.tri-low Base.tri-mid Base.tri-low = refl
  affinePeriod Base.tri-low Base.tri-mid Base.tri-mid = refl
  affinePeriod Base.tri-low Base.tri-mid Base.tri-high = refl
  affinePeriod Base.tri-low Base.tri-high Base.tri-low = refl
  affinePeriod Base.tri-low Base.tri-high Base.tri-mid = refl
  affinePeriod Base.tri-low Base.tri-high Base.tri-high = refl
  affinePeriod Base.tri-mid Base.tri-low Base.tri-low = refl
  affinePeriod Base.tri-mid Base.tri-low Base.tri-mid = refl
  affinePeriod Base.tri-mid Base.tri-low Base.tri-high = refl
  affinePeriod Base.tri-mid Base.tri-mid Base.tri-low = refl
  affinePeriod Base.tri-mid Base.tri-mid Base.tri-mid = refl
  affinePeriod Base.tri-mid Base.tri-mid Base.tri-high = refl
  affinePeriod Base.tri-mid Base.tri-high Base.tri-low = refl
  affinePeriod Base.tri-mid Base.tri-high Base.tri-mid = refl
  affinePeriod Base.tri-mid Base.tri-high Base.tri-high = refl
  affinePeriod Base.tri-high Base.tri-low Base.tri-low = refl
  affinePeriod Base.tri-high Base.tri-low Base.tri-mid = refl
  affinePeriod Base.tri-high Base.tri-low Base.tri-high = refl
  affinePeriod Base.tri-high Base.tri-mid Base.tri-low = refl
  affinePeriod Base.tri-high Base.tri-mid Base.tri-mid = refl
  affinePeriod Base.tri-high Base.tri-mid Base.tri-high = refl
  affinePeriod Base.tri-high Base.tri-high Base.tri-low = refl
  affinePeriod Base.tri-high Base.tri-high Base.tri-mid = refl
  affinePeriod Base.tri-high Base.tri-high Base.tri-high = refl

-- The coefficient projection reuses the original ternary field.
-- Positive powers reduce to degree one or two, and an absent
-- input multiplies its coefficient to zero without deleting the owner.
module ConsumerPolynomial where
  coefficientCube : ∀ r →
    F3.triMul (F3.triMul r r) r ≡ r
  coefficientCube Base.tri-low = refl
  coefficientCube Base.tri-mid = refl
  coefficientCube Base.tri-high = refl

  inactiveBlendFactor : ∀ r →
    F3.triMul (F3.triAdd F3.triOne (F3.triNeg (F3.triMul r r))) r
    ≡ F3.triZero
  inactiveBlendFactor Base.tri-low = refl
  inactiveBlendFactor Base.tri-mid = refl
  inactiveBlendFactor Base.tri-high = refl

-- Exact finite selector matching the three disjoint masks of
-- x369_ternary_selected_ports.chooseWord. This is a lowering law for
-- an already specified finite activation table, not a new GELU fit.
module FiniteActivationSelection where
  open F3 using (triAdd; triMul; triNeg; triOne)

  negativeMask : Base.TriTruth → Base.TriTruth
  negativeMask x = triNeg (triMul x (triAdd x (triNeg triOne)))

  zeroMask : Base.TriTruth → Base.TriTruth
  zeroMask x = triAdd triOne (triNeg (triMul x x))

  positiveMask : Base.TriTruth → Base.TriTruth
  positiveMask x = triNeg (triMul x (triAdd x triOne))

  select : Base.TriTruth → Base.TriTruth → Base.TriTruth →
    Base.TriTruth → Base.TriTruth
  select x n z p =
    triAdd (triMul (negativeMask x) n)
      (triAdd (triMul (zeroMask x) z) (triMul (positiveMask x) p))

  selectNegative : ∀ n z p → select Base.tri-high n z p ≡ n
  selectNegative n z p
    rewrite F3.triMul-identityˡ n | F3.triMul-zeroˡ z
          | F3.triMul-zeroˡ p | F3.triAdd-identityʳ n = refl

  selectZero : ∀ n z p → select Base.tri-low n z p ≡ z
  selectZero n z p
    rewrite F3.triMul-zeroˡ n | F3.triMul-identityˡ z
          | F3.triMul-zeroˡ p | F3.triAdd-identityʳ z
          | F3.triAdd-identityˡ z = refl

  selectPositive : ∀ n z p → select Base.tri-mid n z p ≡ p
  selectPositive n z p
    rewrite F3.triMul-zeroˡ n | F3.triMul-zeroˡ z
          | F3.triMul-identityˡ p | F3.triAdd-identityˡ p = refl

-- The GPU evaluates cumulative loss as total observations minus hits.
-- Counts belong to evidence metadata, never to the learned trit carrier.
module CreditHitComplement where
  open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
  open import Agda.Builtin.List using (List; []; _∷_)
  open import Data.Nat.Properties using (+-suc)

  hits : List Bool → Nat
  hits [] = zero
  hits (true ∷ xs) = suc (hits xs)
  hits (false ∷ xs) = hits xs

  misses : List Bool → Nat
  misses [] = zero
  misses (true ∷ xs) = misses xs
  misses (false ∷ xs) = suc (misses xs)

  count : List Bool → Nat
  count [] = zero
  count (_ ∷ xs) = suc (count xs)

  open import Data.List.Base using (_++_)

  -- Actual cumulative disjoint-range loss: append original hit/miss
  -- observations, not two copies of the old prefix.
  missesAppend : ∀ xs ys → misses (xs ++ ys) ≡ misses xs + misses ys
  missesAppend [] ys = refl
  missesAppend (true ∷ xs) ys = missesAppend xs ys
  missesAppend (false ∷ xs) ys = cong suc (missesAppend xs ys)

  hitMissTotal : ∀ xs → hits xs + misses xs ≡ count xs
  hitMissTotal [] = refl
  hitMissTotal (true ∷ xs) = cong suc (hitMissTotal xs)
  hitMissTotal (false ∷ xs) =
    trans (+-suc (hits xs) (misses xs)) (cong suc (hitMissTotal xs))

-- Actual local block-reset transport. This is not a continuous-history
-- generation theorem. The zero older-coordinate coefficient forgets
-- the root prefix; therefore a return inverse must NOT be assumed.
module ObservableBlockTransport where
  olderZeroForgets : ∀ j v x y z →
    F3.triAdd j (F3.triAdd (F3.triMul F3.triZero x) (F3.triMul v z))
    ≡ F3.triAdd j (F3.triAdd (F3.triMul F3.triZero y) (F3.triMul v z))
  olderZeroForgets j v x y z
    rewrite F3.triMul-zeroˡ x | F3.triMul-zeroˡ y = refl

  nonzeroRouteSquare : ∀ r → F3.triIsZero r ≡ false →
    F3.triMul r r ≡ F3.triOne
  nonzeroRouteSquare Base.tri-low ()
  nonzeroRouteSquare Base.tri-mid p = refl
  nonzeroRouteSquare Base.tri-high p = refl

-- Reverse fibre pulling for the actual ranked block receiver.
-- A paid prefix cannot reopen; an unresolved prefix depends only on
-- the next digit comparison. Pointwise Boolean predicates denote
-- sets of original roots; intersection retains original identities.
module RankedBlockPullback where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)

  data Comparison : Set where
    below equal above : Comparison

  advance : Bool → Comparison → Maybe Bool
  advance false c = just false
  advance true below = just false
  advance true equal = just true
  advance true above = nothing

  paidNeverReopens : ∀ c → advance false c ≡ just false
  paidNeverReopens c = refl

  and : Bool → Bool → Bool
  and false b = false
  and true b = b

  pull : ∀ {A B : Set} → (A → B) → (B → Bool) → A → Bool
  pull f p x = p (f x)

  pullIntersection : ∀ {A B : Set} (f : A → B)
    (p q : B → Bool) (x : A) →
    pull f (λ y → and (p y) (q y)) x ≡
    and (pull f p x) (pull f q x)
  pullIntersection f p q x = refl
