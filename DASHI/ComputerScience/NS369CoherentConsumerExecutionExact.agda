module DASHI.ComputerScience.NS369CoherentConsumerExecutionExact where

-- Cut61: public finite coherent wave control. Use the literal existing
-- NV/NS Gaussian rational triple and its order-three action. This is
-- a linear superposition model; individual paths are not probabilities.
-- No cryptographic input, recovery algorithm or general simulation bound.
open import DASHI.Core.Prelude using (List; []; _∷_; _×_; _,_; proj₁; proj₂; _≡_; refl; cong; sym; trans)
open import Data.List.Base using (length)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_)
import Data.Rational.Properties as RP
open import Data.Rational.Solver using (module +-*-Solver)
open +-*-Solver using (solve; con; _:+_; _:*_; _:=_)
import DASHI.Physics.QuantumSensors.NVComplexC3NSBornExact as V
import DASHI.Physics.Closure.NSTriadKNFixedOutputCoherentCovariancePairDifferenceExact as NS
import DASHI.Core.ThreeChannelC3EquivarianceGateExact as G
import DASHI.ComputerScience.ConsumerExecutionPlanExact as E

-- Pay the actual NS pair-difference readout without enumerating pairs.
record Moments : Set where
  constructor moments
  field n sr sw srw : ℚ

momentFold : List (ℚ × ℚ) → Moments
momentFold [] = moments 0ℚ 0ℚ 0ℚ 0ℚ
momentFold ((r , w) ∷ xs) with momentFold xs
... | moments n sr sw srw = moments (1ℚ + n) (r + sr) (w + sw) (r * w + srw)

expected : List (ℚ × ℚ) → Moments
expected xs = moments (NS.natAsRational (length xs))
  (NS.rateSum proj₁ xs) (NS.workSum proj₂ xs) (NS.weightedWorkSum proj₁ proj₂ xs)

foldMatches : ∀ xs → momentFold xs ≡ expected xs
foldMatches [] = refl
foldMatches ((r , w) ∷ xs) rewrite foldMatches xs = refl

momentReadout : Moments → ℚ
momentReadout (moments n sr sw srw) = n * srw - sr * sw

pairReadoutExact : ∀ xs →
  momentReadout (momentFold xs) ≡ NS.pairDifferenceWorkSum proj₁ proj₂ xs
pairReadoutExact xs = trans (cong momentReadout (foldMatches xs))
  (sym (NS.pairDifferenceClosedForm proj₁ proj₂ xs))

-- Concrete application to the existing optical pair-work producer.
opticalPairReadout : V.WeightedOpticalTriple → ℚ
opticalPairReadout t = momentReadout (momentFold (V.pairWork t))

opticalPairReadoutExact : ∀ t → opticalPairReadout t ≡
  NS.pairDifferenceWorkSum proj₁ proj₂ (V.pairWork t)
opticalPairReadoutExact t = pairReadoutExact (V.pairWork t)


-- Tail-recursive paid evaluator. The reference fold above is kept
-- for its direct equality to the original NS three sums and count.
-- The accumulator carries four rationals; encoded bit size is separate.
mergeMoments : Moments → Moments → Moments
mergeMoments (moments n a b c) (moments m d e f) =
  moments (n + m) (a + d) (b + e) (c + f)

singleMoment : ℚ × ℚ → Moments
singleMoment (r , w) = moments 1ℚ r w (r * w)

emptyMoments : Moments
emptyMoments = moments 0ℚ 0ℚ 0ℚ 0ℚ

mergeAssoc : ∀ a b c →
  mergeMoments (mergeMoments a b) c ≡ mergeMoments a (mergeMoments b c)
mergeAssoc (moments a b c d) (moments e f g h) (moments i j k l)
  rewrite RP.+-assoc a e i | RP.+-assoc b f j |
          RP.+-assoc c g k | RP.+-assoc d h l = refl

mergeRightZero : ∀ a → mergeMoments a emptyMoments ≡ a
mergeRightZero (moments a b c d)
  rewrite RP.+-identityʳ a | RP.+-identityʳ b |
          RP.+-identityʳ c | RP.+-identityʳ d = refl

mergeLeftZero : ∀ a → mergeMoments emptyMoments a ≡ a
mergeLeftZero (moments a b c d)
  rewrite RP.+-identityˡ a | RP.+-identityˡ b |
          RP.+-identityˡ c | RP.+-identityˡ d = refl

foldCons : ∀ x xs →
  momentFold (x ∷ xs) ≡ mergeMoments (singleMoment x) (momentFold xs)
foldCons (r , w) xs with momentFold xs
... | moments n a b c = refl

foldAcc : Moments → List (ℚ × ℚ) → Moments
foldAcc a [] = a
foldAcc a (x ∷ xs) = foldAcc (mergeMoments a (singleMoment x)) xs

foldAccExact : ∀ a xs → foldAcc a xs ≡ mergeMoments a (momentFold xs)
foldAccExact a [] = sym (mergeRightZero a)
foldAccExact a (x ∷ xs) = trans (foldAccExact (mergeMoments a (singleMoment x)) xs)
  (trans (mergeAssoc a (singleMoment x) (momentFold xs))
    (cong (mergeMoments a) (sym (foldCons x xs))))

foldFast : List (ℚ × ℚ) → Moments
foldFast = foldAcc emptyMoments

fastExact : ∀ xs → foldFast xs ≡ momentFold xs
fastExact xs = trans (foldAccExact emptyMoments xs) (mergeLeftZero (momentFold xs))

pairFastExact : ∀ xs →
  momentReadout (foldFast xs) ≡ NS.pairDifferenceWorkSum proj₁ proj₂ xs
pairFastExact xs = trans (cong momentReadout (fastExact xs)) (pairReadoutExact xs)

opticalFastExact : ∀ t →
  momentReadout (foldFast (V.pairWork t)) ≡
  NS.pairDifferenceWorkSum proj₁ proj₂ (V.pairWork t)
opticalFastExact t = pairFastExact (V.pairWork t)

open V using (ComplexQ; complex; OpticalTriple; triple; rotate; _⊕_; modulusSquared)

zeroC : ComplexQ
zeroC = complex 0ℚ 0ℚ

zeroT : OpticalTriple
zeroT = triple zeroC zeroC zeroC

scaleC : ℚ → ComplexQ → ComplexQ
scaleC l (complex a b) = complex (l * a) (l * b)

scaleT : ℚ → OpticalTriple → OpticalTriple
scaleT l (triple a b c) = triple (scaleC l a) (scaleC l b) (scaleC l c)

addT : OpticalTriple → OpticalTriple → OpticalTriple
addT (triple a b c) (triple d e f) = triple (a ⊕ d) (b ⊕ e) (c ⊕ f)

sumT : List OpticalTriple → OpticalTriple
sumT [] = zeroT
sumT (x ∷ xs) = addT x (sumT xs)

record Weights : Set where
  constructor weights
  field l m r : ℚ

-- Actual finite coherent expansion and compact convolution on C3.
-- The full path list is a reference presentation, not a necessary
-- execution of the linear map. No unitary assumption on weights.
expand : Weights → List OpticalTriple → List OpticalTriple
expand (weights l m r) [] = []
expand (weights l m r) (x ∷ xs) =
  scaleT l x ∷ scaleT m (rotate x) ∷ scaleT r (rotate (rotate x)) ∷
    expand (weights l m r) xs

mix : Weights → OpticalTriple → OpticalTriple
mix (weights l m r) x =
  addT (scaleT l x) (addT (scaleT m (rotate x)) (scaleT r (rotate (rotate x))))

mixZeroScalar : ∀ l m r → l * 0ℚ + (m * 0ℚ + r * 0ℚ) ≡ 0ℚ
mixZeroScalar l m r = solve 3 (λ l m r →
  l :* con 0ℚ :+ (m :* con 0ℚ :+ r :* con 0ℚ) := con 0ℚ) refl l m r

mixZero : ∀ w → mix w zeroT ≡ zeroT
mixZero (weights l m r) rewrite mixZeroScalar l m r = refl

-- Exactly the scalar reassociation needed for the original fine sum.
mixScalar : ∀ l m r a b c d e f →
  l * a + (m * b + (r * c + (l * d + (m * e + r * f)))) ≡
  l * (a + d) + (m * (b + e) + r * (c + f))
mixScalar l m r a b c d e f = solve 9 (λ l m r a b c d e f →
  l :* a :+ (m :* b :+ (r :* c :+ (l :* d :+ (m :* e :+ r :* f))))
  := l :* (a :+ d) :+ (m :* (b :+ e) :+ r :* (c :+ f)))
  refl l m r a b c d e f

mergeStep : ∀ w x y →
  addT (scaleT (Weights.l w) x)
    (addT (scaleT (Weights.m w) (rotate x))
      (addT (scaleT (Weights.r w) (rotate (rotate x))) (mix w y)))
  ≡ mix w (addT x y)
mergeStep (weights l m r)
  (triple (complex ar ai) (complex br bi) (complex cr ci))
  (triple (complex dr di) (complex er ei) (complex fr fi))
  rewrite mixScalar l m r ar cr br dr fr er
        | mixScalar l m r ai ci bi di fi ei
        | mixScalar l m r br ar cr er dr fr
        | mixScalar l m r bi ai ci ei di fi
        | mixScalar l m r cr br ar fr er dr
        | mixScalar l m r ci bi ai fi ei di = refl

stepExact : ∀ w xs → sumT (expand w xs) ≡ mix w (sumT xs)
stepExact (weights l m r) [] = sym (mixZero (weights l m r))
stepExact (weights l m r) (x ∷ xs)
  rewrite stepExact (weights l m r) xs =
  mergeStep (weights l m r) x (sumT xs)

-- An actual action on the existing carrier, not a cardinality match.
tripleAction : G.OrderThreeAction OpticalTriple
tripleAction = record { rotate = rotate ; rotateCubed = V.rotateCubed }

mixEquivariant : ∀ w → G.EquivariantMap tripleAction tripleAction (mix w)
mixEquivariant (weights l m r) = record
  { intertwines = λ { (triple a b c) → refl } }

module Run = E.Execution (List OpticalTriple)

plan : List Weights → Run.Plan sumT sumT
plan [] = Run.finish
plan (w ∷ ws) = Run.advance (expand w) (mix w) (stepExact w) (plan ws)

-- Preserve all three labelled terminal masses, not merely a total.
masses : OpticalTriple → ℚ × (ℚ × ℚ)
masses (triple a b c) = modulusSquared a , (modulusSquared b , modulusSquared c)

allMassesExact : ∀ ws xs →
  masses (sumT (Run.fineRun (plan ws) xs)) ≡
  masses (Run.coarseRun (plan ws) (sumT xs))
allMassesExact ws xs = Run.terminal (plan ws) masses xs

-- Reuse the literal NS/Born interference equality on the retained
-- aggregate; no claim that the consumer needs every original path.
interferenceExact : ∀ ws xs →
  let y = Run.coarseRun (plan ws) (sumT xs) in
  V.coherentIntensity y ≡ V.incoherentIntensity y + V.signedWorkSum y
interferenceExact ws xs =
  V.bornInterferenceDecomposition (Run.coarseRun (plan ws) (sumT xs))
