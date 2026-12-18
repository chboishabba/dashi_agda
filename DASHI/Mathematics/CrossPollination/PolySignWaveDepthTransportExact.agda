module DASHI.Mathematics.CrossPollination.PolySignWaveDepthTransportExact where

-- Original DASHI owners (not new foundational machinery):
-- IndexedRelationalHyperfabricSpineExact: arbitrary B^k addresses;
-- AlexanderHornedNativeBalancedTernaryEndTowerExact: generic snoc/dropLast;
-- MultiscaleMDL and StratifiedResolutionTowerExact: residual/inverse limit;
-- Base369WaveContinuousSymbolicCodingExact: exact arbitrary payload;
-- Base369FiniteOperatorRelationalShellExact: actual finite sum classes;
-- EisensteinThreeSixSymmetryExact: original three-phase wave carrier.
-- Classical inverse systems, cyclic characters and PolySign (Golden/von
-- Eitzen); this is a concrete consumer weld, not new general theory.
-- Source-written; no Agda kernel acceptance.

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _≡_; refl; cong; cong₂; sym; trans; _×_; _,_; ⊥)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Base369 as Base
import Data.Fin.Base as Fin
import DASHI.Core.IndexedRelationalHyperfabricSpineExact as Indexed
import DASHI.Core.MultiscaleMDL as MDL
import DASHI.Foundations.StratifiedResolutionTowerExact as Tower
import DASHI.Mathematics.Topology.AlexanderHornedNativeBalancedTernaryEndTowerExact as End
import DASHI.Mathematics.CrossPollination.PolySignArbitraryBaseResidualExact as P
import DASHI.Mathematics.CrossPollination.Base369FiniteOperatorRelationalShellExact as Rel
import DASHI.Foundations.Base369WaveContinuousSymbolicCodingExact as Symbol
import DASHI.Foundations.Base369TriTruthField as F3
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Biology.EisensteinThreeSixSymmetryExact as Ph

-- Existing arbitrary-arity address type, with rational coefficient payload.
CoefficientLevel : Nat → Set
CoefficientLevel n = Indexed.Address ℚ n

last : ∀ {n} → CoefficientLevel (suc n) → ℚ
last (a ∷ xs) = P.lastFrom a xs

lastFromSnoc : ∀ {n} a (xs : CoefficientLevel n) b →
  P.lastFrom a (End.snoc xs b) ≡ b
lastFromSnoc a [] b = refl
lastFromSnoc a (x ∷ xs) b = lastFromSnoc x xs b

lastSnoc : ∀ {n} (xs : CoefficientLevel n) b →
  last (End.snoc xs b) ≡ b
lastSnoc [] b = refl
lastSnoc (a ∷ xs) b = lastFromSnoc a xs b

rejoin : ∀ {n} (xs : CoefficientLevel (suc n)) →
  End.snoc (End.dropLast xs) (last xs) ≡ xs
rejoin (a ∷ []) = refl
rejoin (a ∷ b ∷ xs) = cong (a ∷_) (rejoin (b ∷ xs))

coefficientTower : MDL.MultiscaleCarrier
coefficientTower = record
  { Carrier = CoefficientLevel
  ; project = End.dropLast
  ; lift = λ xs → End.snoc xs 0ℚ
  ; project-lift = λ xs → End.dropLastSnoc xs 0ℚ
  }

coefficientResidual : MDL.ResidualCodec coefficientTower
coefficientResidual = record
  { Residual = λ _ → ℚ
  ; residual = last
  ; reconstruct = End.snoc
  ; reconstruct-project-residual = rejoin
  }

coefficientHistoryTower : Tower.ResolutionTower
coefficientHistoryTower = Tower.resolutionTowerFromMultiscale coefficientTower

CoefficientHistory : Set₁
CoefficientHistory = Tower.InverseLimitPoint coefficientHistoryTower

CoefficientStream : Set
CoefficientStream = Nat → ℚ

prefix : (n : Nat) → CoefficientStream → CoefficientLevel n
prefix zero f = []
prefix (suc n) f = End.snoc (prefix n f) (f n)

prefixHistory : CoefficientStream → CoefficientHistory
prefixHistory f = Tower.inverseLimitPoint
  (λ n → prefix n f)
  (λ n → End.dropLastSnoc (prefix n f) (f n))

historyStream : CoefficientHistory → CoefficientStream
historyStream h n = last (Tower.atResolution h (suc n))

streamRoundTrip : ∀ f n → historyStream (prefixHistory f) n ≡ f n
streamRoundTrip f n = lastSnoc (prefix n f) (f n)

-- Explicit pointwise / levelwise inverse; no function extensionality axiom.
historyRoundTrip : ∀ h n →
  Tower.atResolution (prefixHistory (historyStream h)) n ≡
  Tower.atResolution h n
historyRoundTrip h zero with Tower.atResolution h zero
... | [] = refl
historyRoundTrip h (suc n) =
  trans (cong (λ xs → End.snoc xs (historyStream h n)) (historyRoundTrip h n))
    (trans
      (cong (λ xs → End.snoc xs (historyStream h n)) (sym (Tower.coherent h n)))
      (rejoin (Tower.atResolution h (suc n))))

-- The anchored PolySign chart commutes with ordinary coordinate truncation.
differencesDrop : ∀ {n} a (xs : Vec ℚ (suc n)) →
  End.dropLast (P.differences a xs) ≡ P.differences a (End.dropLast xs)
differencesDrop a (x ∷ []) = refl
differencesDrop a (x ∷ y ∷ xs) =
  cong₂ _∷_ refl (differencesDrop a (y ∷ xs))

chartPrefixSquare : ∀ {n} (xs : Vec ℚ (suc (suc n))) →
  End.dropLast (P.chart xs) ≡ P.chart (End.dropLast xs)
chartPrefixSquare (a ∷ xs) = differencesDrop a xs

-- Every level is exactly recoverable through the previous antipodal code.
historyChart : (h : CoefficientHistory) (n : Nat) → P.Code n
historyChart h n = P.encode (Tower.atResolution h n)

historyChartReadback : ∀ h n →
  P.decode {n} (historyChart h n) ≡ Tower.atResolution h n
historyChartReadback h n = P.decodeEncode (Tower.atResolution h n)

historyChartSquare : ∀ h n →
  End.dropLast (P.decode {suc n} (historyChart h (suc n))) ≡
  P.decode {n} (historyChart h n)
historyChartSquare h n =
  trans (cong End.dropLast (historyChartReadback h (suc n)))
    (trans (Tower.coherent h n) (sym (historyChartReadback h n)))

-- Literal counterexample: prefix restriction is not the cyclic ring
-- projection. Raw x=t^2, y=t in P_3 give xy=1, while truncating x gives zero.
x3 y3 : Vec ℚ 2
x3 = 0ℚ ∷ E.qOne ∷ []
y3 = E.qOne ∷ 0ℚ ∷ []

prefixIsNotCyclicRingProjection :
  End.dropLast (P.normalMul x3 y3) ≡
  P.normalMul (End.dropLast x3) (End.dropLast y3) → ⊥
prefixIsNotCyclicRingProjection ()

-- Original arbitrary-carrier symbolic layer: a trit address is not the
-- coefficient stream. Exact payload readback is inherited, not re-proved.
symbolicStreamReadback :
  (coding : Symbol.SymbolicCoding CoefficientStream) (f : CoefficientStream) →
  Symbol.decode (Symbol.encode coding f) ≡ f
symbolicStreamReadback = Symbol.decodeAfterEncode

-- Actual wave character on the original finite sum class. Field labels
-- low/mid/high mean 0/1/2 only in this arithmetic chart.
phaseLabel : Rel.T → Ph.TernaryPhase
phaseLabel Base.tri-low = Ph.phaseOne
phaseLabel Base.tri-mid = Ph.phaseOmega
phaseLabel Base.tri-high = Ph.phaseOmegaSquared

phase : Rel.T → E.Eisenstein
phase x = Ph.phaseAmplitude (phaseLabel x)

phaseAdd : ∀ x y → E.multiply (phase x) (phase y) ≡ phase (F3.triAdd x y)
phaseAdd Base.tri-low Base.tri-low = refl
phaseAdd Base.tri-low Base.tri-mid = refl
phaseAdd Base.tri-low Base.tri-high = refl
phaseAdd Base.tri-mid Base.tri-low = refl
phaseAdd Base.tri-mid Base.tri-mid = refl
phaseAdd Base.tri-mid Base.tri-high = refl
phaseAdd Base.tri-high Base.tri-low = refl
phaseAdd Base.tri-high Base.tri-mid = refl
phaseAdd Base.tri-high Base.tri-high = refl

phaseSeparates : ∀ x y → phase x ≡ phase y → x ≡ y
phaseSeparates Base.tri-low Base.tri-low _ = refl
phaseSeparates Base.tri-low Base.tri-mid ()
phaseSeparates Base.tri-low Base.tri-high ()
phaseSeparates Base.tri-mid Base.tri-low ()
phaseSeparates Base.tri-mid Base.tri-mid _ = refl
phaseSeparates Base.tri-mid Base.tri-high ()
phaseSeparates Base.tri-high Base.tri-low ()
phaseSeparates Base.tri-high Base.tri-mid ()
phaseSeparates Base.tri-high Base.tri-high _ = refl

waveProduct : ∀ {n} → Indexed.Address Rel.T n → E.Eisenstein
waveProduct [] = E.one
waveProduct (x ∷ xs) = E.multiply (phase x) (waveProduct xs)

sumWave : ∀ {n} (xs : Indexed.Address Rel.T n) →
  waveProduct xs ≡ phase (Rel.sumT xs)
sumWave [] = refl
sumWave (x ∷ xs) =
  trans (cong (E.multiply (phase x)) (sumWave xs)) (phaseAdd x (Rel.sumT xs))

-- The joint sum-class relation is exactly observable by the diagonal
-- character; the original fill/omit proof supplies equal proper shadows.
waveDeterminesSumClass : ∀ {n} (xs : Indexed.Address Rel.T n) s →
  waveProduct xs ≡ phase s → Rel.sumT xs ≡ s
waveDeterminesSumClass xs s eq =
  phaseSeparates (Rel.sumT xs) s (trans (sym (sumWave xs)) eq)

sumClassDeterminesWave : ∀ {n} (xs : Indexed.Address Rel.T n) s →
  Rel.sumT xs ≡ s → waveProduct xs ≡ phase s
sumClassDeterminesWave xs s eq = trans (sumWave xs) (cong phase eq)

fillWave : ∀ {n} (i : Fin.Fin (suc n)) s (xs : Vec Rel.T n) →
  waveProduct (Rel.fill i s xs) ≡ phase s
fillWave i s xs = sumClassDeterminesWave (Rel.fill i s xs) s (Rel.fillSum i s xs)

sameShadowDifferentWave : ∀ {n} (i : Fin.Fin (suc n)) (xs : Vec Rel.T n) →
  waveProduct (Rel.fill i Base.tri-low xs) ≡
  waveProduct (Rel.fill i Base.tri-mid xs) → ⊥
sameShadowDifferentWave i xs eq =
  lowNotMid (phaseSeparates Base.tri-low Base.tri-mid
    (trans (sym (fillWave i Base.tri-low xs))
      (trans eq (fillWave i Base.tri-mid xs))))
  where
  lowNotMid : Base.tri-low ≡ Base.tri-mid → ⊥
  lowNotMid ()

-- The Fourier coefficient support identity and divisibility-indexed
-- convolution pushforward are proved mathematically in the accompanying
-- note and independently tested; no new generic native DFT is declared.
