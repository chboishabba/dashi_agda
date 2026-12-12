module DASHI.Physics.Closure.SignedFourierHistoryReopeningExact where

-- Actual original R2P2 exact integer mode sum, periodic fold and
-- Galerkin consumer. Dependent residual has no artificial bit at zero.
-- This is an index-history codec, not a continuum NS amplitude estimate.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
import DASHI.Physics.Closure.R2P2ThreeModeBinaryTernaryNSAliasingCutExact as M
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.ObserverFactorizedRefinementExact as F

Residual : M.ThreeMode → Set
Residual M.modeMinus = Bool
Residual M.modeZero = ⊤
Residual M.modePlus = Bool

record Code : Set where
  constructor code
  field
    folded : M.ThreeMode
    escaped : Residual folded
open Code

encode : M.FiveMode → Code
encode M.wideMinusTwo = code M.modePlus true
encode M.wideMinusOne = code M.modeMinus false
encode M.wideZero = code M.modeZero tt
encode M.widePlusOne = code M.modePlus false
encode M.widePlusTwo = code M.modeMinus true

decode : Code → M.FiveMode
decode (code M.modePlus true) = M.wideMinusTwo
decode (code M.modeMinus false) = M.wideMinusOne
decode (code M.modeZero tt) = M.wideZero
decode (code M.modePlus false) = M.widePlusOne
decode (code M.modeMinus true) = M.widePlusTwo

decodeEncode : (m : M.FiveMode) → decode (encode m) ≡ m
decodeEncode M.wideMinusTwo = refl
decodeEncode M.wideMinusOne = refl
decodeEncode M.wideZero = refl
decodeEncode M.widePlusOne = refl
decodeEncode M.widePlusTwo = refl

encodeDecode : (c : Code) → encode (decode c) ≡ c
encodeDecode (code M.modePlus true) = refl
encodeDecode (code M.modeMinus false) = refl
encodeDecode (code M.modeZero tt) = refl
encodeDecode (code M.modePlus false) = refl
encodeDecode (code M.modeMinus true) = refl

foldCommutes : (m : M.FiveMode) → folded (encode m) ≡ M.periodicThreePointFold m
foldCommutes M.wideMinusTwo = refl
foldCommutes M.wideMinusOne = refl
foldCommutes M.wideZero = refl
foldCommutes M.widePlusOne = refl
foldCommutes M.widePlusTwo = refl

galerkin : Code → Maybe M.ThreeMode
galerkin c = M.exactRetainedModeProjection (decode c)

galerkinSound : (m : M.FiveMode) →
  galerkin (encode m) ≡ M.exactRetainedModeProjection m
galerkinSound m rewrite decodeEncode m = refl

galerkinFactors : C.FactorsThrough encode M.exactRetainedModeProjection
galerkinFactors = F.factorizedRefinement galerkin
  (λ { M.wideMinusTwo → refl ; M.wideMinusOne → refl ; M.wideZero → refl
     ; M.widePlusOne → refl ; M.widePlusTwo → refl })

aliasCannotSupplyGalerkin : C.FactorsThrough M.periodicThreePointFold M.exactRetainedModeProjection → ⊥
aliasCannotSupplyGalerkin =
  C.nonDescentWitnessBlocksFactorization
    (C.consumerNonDescentWitness M.widePlusTwo M.wideMinusOne refl (λ ()))

ModePair : Set
ModePair = M.ThreeMode × M.ThreeMode

exactHistory : List ModePair → List M.FiveMode
exactHistory [] = []
exactHistory ((a , b) ∷ xs) = M.exactQuadraticModeSum a b ∷ exactHistory xs

foldedHistory : List ModePair → List M.ThreeMode
foldedHistory [] = []
foldedHistory ((a , b) ∷ xs) = M.periodicQuadraticModeSum a b ∷ foldedHistory xs

encodeHistory : List M.FiveMode → List Code
encodeHistory [] = []
encodeHistory (x ∷ xs) = encode x ∷ encodeHistory xs

decodeHistory : List Code → List M.FiveMode
decodeHistory [] = []
decodeHistory (x ∷ xs) = decode x ∷ decodeHistory xs

decodeHistoryEncode : (xs : List M.FiveMode) →
  decodeHistory (encodeHistory xs) ≡ xs
decodeHistoryEncode [] = refl
decodeHistoryEncode (x ∷ xs)
  rewrite decodeEncode x | decodeHistoryEncode xs = refl

encodeHistoryDecode : (xs : List Code) →
  encodeHistory (decodeHistory xs) ≡ xs
encodeHistoryDecode [] = refl
encodeHistoryDecode (x ∷ xs)
  rewrite encodeDecode x | encodeHistoryDecode xs = refl

trace : List ModePair → List Code
trace xs = encodeHistory (exactHistory xs)

traceRetainsExactHistory : (xs : List ModePair) →
  decodeHistory (trace xs) ≡ exactHistory xs
traceRetainsExactHistory xs = decodeHistoryEncode (exactHistory xs)

forgetHistory : List Code → List M.ThreeMode
forgetHistory [] = []
forgetHistory (x ∷ xs) = folded x ∷ forgetHistory xs

traceProjectsOriginalFold : (xs : List ModePair) →
  forgetHistory (trace xs) ≡ foldedHistory xs
traceProjectsOriginalFold [] = refl
traceProjectsOriginalFold ((a , b) ∷ xs)
  rewrite foldCommutes (M.exactQuadraticModeSum a b)
        | traceProjectsOriginalFold xs = refl

galerkinHistory : List M.FiveMode → List (Maybe M.ThreeMode)
galerkinHistory [] = []
galerkinHistory (x ∷ xs) = M.exactRetainedModeProjection x ∷ galerkinHistory xs

historyConsumer : List ModePair → List (Maybe M.ThreeMode)
historyConsumer xs = galerkinHistory (exactHistory xs)

historyReconstruction : C.FactorsThrough trace historyConsumer
historyReconstruction = F.factorizedRefinement
  (λ xs → galerkinHistory (decodeHistory xs))
  (λ xs → sound xs)
  where
  sound : (xs : List ModePair) →
    historyConsumer xs ≡ galerkinHistory (decodeHistory (trace xs))
  sound xs rewrite traceRetainsExactHistory xs = refl

foldHistoryNotSufficient : C.FactorsThrough foldedHistory historyConsumer → ⊥
foldHistoryNotSufficient = C.nonDescentWitnessBlocksFactorization
  (C.consumerNonDescentWitness
    ((M.modePlus , M.modePlus) ∷ [])
    ((M.modeMinus , M.modeZero) ∷ [])
    refl (λ ()))
