module DASHI.Cognition.PNF.X369TernarySupportOrientationConsumerExact where

-- Reuse original SSP/C2/C3 and support-sign BIDI, not a new binary
-- ontology. Original zeta square is a finite-stage consumer contract.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Codec.BalancedTritBitFibre as B
import DASHI.ComputerScience.BalancedTernaryC2C3DihedralCodecBridgeExact as D
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Z
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as Cy
import DASHI.Cognition.PNF.X369InputIndexedFutureConsumerExact as Future
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)

support : S.SSPTrit → Bool
support t = B.supportBit (D.binaryPresentation t)

-- Actual source BIDI; no fabricated sign at zero.
reopen : B.TritFibre → S.SSPTrit
reopen = D.binaryDecode
encode : S.SSPTrit → B.TritFibre
encode = D.binaryPresentation
reopenEncode : ∀ t → reopen (encode t) ≡ t
reopenEncode = D.binaryDecodeEncode
encodeReopen : ∀ f → encode (reopen f) ≡ f
encodeReopen = D.binaryEncodeDecode

supportSquare : Z.StageCommutingSquare S.SSPTrit Bool B.TritFibre Bool
supportSquare = record
  { toCoarse = support
  ; toFine = encode
  ; observeCoarse = λ b → b
  ; observeFine = B.supportBit
  ; commute = λ t → refl
  }

antipodeSquare : Z.StageCommutingSquare S.SSPTrit S.SSPTrit B.TritFibre B.TritFibre
antipodeSquare = record
  { toCoarse = D.antipode
  ; toFine = encode
  ; observeCoarse = encode
  ; observeFine = B.invertFibre
  ; commute = D.binaryPresentationIntertwinesAntipode
  }

-- Transport the actual C3 successor through the full fibre.
cycleFibre : B.TritFibre → B.TritFibre
cycleFibre f = encode (D.cycle (reopen f))

cycleSquare : Z.StageCommutingSquare S.SSPTrit S.SSPTrit B.TritFibre B.TritFibre
cycleSquare = record
  { toCoarse = D.cycle
  ; toFine = encode
  ; observeCoarse = encode
  ; observeFine = cycleFibre
  ; commute = λ t → cong (λ u → encode (D.cycle u)) (sym (reopenEncode t))
  }

orientationCollision : C.ConsumerNonDescentWitness support (λ t → t)
orientationCollision = C.consumerNonDescentWitness S.sspNegOne S.sspPosOne refl (λ ())

orientationCannotDescend : C.FactorsThrough support (λ t → t) → ⊥
orientationCannotDescend = C.nonDescentWitnessBlocksFactorization orientationCollision

-- Same current binary observation, DIFFERENT next binary observation.
cycleSupportCollision : C.ConsumerNonDescentWitness support (λ t → support (D.cycle t))
cycleSupportCollision = C.consumerNonDescentWitness S.sspNegOne S.sspPosOne refl (λ ())

noBinaryCycle : C.FactorsThrough support (λ t → support (D.cycle t)) → ⊥
noBinaryCycle = C.nonDescentWitnessBlocksFactorization cycleSupportCollision

-- C2 is different: the support consumer is invariant.
antipodeSupport = D.binarySupportForgetsOnlyOrientation

-- Full fibre sufficient for every consumer of the original trit.
fullFibreConsumer : ∀ {Y : Set} (c : S.SSPTrit → Y) → C.FactorsThrough encode c
fullFibreConsumer c = F.factorizedRefinement (λ f → c (reopen f))
  (λ t → cong c (sym (reopenEncode t)))

-- A dependent address extends by one original signed coordinate;
-- all existing payload/indices retained, never identified with a bit.
extendAddress : ∀ {K : Set} → K × S.SSPTrit → K × B.TritFibre
extendAddress (k , t) = k , encode t

reopenAddress : ∀ {K : Set} → K × B.TritFibre → K × S.SSPTrit
reopenAddress (k , f) = k , reopen f

addressRoundtrip : ∀ {K : Set} (x : K × S.SSPTrit) →
  reopenAddress (extendAddress x) ≡ x
addressRoundtrip (k , t) = cong (λ u → k , u) (reopenEncode t)

addressInverse : ∀ {K : Set} (x : K × B.TritFibre) →
  extendAddress (reopenAddress x) ≡ x
addressInverse (k , f) = cong (λ u → k , u) (encodeReopen f)


-- Label the signed nonzero fibre by the two conjugate characters.
-- This is a LABEL chart, not a scalar multiplication isomorphism
-- or the C3 phase group (which contains unity, not scalar zero).
phaseLabel : S.SSPTrit → Cy.Cyclotomic3
phaseLabel S.sspNegOne = Cy.zetaSquared
phaseLabel S.sspZero = Cy.zero
phaseLabel S.sspPosOne = Cy.zeta

traceReadout : Bool → ℚ
traceReadout false = 0ℚ
traceReadout true = - 1ℚ

phaseTraceSquare : Z.StageCommutingSquare S.SSPTrit Bool Cy.Cyclotomic3 ℚ
phaseTraceSquare = record
  { toCoarse = support
  ; toFine = phaseLabel
  ; observeCoarse = traceReadout
  ; observeFine = Cy.trace
  ; commute = proof
  }
  where
  proof : ∀ t → traceReadout (support t) ≡ Cy.trace (phaseLabel t)
  proof S.sspNegOne = sym Cy.traceZetaSquaredIsMinusOne
  proof S.sspZero = sym (trans (Cy.traceEmbeddedRational 0ℚ) refl)
  proof S.sspPosOne = sym Cy.traceZetaIsMinusOne

phaseConjugation : ∀ t → phaseLabel (D.antipode t) ≡ Cy.conjugate (phaseLabel t)
phaseConjugation S.sspNegOne = sym Cy.conjugateZetaSquaredIsZeta
phaseConjugation S.sspZero = sym (Cy.conjugateEmbeddedRational 0ℚ)
phaseConjugation S.sspPosOne = sym Cy.conjugateZetaIsZetaSquared


-- Instantiate the existing ALL-FUTURE-WORD theorem on the actual
-- two original actions, rather than stop at a static roundtrip.
data Action : Set where reflect advance : Action

step : Action → S.SSPTrit → S.SSPTrit
step reflect = D.antipode
step advance = D.cycle

readSupport : Action → S.SSPTrit → Bool
readSupport _ = support

encodeInjective : ∀ x y → encode x ≡ encode y → x ≡ y
encodeInjective x y same =
  trans (sym (reopenEncode x)) (trans (cong reopen same) (reopenEncode y))

fullFuture : ∀ word x y → encode x ≡ encode y →
  Future.trace step readSupport word x ≡ Future.trace step readSupport word y
fullFuture = Future.inputIndexedTraceDescent step readSupport encode
  (λ u x y same → cong (readSupport u) (encodeInjective x y same))
  (λ u x y same → cong (λ t → encode (step u t)) (encodeInjective x y same))

-- Observe before step: first support agrees; after one advance it differs.
twoReadSeparator :
  Future.trace step readSupport (advance ∷ advance ∷ []) S.sspNegOne ≡
  Future.trace step readSupport (advance ∷ advance ∷ []) S.sspPosOne → ⊥
twoReadSeparator ()

noSupportFuture :
  ((x y : S.SSPTrit) → support x ≡ support y →
    Future.TraceEquivalent step readSupport x y) → ⊥
noSupportFuture = Future.futureSeparationRefutesCodec step readSupport support
  S.sspNegOne S.sspPosOne refl (advance ∷ advance ∷ []) twoReadSeparator

-- Arbitrary depth word codec, composed from the original local fibre.
encodeWord : List S.SSPTrit → List B.TritFibre
encodeWord [] = []
encodeWord (t ∷ ts) = encode t ∷ encodeWord ts

reopenWord : List B.TritFibre → List S.SSPTrit
reopenWord [] = []
reopenWord (f ∷ fs) = reopen f ∷ reopenWord fs

wordRoundtrip : ∀ ts → reopenWord (encodeWord ts) ≡ ts
wordRoundtrip [] = refl
wordRoundtrip (t ∷ ts) rewrite reopenEncode t | wordRoundtrip ts = refl

wordInverse : ∀ fs → encodeWord (reopenWord fs) ≡ fs
wordInverse [] = refl
wordInverse (f ∷ fs) rewrite encodeReopen f | wordInverse fs = refl


-- Reverse solve: under the ORIGINAL C3 transition, one additional
-- binary observation separates the two orientations. The 00 pair is
-- impossible; no guessed ternary state is assigned to it.
twoReads : S.SSPTrit → Bool × Bool
twoReads t = support t , support (D.cycle t)

decodeReads : Bool × Bool → Maybe S.SSPTrit
decodeReads (false , false) = nothing
decodeReads (false , true) = just S.sspZero
decodeReads (true , false) = just S.sspNegOne
decodeReads (true , true) = just S.sspPosOne

twoReadReopen : ∀ t → decodeReads (twoReads t) ≡ just t
twoReadReopen S.sspNegOne = refl
twoReadReopen S.sspZero = refl
twoReadReopen S.sspPosOne = refl

justInjective : ∀ {x y : S.SSPTrit} → just x ≡ just y → x ≡ y
justInjective refl = refl

twoReadsSufficient : ∀ x y → twoReads x ≡ twoReads y → x ≡ y
twoReadsSufficient x y same = justInjective
  (trans (sym (twoReadReopen x)) (trans (cong decodeReads same) (twoReadReopen y)))

-- Sign endpoint chart vs binary support chart: ALL corner words
-- have the same support at a fixed depth. The 2^depth support
-- masks and 2^depth corner orientations are NOT the same chart.
cornerTrit : B.Sign → S.SSPTrit
cornerTrit B.negativeSign = S.sspNegOne
cornerTrit B.positiveSign = S.sspPosOne

cornerSupport : ∀ s → support (cornerTrit s) ≡ true
cornerSupport B.negativeSign = refl
cornerSupport B.positiveSign = refl

cornerWord : List B.Sign → List S.SSPTrit
cornerWord [] = []
cornerWord (s ∷ ss) = cornerTrit s ∷ cornerWord ss

wordSupport : List S.SSPTrit → List Bool
wordSupport [] = []
wordSupport (t ∷ ts) = support t ∷ wordSupport ts

allOccupied : List B.Sign → List Bool
allOccupied [] = []
allOccupied (_ ∷ ss) = true ∷ allOccupied ss

cornerWordSupport : ∀ ss → wordSupport (cornerWord ss) ≡ allOccupied ss
cornerWordSupport [] = refl
cornerWordSupport (s ∷ ss) rewrite cornerSupport s | cornerWordSupport ss = refl
