module DASHI.Cognition.PNF.X369TernarySupportOrientationConsumerExact where

-- Reuse original SSP/C2/C3 and support-sign BIDI, not a new binary
-- ontology. Original zeta square is a finite-stage consumer contract.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Codec.BalancedTritBitFibre as B
import DASHI.ComputerScience.BalancedTernaryC2C3DihedralCodecBridgeExact as D
import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Z
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Moonshine.C3CyclotomicAmplitudeAlgebraExact as Cy
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_)

support : S.SSPTrit → Bool
support t = B.supportBit (D.binaryPresentation t)

-- Actual source BIDI; no fabricated sign at zero.
reopen = D.binaryDecode
encode = D.binaryPresentation
reopenEncode = D.binaryDecodeEncode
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
  proof S.sspZero = refl
  proof S.sspPosOne = sym Cy.traceZetaIsMinusOne

phaseConjugation : ∀ t → phaseLabel (D.antipode t) ≡ Cy.conjugate (phaseLabel t)
phaseConjugation S.sspNegOne = sym Cy.conjugateZetaSquaredIsZeta
phaseConjugation S.sspZero = refl
phaseConjugation S.sspPosOne = sym Cy.conjugateZetaIsZetaSquared
