module DASHI.Combinatorics.Sona369CoalitionAccessWeldExact where

open import DASHI.Core.Prelude
import DASHI.Combinatorics.Sona369RabbitNarrativeExact as R
import DASHI.Combinatorics.Sona369AccessCircuitInverseExact as Inv
import DASHI.Governance.KnowledgeProcessingSovereignCaptureExact as A
import DASHI.Governance.KnowledgeCaptureSecondThirdOrder20261101Exact as C

-- Synthetic DASHI application of the existing Sona chart to the EXISTING
-- coalition controller fixture. B,C,D,E label cloud1, cloud2, local, peer.
-- An open face is an additional availability gate, not authorization,
-- historical evidence, proof of real independence, or cultural meaning.
routeOpen : R.Sites → A.DemoRoute → Bool
routeOpen s A.cloudOne = R.opens (R.b s)
routeOpen s A.cloudTwo = R.opens (R.c s)
routeOpen s A.privateLocal = R.opens (R.d s)
routeOpen s A.federatedPeer = R.opens (R.e s)

OpenEscape : R.Sites → C.ControllerCoalition → Set
OpenEscape s g =
  Σ (C.CoalitionIndependentRoute g) (λ w → routeOpen s (C.route w) ≡ true)

peerNecessary : ∀ {s} → OpenEscape s C.sharedAndLocal → R.opens (R.e s) ≡ true
peerNecessary (C.coalitionIndependentRoute A.cloudOne f no , h) =
  ⊥-elim (no C.sharedLocalCloudOne)
peerNecessary (C.coalitionIndependentRoute A.cloudTwo f no , h) =
  ⊥-elim (no C.sharedLocalCloudTwo)
peerNecessary (C.coalitionIndependentRoute A.privateLocal f no , h) =
  ⊥-elim (no C.sharedLocalLocal)
peerNecessary (C.coalitionIndependentRoute A.federatedPeer f no , h) = h

localNecessary : ∀ {s} → OpenEscape s C.sharedAndPeer → R.opens (R.d s) ≡ true
localNecessary (C.coalitionIndependentRoute A.cloudOne f no , h) =
  ⊥-elim (no C.sharedPeerCloudOne)
localNecessary (C.coalitionIndependentRoute A.cloudTwo f no , h) =
  ⊥-elim (no C.sharedPeerCloudTwo)
localNecessary (C.coalitionIndependentRoute A.privateLocal f no , h) = h
localNecessary (C.coalitionIndependentRoute A.federatedPeer f no , h) =
  ⊥-elim (no C.sharedPeerPeer)

cloudNecessary : ∀ {s} → OpenEscape s C.localAndPeer →
  (R.opens (R.b s) ≡ true) ⊎ (R.opens (R.c s) ≡ true)
cloudNecessary (C.coalitionIndependentRoute A.cloudOne f no , h) = inj₁ h
cloudNecessary (C.coalitionIndependentRoute A.cloudTwo f no , h) = inj₂ h
cloudNecessary (C.coalitionIndependentRoute A.privateLocal f no , h) =
  ⊥-elim (no C.localPeerLocal)
cloudNecessary (C.coalitionIndependentRoute A.federatedPeer f no , h) =
  ⊥-elim (no C.localPeerPeer)

cloudTwoEscape : C.CoalitionIndependentRoute C.localAndPeer
cloudTwoEscape =
  C.coalitionIndependentRoute A.cloudTwo A.cloudTwoRuns (λ ())

PairCoverage : R.Sites → Set
PairCoverage s = OpenEscape s C.sharedAndLocal ×
  (OpenEscape s C.sharedAndPeer × OpenEscape s C.localAndPeer)

PairRequirements : R.Sites → Set
PairRequirements s = (R.opens (R.e s) ≡ true) ×
  ((R.opens (R.d s) ≡ true) ×
   ((R.opens (R.b s) ≡ true) ⊎ (R.opens (R.c s) ≡ true)))

coverageToRequirements : ∀ {s} → PairCoverage s → PairRequirements s
coverageToRequirements (p , (l , c)) =
  peerNecessary p , (localNecessary l , cloudNecessary c)

requirementsToCoverage : ∀ {s} → PairRequirements s → PairCoverage s
requirementsToCoverage (p , (l , inj₁ c)) =
  (C.sharedLocalStillHasPeer , p) ,
    ((C.sharedPeerStillHasLocal , l) , (C.localPeerStillHasCloud , c))
requirementsToCoverage (p , (l , inj₂ c)) =
  (C.sharedLocalStillHasPeer , p) ,
    ((C.sharedPeerStillHasLocal , l) , (cloudTwoEscape , c))

-- Actual reverse synthesis: three open positions suffice and each of the
-- three requirements above is necessary. The two cloud routes share a
-- control class; their duplication does not replace local or peer access.
minimalPairChart : R.Sites
minimalPairChart = Inv.monolinear (R.accessVector true false true true)

minimalPairCoverage : PairCoverage minimalPairChart
minimalPairCoverage = requirementsToCoverage (refl , (refl , inj₁ refl))

minimalPairOneCircuit : R.strandCount minimalPairChart ≡ 1
minimalPairOneCircuit = refl

sameCircuitAsPrecursor : R.strandCount minimalPairChart ≡ R.strandCount R.precursor
sameCircuitAsPrecursor = refl

precursorNotCovered : PairCoverage R.precursor → ⊥
precursorNotCovered p with proj₁ (coverageToRequirements p)
... | ()

-- Even universal geometrical accessibility cannot defeat a coalition that
-- controls every route. This is the original owner's obstruction, applied
-- after the access refinement rather than replaced by a new control model.
fullCoalitionBlocksAnyGeometry : (s : R.Sites) → OpenEscape s C.allThree → ⊥
fullCoalitionBlocksAnyGeometry s (w , h) = C.allThreeCoalitionCanBlockEveryOption w
