module DASHI.Mathematics.CrossPollination.PleccativeInvariantCharacterTransportExact where

-- Original integral metric, normalizer and Fourier conductor owners.
-- Keep selected blockwise trace, invariant alternating pairing and
-- contragredient Fourier phase as different consumers of one receipt.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (ℤ; +_; _+_; _*_; _-_)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Cognition.Teleodynamics.T5E8DirectionalLatticeExact as E
import DASHI.Cognition.Teleodynamics.T5E8RamifiedHistoryExact as H
import DASHI.Cognition.Teleodynamics.T5E8NormalizerHistoryExact as N
import DASHI.Cognition.Teleodynamics.T5E8NormalizerCharacterExact as C
import DASHI.Cognition.Teleodynamics.T5E8RamifiedCharacterExact as F
import DASHI.Mathematics.CrossPollination.PleccativeE8NormalizerWordExact as A
import DASHI.Mathematics.CrossPollination.PleccativeFourBlockReceiverExact as R
import DASHI.Mathematics.CrossPollination.PleccativeRamifiedDivisionExact as D

metricBoth : ∀ a x y → C.metric (N.act a x) (N.act a y) ≡ C.metric x y
metricBoth a x y =
  trans (C.metricPull a (N.act a x) y)
    (cong (λ u → C.metric u y) (N.actInverse a x))

omega : H.Lattice → H.Lattice → ℤ
omega x y = C.metric (E.phaseZ x) y - C.metric (E.phaseZ (E.phaseZ x)) y

normalizerFirst : ∀ a x y →
  C.metric (A.phaseChoice a (N.act a x)) (N.act a y) ≡ C.metric (E.phaseZ x) y
normalizerFirst a x y =
  trans (cong (λ u → C.metric u (N.act a y)) (sym (A.phaseCovariance a x)))
    (metricBoth a (E.phaseZ x) y)

normalizerSecond : ∀ a x y →
  C.metric (A.phaseChoice a (A.phaseChoice a (N.act a x))) (N.act a y) ≡
  C.metric (E.phaseZ (E.phaseZ x)) y
normalizerSecond a x y =
  trans (cong (λ u → C.metric u (N.act a y)) (sym (A.phaseSecond a x)))
    (metricBoth a (E.phaseZ (E.phaseZ x)) y)

-- Reverse the difference for the two anti-Eisenstein actors.  This
-- presentation avoids assuming the sign convention of a different J.
orientedOmega : N.Actor → H.Lattice → H.Lattice → ℤ
orientedOmega N.centralA x y = omega x y
orientedOmega N.centralB x y = omega x y
orientedOmega N.inverseA x y = omega x y
orientedOmega N.inverseB x y = omega x y
orientedOmega N.normalizer x y = C.metric (E.phaseZ (E.phaseZ x)) y - C.metric (E.phaseZ x) y
orientedOmega N.inverseN x y = C.metric (E.phaseZ (E.phaseZ x)) y - C.metric (E.phaseZ x) y

omegaCovariance : ∀ a x y → omega (N.act a x) (N.act a y) ≡ orientedOmega a x y
omegaCovariance N.centralA x y =
  cong₂ _-_ (normalizerFirst N.centralA x y) (normalizerSecond N.centralA x y)
omegaCovariance N.centralB x y =
  cong₂ _-_ (normalizerFirst N.centralB x y) (normalizerSecond N.centralB x y)
omegaCovariance N.inverseA x y =
  cong₂ _-_ (normalizerFirst N.inverseA x y) (normalizerSecond N.inverseA x y)
omegaCovariance N.inverseB x y =
  cong₂ _-_ (normalizerFirst N.inverseB x y) (normalizerSecond N.inverseB x y)
omegaCovariance N.normalizer x y =
  cong₂ _-_
    (trans (cong (λ u → C.metric u (N.act N.normalizer y))
      (sym (A.phaseFourth (N.act N.normalizer x)))) (normalizerSecond N.normalizer x y))
    (normalizerFirst N.normalizer x y)
omegaCovariance N.inverseN x y =
  cong₂ _-_
    (trans (cong (λ u → C.metric u (N.act N.inverseN y))
      (sym (A.phaseFourth (N.act N.inverseN x)))) (normalizerSecond N.inverseN x y))
    (normalizerFirst N.inverseN x y)

-- An actual consumer of the executed endpoint of the original word.
-- Push a source row to the target by inverse pullback, not by the
-- same pullback used to interpret a target row at the source.
pushRows : N.Actor → C.Rows → C.Rows
pushRows a p = C.pullRows (N.inverse a) p

phasePush : ∀ a p x → F.phase (pushRows a p) (N.act a x) ≡ F.phase p x
phasePush N.centralA p x =
  trans (C.phasePull N.centralA (pushRows N.centralA p) x)
    (cong (λ r → F.phase r x) (C.pullInverse (N.inverse N.centralA) p))
phasePush N.centralB p x =
  trans (C.phasePull N.centralB (pushRows N.centralB p) x)
    (cong (λ r → F.phase r x) (C.pullInverse (N.inverse N.centralB) p))
phasePush N.normalizer p x =
  trans (C.phasePull N.normalizer (pushRows N.normalizer p) x)
    (cong (λ r → F.phase r x) (C.pullInverse (N.inverse N.normalizer) p))
phasePush N.inverseA p x =
  trans (C.phasePull N.inverseA (pushRows N.inverseA p) x)
    (cong (λ r → F.phase r x) (C.pullInverse (N.inverse N.inverseA) p))
phasePush N.inverseB p x =
  trans (C.phasePull N.inverseB (pushRows N.inverseB p) x)
    (cong (λ r → F.phase r x) (C.pullInverse (N.inverse N.inverseB) p))
phasePush N.inverseN p x =
  trans (C.phasePull N.inverseN (pushRows N.inverseN p) x)
    (cong (λ r → F.phase r x) (C.pullInverse (N.inverse N.inverseN) p))

endpointPhase : ∀ {n} → C.Rows → R.Source n → ℤ
endpointPhase p s = F.phase p (H.encode4 (R.endpoint s))

endpointPhaseTransport : ∀ {n} a p (s : R.Source n) tags →
  endpointPhase (pushRows a p) (A.transport a s tags) ≡ endpointPhase p s
endpointPhaseTransport a p s tags =
  trans (cong (F.phase (pushRows a p)) (A.transportEndpoint a s tags))
    (phasePush a p (H.encode4 (R.endpoint s)))

endpointPhaseDepth : ∀ {n} m p (s : R.Source n) →
  endpointPhase p (R.atDepth m s) ≡ endpointPhase p s
endpointPhaseDepth m p s =
  trans (cong (λ h → F.phase p (H.encode4 h)) (R.endpointDepth m s))
    (cong (F.phase p) (H.encodeDecode4 m (H.encode4 (R.endpoint s))))

pushConductor : ∀ a m n p → F.Conductor m n p → F.Conductor m n (pushRows a p)
pushConductor a = C.pullConductor (N.inverse a)

-- Congruence at an admitted finite observation, not exact equality
-- of integral endpoints after forgetting the tail.
endpointPhaseFactors : ∀ {n k} m d p (s : R.Source n) (t : R.Source k) →
  F.Conductor m d p →
  H.digits4 d (H.encode4 (R.endpoint s)) ≡ H.digits4 d (H.encode4 (R.endpoint t)) →
  Σ ℤ (λ j → endpointPhase p t ≡ endpointPhase p s + m * j)
endpointPhaseFactors m d p s t c eq =
  F.phaseFactors m d p c (H.encode4 (R.endpoint s)) (H.encode4 (R.endpoint t)) eq

-- Selected traceVector remains in R.  Equality of endpoint phases
-- does not assert equality of an ordered central interaction or path.


-- Actual ordered pair-area of the same operand directional path.
-- No endpoint-only reduction, and no arbitrary division of omega by 3.
offset : H.Lattice → D.Direction → H.Lattice
offset v D.expand = v
offset v D.divide = E.phaseZ v
offset v D.divideAgain = E.phaseZ (E.phaseZ v)

offsetCovariance : ∀ a v d →
  N.act a (offset v d) ≡ offset (N.act a v) (A.transportDirection a d)
offsetCovariance a v D.expand = refl
offsetCovariance N.centralA v D.divide = A.phaseCovariance N.centralA v
offsetCovariance N.centralA v D.divideAgain = A.phaseSecond N.centralA v
offsetCovariance N.centralB v D.divide = A.phaseCovariance N.centralB v
offsetCovariance N.centralB v D.divideAgain = A.phaseSecond N.centralB v
offsetCovariance N.normalizer v D.divide = A.phaseCovariance N.normalizer v
offsetCovariance N.normalizer v D.divideAgain = trans (A.phaseSecond N.normalizer v) (A.phaseFourth (N.act N.normalizer v))
offsetCovariance N.inverseA v D.divide = A.phaseCovariance N.inverseA v
offsetCovariance N.inverseA v D.divideAgain = A.phaseSecond N.inverseA v
offsetCovariance N.inverseB v D.divide = A.phaseCovariance N.inverseB v
offsetCovariance N.inverseB v D.divideAgain = A.phaseSecond N.inverseB v
offsetCovariance N.inverseN v D.divide = A.phaseCovariance N.inverseN v
offsetCovariance N.inverseN v D.divideAgain = trans (A.phaseSecond N.inverseN v) (A.phaseFourth (N.act N.inverseN v))

pairArea : (H.Lattice → H.Lattice → ℤ) → H.Lattice → H.Lattice → List D.Direction → ℤ
pairArea f v x [] = + 0
pairArea f v x (d ∷ ds) = f x (offset v d) + pairArea f v x ds

wordArea : (H.Lattice → H.Lattice → ℤ) → H.Lattice → List D.Direction → ℤ
wordArea f v [] = + 0
wordArea f v (d ∷ ds) = pairArea f v (offset v d) ds + wordArea f v ds

pairAreaTransport : ∀ a v x w →
  pairArea omega (N.act a v) (N.act a x) (A.transportWord a w) ≡
  pairArea (orientedOmega a) v x w
pairAreaTransport a v x [] = refl
pairAreaTransport a v x (d ∷ ds) = cong₂ _+_
  (trans (cong (omega (N.act a x)) (sym (offsetCovariance a v d)))
    (omegaCovariance a x (offset v d)))
  (pairAreaTransport a v x ds)

wordAreaTransport : ∀ a v w →
  wordArea omega (N.act a v) (A.transportWord a w) ≡
  wordArea (orientedOmega a) v w
wordAreaTransport a v [] = refl
wordAreaTransport a v (d ∷ ds) = cong₂ _+_
  (trans (cong (λ x → pairArea omega (N.act a v) x (A.transportWord a ds))
    (sym (offsetCovariance a v d))) (pairAreaTransport a v (offset v d) ds))
  (wordAreaTransport a v ds)

sourceArea : ∀ {n} → R.Source n → ℤ
sourceArea s = wordArea omega (R.displacement s) (R.word s)

sourceAreaTransport : ∀ {n} a (s : R.Source n) tags →
  sourceArea (A.transport a s tags) ≡ wordArea (orientedOmega a) (R.displacement s) (R.word s)
sourceAreaTransport a s tags = wordAreaTransport a (R.displacement s) (R.word s)

sourceAreaDepth : ∀ {n} m (s : R.Source n) →
  sourceArea (R.atDepth m s) ≡ sourceArea s
sourceAreaDepth m (R.source h v c tags w) = refl
