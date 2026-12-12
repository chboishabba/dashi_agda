module DASHI.Mathematics.CrossPollination.PleccativeHopfDiagonalExact where

-- Classical Eisenstein field inside rational Hamilton quaternions.
-- Reuse original pleccative observation, existing C3 spin rotor and
-- quaternionic Hopf relative completion. JMD/DASHI carrier weld.
-- Source-written; no new axioms, no smooth bundle assertion.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; _*_; _/_)
open import Data.Integer.Base using (+_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Rational.Tactic.RingSolver as R
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as P
import DASHI.Physics.YangMills.BalabanP33RationalQuaternionWilsonSecondVariationExact as Q
import DASHI.Mathematics.Algebra.CayleyDicksonRationalComplexQuaternionExact as CD
import DASHI.Mathematics.Topology.QuaternionHopfRadiusExact as H
import DASHI.Mathematics.Topology.QuaternionHopfRelativeCompletionExact as J
import DASHI.Foundations.PolynomialMonodromyTernaryQuaternionBridgeExact as Spin
import DASHI.Core.CoarseFineRelativeFibreExact as F

half : ℚ
half = + 1 / 2

embed : E.Eisenstein → Q.RationalQuaternion
embed (E.eisenstein a b) =
  Q.quat (a - half * b) (half * b) (half * b) (half * b)

read : Q.RationalQuaternion → E.Eisenstein
read q = E.eisenstein (Q.q0 q + Q.q1 q) (Q.q1 q + Q.q1 q)

readEmbed : ∀ z → read (embed z) ≡ z
readEmbed (E.eisenstein a b) = D.ext (R.solve-∀ a b) (R.solve-∀ a b)

embedInjective : ∀ x y → embed x ≡ embed y → x ≡ y
embedInjective x y e =
  trans (sym (readEmbed x)) (trans (cong read e) (readEmbed y))

embedAdd : ∀ x y → embed (E.add x y) ≡ Q._+q_ (embed x) (embed y)
embedAdd (E.eisenstein a b) (E.eisenstein c d) = Q.quaternionExt
  (R.solve-∀ a b c d) (R.solve-∀ a b c d)
  (R.solve-∀ a b c d) (R.solve-∀ a b c d)

embedMultiply : ∀ x y → embed (E.multiply x y) ≡ Q._*q_ (embed x) (embed y)
embedMultiply (E.eisenstein a b) (E.eisenstein c d) = Q.quaternionExt
  (R.solve-∀ a b c d) (R.solve-∀ a b c d)
  (R.solve-∀ a b c d) (R.solve-∀ a b c d)

embedConjugate : ∀ x → embed (E.conjugate x) ≡ CD.quaternionConjugate (embed x)
embedConjugate (E.eisenstein a b) = Q.quaternionExt
  (R.solve-∀ a b) (R.solve-∀ a b) (R.solve-∀ a b) (R.solve-∀ a b)

embedNorm : ∀ x → CD.quaternionNormSq (embed x) ≡ E.norm x
embedNorm (E.eisenstein a b) = R.solve-∀ a b

omegaIsSpinSquare : embed E.omega ≡ Spin.spinSquare
omegaIsSpinSquare = refl

oppositeOmegaSquaredIsSpin : embed (P.anti E.omegaSquared) ≡ Spin.spinThirdTurn
oppositeOmegaSquaredIsSpin = refl

relative : E.Eisenstein → E.Eisenstein → E.Eisenstein → E.Eisenstein → E.Eisenstein
relative a b c d = E.add (E.multiply (E.conjugate a) c) (E.multiply (E.conjugate b) d)

embedRelative : ∀ a b c d →
  embed (relative a b c d) ≡ J.relative (embed a) (embed b) (embed c) (embed d)
embedRelative a b c d =
  trans (embedAdd (E.multiply (E.conjugate a) c) (E.multiply (E.conjugate b) d))
    (cong₂ Q._+q_
      (trans (embedMultiply (E.conjugate a) c)
        (cong (λ q → Q._*q_ q (embed c)) (embedConjugate a)))
      (trans (embedMultiply (E.conjugate b) d)
        (cong (λ q → Q._*q_ q (embed d)) (embedConjugate b))))

normalization : ∀ a b → E.norm a + E.norm b ≡ 1ℚ →
  CD.quaternionNormSq (embed a) + CD.quaternionNormSq (embed b) ≡ 1ℚ
normalization a b e = trans (cong₂ _+_ (embedNorm a) (embedNorm b)) e

record SameBase (a b c d : E.Eisenstein) : Set where
  field
    sourceUnit : E.norm a + E.norm b ≡ 1ℚ
    targetUnit : E.norm c + E.norm d ≡ 1ℚ
    sameHeight : H.hopfScalar (embed a) (embed b) ≡ H.hopfScalar (embed c) (embed d)
    sameCross : H.hopfQuaternion (embed a) (embed b) ≡ H.hopfQuaternion (embed c) (embed d)
open SameBase

gram : ∀ a b c d → SameBase a b c d → J.GramEqual (embed a) (embed b) (embed c) (embed d)
gram a b c d e = J.fromHopf (embed a) (embed b) (embed c) (embed d)
  (normalization a b (sourceUnit e)) (normalization c d (targetUnit e))
  (sameHeight e) (sameCross e)

relativeUnit : ∀ a b c d → SameBase a b c d → E.norm (relative a b c d) ≡ 1ℚ
relativeUnit a b c d e =
  trans (sym (embedNorm (relative a b c d)))
    (trans (cong CD.quaternionNormSq (embedRelative a b c d))
      (J.relativeUnit (embed a) (embed b) (embed c) (embed d)
        (normalization a b (sourceUnit e)) (normalization c d (targetUnit e))
        (gram a b c d e)))

relativeFirst : ∀ a b c d → SameBase a b c d →
  E.multiply a (relative a b c d) ≡ c
relativeFirst a b c d e = embedInjective _ _
  (trans (embedMultiply a (relative a b c d))
    (trans (cong (Q._*q_ (embed a)) (embedRelative a b c d))
      (J.reopenFirst (embed a) (embed b) (embed c) (embed d)
        (gram a b c d e) (normalization c d (targetUnit e)))))

relativeSecond : ∀ a b c d → SameBase a b c d →
  E.multiply b (relative a b c d) ≡ d
relativeSecond a b c d e = embedInjective _ _
  (trans (embedMultiply b (relative a b c d))
    (trans (cong (Q._*q_ (embed b)) (embedRelative a b c d))
      (J.reopenSecond (embed a) (embed b) (embed c) (embed d)
        (gram a b c d e) (normalization c d (targetUnit e)))))

Probes : Set
Probes = E.Eisenstein × E.Eisenstein

probe : E.Eisenstein → Probes
probe z = D.coarse z , D.coarse (P.anti z)

decode : Probes → E.Eisenstein
decode (x , y) = D.sub x y

decodeProbe : ∀ z → decode (probe z) ≡ z
decodeProbe = P.antipodalExact

-- Actual base equality plus the original opposed observation reopens
-- the spinor, without selecting a nonzero component or a square root.
reopen : E.Eisenstein → E.Eisenstein → Probes → E.Eisenstein × E.Eisenstein
reopen a b p = E.multiply a (decode p) , E.multiply b (decode p)

reopenExact : ∀ a b c d → SameBase a b c d →
  reopen a b (probe (relative a b c d)) ≡ (c , d)
reopenExact a b c d e =
  cong₂ _,_
    (trans (cong (E.multiply a) (decodeProbe (relative a b c d))) (relativeFirst a b c d e))
    (trans (cong (E.multiply b) (decodeProbe (relative a b c d))) (relativeSecond a b c d e))

-- The same normalized relative phase can be distinct despite identical
-- norm and one pleccative observation. A full C3 cycle only relabels it.
zeroCollision : D.coarse (P.anti E.one) ≡ D.coarse (P.anti E.omega)
zeroCollision = refl

unitCollisionNorm : E.norm (P.anti E.one) ≡ E.norm (P.anti E.omega)
unitCollisionNorm = refl

unitCollisionDistinct : P.anti E.one ≡ P.anti E.omega → ⊥
unitCollisionDistinct ()

-- The original finite antipodal-five theorem extends to the whole
-- rational phase plane. Unordering the two observations loses exactly
-- the central sign, not the continuous Hopf fibre.
antiTwice : ∀ x → P.anti (P.anti x) ≡ x
antiTwice (E.eisenstein a b) = D.ext (R.solve-∀ a) (R.solve-∀ b)

swap : Probes → Probes
swap (a , b) = b , a

probeSwap : ∀ x → probe (P.anti x) ≡ swap (probe x)
probeSwap x rewrite antiTwice x = refl

probeInjective : ∀ x y → probe x ≡ probe y → x ≡ y
probeInjective x y e =
  trans (sym (decodeProbe x)) (trans (cong decode e) (decodeProbe y))

Unordered : E.Eisenstein → E.Eisenstein → Set
Unordered x y = (probe x ≡ probe y) ⊎ (swap (probe x) ≡ probe y)

unorderedToSign : ∀ x y → Unordered x y → (x ≡ y) ⊎ (P.anti x ≡ y)
unorderedToSign x y (inj₁ e) = inj₁ (probeInjective x y e)
unorderedToSign x y (inj₂ e) =
  inj₂ (probeInjective (P.anti x) y (trans (probeSwap x) e))

signToUnordered : ∀ x y → (x ≡ y) ⊎ (P.anti x ≡ y) → Unordered x y
signToUnordered x y (inj₁ e) = inj₁ (cong probe e)
signToUnordered x y (inj₂ e) = inj₂ (trans (sym (probeSwap x)) (cong probe e))

-- Explicit same sign action on a selected spinor; no sign/rotation
-- identification inferred from a cardinality alone.
antiAction : ∀ a u → E.multiply a (P.anti u) ≡ P.anti (E.multiply a u)
antiAction (E.eisenstein a b) (E.eisenstein c d) =
  D.ext (R.solve-∀ a b c d) (R.solve-∀ a b c d)
