module DASHI.Mathematics.CrossPollination.PleccativeHopfInterferenceExact where

-- Classical phase-shifting interferometry and Stokes/Hopf projection.
-- JMD/DASHI: reuse the actual three-reference music/beat decoder,
-- original pleccative quotient and diagonal Hopf reopening.
-- No claim of physical instrument calibration. Kernel pending.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
open import Data.Rational.Base using (ℚ; 1ℚ; _+_; _-_; _*_; _/_)
open import Data.Integer.Base using (+_)
open import Data.Product using (_×_; _,_)
import Data.Rational.Tactic.RingSolver as R
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as P
import DASHI.Mathematics.CrossPollination.PleccativeHopfDiagonalExact as H
import DASHI.Mathematics.CrossPollination.LoewnerMusicBeatReferenceExact as B
import DASHI.Codec.TriadicMaskSignFactorization as T

three six : ℚ
three = + 3 / 1
six = + 6 / 1

sumRead : ∀ p q →
  B.read0 p q + B.read1 p q + B.read2 p q ≡ three * (E.norm p + E.norm q)
sumRead (E.eisenstein a b) (E.eisenstein c d) = R.solve-∀ a b c d

-- The signed beat is the actual Hopf cross coordinate up to the
-- conventional factor 2, with p=b and q=a.
crossRead : ∀ a b → B.decode (B.read0 b a) (B.read1 b a) (B.read2 b a) ≡
  E.multiply a (E.conjugate b)
crossRead a b = B.decodeExact b a

scale : ℚ → E.Eisenstein → E.Eisenstein
scale = B.scale

scaledChart : (i0 i1 i2 : ℚ) →
  scale B.third (P.chart (T.triple i0 i2 i1)) ≡ B.decode i0 i1 i2
scaledChart i0 i1 i2 = D.ext refl refl

-- The original raw PolySign quotient of the intensity triple is
-- the same beat, scaled by 1/3. The order of I1 and I2 is deliberate.
intensityChart : ∀ p q →
  scale B.third (P.chart (T.triple (B.read0 p q) (B.read2 p q) (B.read1 p q)))
  ≡ B.beat p q
intensityChart p q =
  trans (scaledChart (B.read0 p q) (B.read1 p q) (B.read2 p q)) (B.decodeExact p q)

-- Actual phase of the target relative to the anchor: sum of the
-- two original signed beats. No division by an anchor component.
pairRead0 pairRead1 pairRead2 : E.Eisenstein → E.Eisenstein → E.Eisenstein → E.Eisenstein → ℚ
pairRead0 a b c d = B.read0 a c + B.read0 b d
pairRead1 a b c d = B.read1 a c + B.read1 b d
pairRead2 a b c d = B.read2 a c + B.read2 b d

decodeAdd : (a b c d e f : ℚ) →
  B.decode (a + d) (b + e) (c + f) ≡ E.add (B.decode a b c) (B.decode d e f)
decodeAdd a b c d e f = D.ext (R.solve-∀ a b c d e f) (R.solve-∀ a b c d e f)

beatOrder : ∀ x y → B.beat x y ≡ E.multiply (E.conjugate x) y
beatOrder (E.eisenstein a b) (E.eisenstein c d) =
  D.ext (R.solve-∀ a b c d) (R.solve-∀ a b c d)

pairDecode : ∀ a b c d →
  B.decode (pairRead0 a b c d) (pairRead1 a b c d) (pairRead2 a b c d)
  ≡ H.relative a b c d
pairDecode a b c d =
  trans (decodeAdd (B.read0 a c) (B.read1 a c) (B.read2 a c)
                   (B.read0 b d) (B.read1 b d) (B.read2 b d))
    (cong₂ E.add (trans (B.decodeExact a c) (beatOrder a c))
                 (trans (B.decodeExact b d) (beatOrder b d)))

shuffle : (a b c d e f : ℚ) → (a + d) + (b + e) + (c + f) ≡
  (a + b + c) + (d + e + f)
shuffle = R.solve-∀

shuffleNorm : (a b c d : ℚ) →
  three * (a + c) + three * (b + d) ≡ three * ((a + b) + (c + d))
shuffleNorm = R.solve-∀

pairSum : ∀ a b c d →
  pairRead0 a b c d + pairRead1 a b c d + pairRead2 a b c d ≡
  three * ((E.norm a + E.norm b) + (E.norm c + E.norm d))
pairSum a b c d =
  trans (shuffle (B.read0 a c) (B.read1 a c) (B.read2 a c)
                 (B.read0 b d) (B.read1 b d) (B.read2 b d))
    (trans (cong₂ _+_ (sumRead a c) (sumRead b d))
      (shuffleNorm (E.norm a) (E.norm b) (E.norm c) (E.norm d)))

unitSum : three * (1ℚ + 1ℚ) ≡ six
unitSum = R.solve-∀

thirdFromSum : (x y z t : ℚ) → x + y + z ≡ t → t - x - y ≡ z
thirdFromSum x y z t eq =
  trans (cong (λ s → s - x - y) (sym eq)) (R.solve-∀ x y z)

pairThird : ∀ a b c d → H.SameBase a b c d →
  six - pairRead0 a b c d - pairRead1 a b c d ≡ pairRead2 a b c d
pairThird a b c d e =
  thirdFromSum (pairRead0 a b c d) (pairRead1 a b c d) (pairRead2 a b c d) six
    (trans (pairSum a b c d)
      (trans (cong (three *_)
        (cong₂ _+_ (H.sourceUnit e) (H.targetUnit e))) unitSum))

-- Two fixed scalar intensity observations suffice on normalized pairs.
-- This is the original three-reference decoder with its known DC removed.
twoReadDecode : ℚ → ℚ → E.Eisenstein
twoReadDecode i0 i1 = B.decode i0 i1 (six - i0 - i1)

twoReadExact : ∀ a b c d → H.SameBase a b c d →
  twoReadDecode (pairRead0 a b c d) (pairRead1 a b c d) ≡ H.relative a b c d
twoReadExact a b c d e =
  trans (cong (B.decode (pairRead0 a b c d) (pairRead1 a b c d)) (pairThird a b c d e))
    (pairDecode a b c d)

reopenFromReads : E.Eisenstein → E.Eisenstein → ℚ → ℚ → E.Eisenstein × E.Eisenstein
reopenFromReads a b x y =
  E.multiply a (twoReadDecode x y) , E.multiply b (twoReadDecode x y)

reopenReadsExact : ∀ a b c d → H.SameBase a b c d →
  reopenFromReads a b (pairRead0 a b c d) (pairRead1 a b c d) ≡ (c , d)
reopenReadsExact a b c d e =
  cong₂ _,_
    (trans (cong (E.multiply a) (twoReadExact a b c d e)) (H.relativeFirst a b c d e))
    (trans (cong (E.multiply b) (twoReadExact a b c d e)) (H.relativeSecond a b c d e))

-- Known total intensity also closes the base cross coordinate
-- without reference to a fibre anchor.
baseThird : ∀ a b → E.norm a + E.norm b ≡ 1ℚ →
  three - B.read0 b a - B.read1 b a ≡ B.read2 b a
baseThird a b e =
  thirdFromSum (B.read0 b a) (B.read1 b a) (B.read2 b a) three
    (trans (sumRead b a)
      (trans (cong (three *_) (trans (R.solve-∀ (E.norm b) (E.norm a)) e))
        (R.solve-∀)))

baseTwoRead : ℚ → ℚ → E.Eisenstein
baseTwoRead i0 i1 = B.decode i0 i1 (three - i0 - i1)

baseTwoExact : ∀ a b → E.norm a + E.norm b ≡ 1ℚ →
  baseTwoRead (B.read0 b a) (B.read1 b a) ≡ E.multiply a (E.conjugate b)
baseTwoExact a b e =
  trans (cong (B.decode (B.read0 b a) (B.read1 b a)) (baseThird a b e))
    (crossRead a b)
