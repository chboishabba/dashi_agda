module DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact where

-- ORIGINAL AUTHORITIES:
-- T. Golden, PolySign; Hagen von Eitzen, Understanding Polysign Numbers
-- the Standard Way (2009), §§1–3, Theorem 1; classical cyclic ring quotient.
-- Bojan Basrak, Limit Theorems for the Inductive Mean on Metric Trees
-- (2010), p.1139 Eq.(4), doi:10.1239/jap/1294170525.
-- Aliaga-Rojas, Landero-Sepulveda, Inostroza-Ponta, arXiv:2512.05421v3.
-- DASHI contribution: selected rational chart and exact observation weld.
-- Reuse existing rational Eisenstein operations, triple, phase and
-- directional observer. No new abstract ring or sign datatype.
-- Intended proof terms; kernel acceptance not executed.

open import DASHI.Core.Prelude using
  (_≡_; refl; cong; cong₂; trans; sym; subst; ⊥-elim; inj₁; inj₂; _×_; _,_; ⊤; tt)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _≤_)
open import Data.Rational.Properties using (_≤?_)
import Data.Rational.Properties as P
open import Relation.Nullary using (yes; no)
import Data.Empty
import Data.Rational.Tactic.RingSolver as Q
import DASHI.Codec.TriadicMaskSignFactorization as T
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Biology.EisensteinThreeSixSymmetryExact as Ph
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.QueryFactorisationSufficiency as Query

Triple : Set
Triple = T.Triple ℚ

chart : Triple → E.Eisenstein
chart (T.triple a b c) = E.eisenstein (a - c) (b - c)

section : E.Eisenstein → Triple
section (E.eisenstein a b) = T.triple a b 0ℚ

addRaw : Triple → Triple → Triple
addRaw (T.triple a b c) (T.triple d e f) = T.triple (a + d) (b + e) (c + f)

-- Literal cyclic convolution from the source, before removal of common mode.
mulRaw : Triple → Triple → Triple
mulRaw (T.triple a b c) (T.triple d e f) =
  T.triple (a * d + b * f + c * e)
           (a * e + b * d + c * f)
           (a * f + b * e + c * d)

shift : ℚ → Triple → Triple
shift t (T.triple a b c) = T.triple (a + t) (b + t) (c + t)

minusZero : ∀ (a : ℚ) → a - 0ℚ ≡ a
minusZero = Q.solve-∀

minusSelf : ∀ (a : ℚ) → a - a ≡ 0ℚ
minusSelf = Q.solve-∀

sectionExact : ∀ x → chart (section x) ≡ x
sectionExact (E.eisenstein a b) = D.ext (minusZero a) (minusZero b)

shiftScalar : ∀ (a c t : ℚ) → (a + t) - (c + t) ≡ a - c
shiftScalar = Q.solve-∀

shiftInvariant : ∀ t x → chart (shift t x) ≡ chart x
shiftInvariant t (T.triple a b c) = D.ext (shiftScalar a c t) (shiftScalar b c t)

addR addW : ∀ (a b c d e f : ℚ) → Set
addR a b c d e f = E.realCoordinate (chart (addRaw (T.triple a b c) (T.triple d e f))) ≡
  E.realCoordinate (E.add (chart (T.triple a b c)) (chart (T.triple d e f)))
addW a b c d e f = E.omegaCoordinate (chart (addRaw (T.triple a b c) (T.triple d e f))) ≡
  E.omegaCoordinate (E.add (chart (T.triple a b c)) (chart (T.triple d e f)))

addRProof : ∀ a b c d e f → addR a b c d e f
addRProof = Q.solve-∀

addWProof : ∀ a b c d e f → addW a b c d e f
addWProof = Q.solve-∀

chartAdd : ∀ x y → chart (addRaw x y) ≡ E.add (chart x) (chart y)
chartAdd (T.triple a b c) (T.triple d e f) =
  D.ext (addRProof a b c d e f) (addWProof a b c d e f)

mulR mulW : ∀ (a b c d e f : ℚ) → Set
mulR a b c d e f = E.realCoordinate (chart (mulRaw (T.triple a b c) (T.triple d e f))) ≡
  E.realCoordinate (E.multiply (chart (T.triple a b c)) (chart (T.triple d e f)))
mulW a b c d e f = E.omegaCoordinate (chart (mulRaw (T.triple a b c) (T.triple d e f))) ≡
  E.omegaCoordinate (E.multiply (chart (T.triple a b c)) (chart (T.triple d e f)))

mulRProof : ∀ a b c d e f → mulR a b c d e f
mulRProof = Q.solve-∀

mulWProof : ∀ a b c d e f → mulW a b c d e f
mulWProof = Q.solve-∀

chartMul : ∀ x y → chart (mulRaw x y) ≡ E.multiply (chart x) (chart y)
chartMul (T.triple a b c) (T.triple d e f) =
  D.ext (mulRProof a b c d e f) (mulWProof a b c d e f)

shiftRearrange : ∀ (a c f : ℚ) → a + (f - c) ≡ (a - c) + f
shiftRearrange = Q.solve-∀

diffCancel : ∀ (d f : ℚ) → (d - f) + f ≡ d
diffCancel = Q.solve-∀

thirdShift : ∀ (c f : ℚ) → c + (f - c) ≡ f
thirdShift = Q.solve-∀

shiftFromDiff : ∀ (a c d f : ℚ) → a - c ≡ d - f → a + (f - c) ≡ d
shiftFromDiff a c d f eq =
  trans (shiftRearrange a c f) (trans (cong (λ z → z + f) eq) (diffCancel d f))

tripleExt : ∀ {x y : Triple} →
  T.first x ≡ T.first y → T.second x ≡ T.second y →
  T.third x ≡ T.third y → x ≡ y
tripleExt {T.triple _ _ _} {T.triple _ _ _} refl refl refl = refl

-- The kernel relation of the chart is exactly the diagonal translation.
chartKernel : ∀ a b c d e f →
  chart (T.triple a b c) ≡ chart (T.triple d e f) →
  shift (f - c) (T.triple a b c) ≡ T.triple d e f
chartKernel a b c d e f eq =
  tripleExt (shiftFromDiff a c d f (cong E.realCoordinate eq))
            (shiftFromDiff b c e f (cong E.omegaCoordinate eq))
            (thirdShift c f)

-- Six weak-order chambers of the EXISTING coarse function. Ties are
-- explicitly handled, so no strict-generic or floating approximation.
upperBLow : ∀ a b → b ≤ 0ℚ →
  D.upperB a b ≡ D.rayOmegaSquared (0ℚ - b)
upperBLow a b bz with b ≤? 0ℚ
... | yes _ = refl
... | no n = ⊥-elim (n bz)

upperALow : ∀ a b → a ≤ 0ℚ →
  D.upperA a b ≡ D.rayOmegaSquared (0ℚ - a)
upperALow a b az with a ≤? 0ℚ
... | yes _ = refl
... | no n = ⊥-elim (n az)

upperBMid : ∀ a b → a ≤ 0ℚ → 0ℚ ≤ b →
  D.upperB a b ≡ D.rayOmega b
upperBMid a b az zb with b ≤? 0ℚ
... | yes bz rewrite P.≤-antisym bz zb = refl
... | no _ with a ≤? 0ℚ
...   | yes _ = refl
...   | no n = ⊥-elim (n az)

upperAMid : ∀ a b → b ≤ 0ℚ → 0ℚ ≤ a →
  D.upperA a b ≡ D.rayOne a
upperAMid a b bz za with a ≤? 0ℚ
... | yes az rewrite P.≤-antisym az za = refl
... | no _ with b ≤? 0ℚ
...   | yes _ = refl
...   | no n = ⊥-elim (n bz)

zeroBHigh : ∀ a b → a ≡ 0ℚ → b ≡ 0ℚ →
  D.rayOmegaSquared (0ℚ - b) ≡ D.rayOmega (b - a)
zeroBHigh .0ℚ .0ℚ refl refl = refl

zeroAHigh : ∀ a b → a ≡ 0ℚ → b ≡ 0ℚ →
  D.rayOmegaSquared (0ℚ - a) ≡ D.rayOne (a - b)
zeroAHigh .0ℚ .0ℚ refl refl = refl

upperBHigh : ∀ a b → 0ℚ ≤ a → a ≤ b →
  D.upperB a b ≡ D.rayOmega (b - a)
upperBHigh a b za ab with b ≤? 0ℚ
... | yes bz = zeroBHigh a b
    (P.≤-antisym (P.≤-trans ab bz) za)
    (P.≤-antisym bz (P.≤-trans za ab))
... | no _ with a ≤? 0ℚ
...   | yes az rewrite P.≤-antisym az za = cong D.rayOmega (sym (minusZero b))
...   | no _ = refl

upperAHigh : ∀ a b → 0ℚ ≤ b → b ≤ a →
  D.upperA a b ≡ D.rayOne (a - b)
upperAHigh a b zb ba with a ≤? 0ℚ
... | yes az = zeroAHigh a b
    (P.≤-antisym az (P.≤-trans zb ba))
    (P.≤-antisym (P.≤-trans ba az) zb)
... | no _ with b ≤? 0ℚ
...   | yes bz rewrite P.≤-antisym bz zb = cong D.rayOne (sym (minusZero a))
...   | no _ = refl

coarseAB0 : ∀ a b → a ≤ b → b ≤ 0ℚ →
  D.coarse (E.eisenstein a b) ≡ D.rayOmegaSquared (0ℚ - b)
coarseAB0 a b ab bz with a ≤? b
... | yes _ = upperBLow a b bz
... | no n = ⊥-elim (n ab)

coarseBA0 : ∀ a b → b ≤ a → a ≤ 0ℚ →
  D.coarse (E.eisenstein a b) ≡ D.rayOmegaSquared (0ℚ - a)
coarseBA0 a b ba az with a ≤? b
... | yes ab =
    trans (upperBLow a b (P.≤-trans ba az))
      (cong (λ x → D.rayOmegaSquared (0ℚ - x)) (P.≤-antisym ba ab))
... | no _ = upperALow a b az

coarseA0B : ∀ a b → a ≤ 0ℚ → 0ℚ ≤ b →
  D.coarse (E.eisenstein a b) ≡ D.rayOmega b
coarseA0B a b az zb with a ≤? b
... | yes _ = upperBMid a b az zb
... | no n = ⊥-elim (n (P.≤-trans az zb))

zeroCross : ∀ a b → a ≡ 0ℚ → b ≡ 0ℚ →
  D.rayOmegaSquared (0ℚ - b) ≡ D.rayOne a
zeroCross .0ℚ .0ℚ refl refl = refl

coarseB0A : ∀ a b → b ≤ 0ℚ → 0ℚ ≤ a →
  D.coarse (E.eisenstein a b) ≡ D.rayOne a
coarseB0A a b bz za with a ≤? b
... | yes ab = trans (upperBLow a b bz)
    (zeroCross a b (P.≤-antisym (P.≤-trans ab bz) za)
                   (P.≤-antisym bz (P.≤-trans za ab)))
... | no _ = upperAMid a b bz za

coarse0AB : ∀ a b → 0ℚ ≤ a → a ≤ b →
  D.coarse (E.eisenstein a b) ≡ D.rayOmega (b - a)
coarse0AB a b za ab with a ≤? b
... | yes _ = upperBHigh a b za ab
... | no n = ⊥-elim (n ab)

sameDiff : ∀ a b → a ≡ b → D.rayOmega (b - a) ≡ D.rayOne (a - b)
sameDiff a .a refl rewrite minusSelf a = refl

coarse0BA : ∀ a b → 0ℚ ≤ b → b ≤ a →
  D.coarse (E.eisenstein a b) ≡ D.rayOne (a - b)
coarse0BA a b zb ba with a ≤? b
... | yes ab = trans (upperBHigh a b (P.≤-trans zb ba) ab)
    (sameDiff a b (P.≤-antisym ab ba))
... | no _ = upperAHigh a b zb ba

anti : E.Eisenstein → E.Eisenstein
anti (E.eisenstein a b) = E.eisenstein (- a) (- b)

negLE : ∀ {a b : ℚ} → a ≤ b → (- b) ≤ (- a)
negLE = P.neg-antimono-≤

reconAB0R : ∀ (a b : ℚ) → E.realCoordinate (D.sub (D.rayOmegaSquared (0ℚ - b)) (D.rayOne ((- a) - (- b)))) ≡ a
reconAB0R = Q.solve-∀

reconAB0W : ∀ (a b : ℚ) → E.omegaCoordinate (D.sub (D.rayOmegaSquared (0ℚ - b)) (D.rayOne ((- a) - (- b)))) ≡ b
reconAB0W = Q.solve-∀

reconAB0 : ∀ a b → D.sub (D.rayOmegaSquared (0ℚ - b)) (D.rayOne ((- a) - (- b))) ≡ E.eisenstein a b
reconAB0 a b = D.ext (reconAB0R a b) (reconAB0W a b)

reconBA0R : ∀ (a b : ℚ) → E.realCoordinate (D.sub (D.rayOmegaSquared (0ℚ - a)) (D.rayOmega ((- b) - (- a)))) ≡ a
reconBA0R = Q.solve-∀

reconBA0W : ∀ (a b : ℚ) → E.omegaCoordinate (D.sub (D.rayOmegaSquared (0ℚ - a)) (D.rayOmega ((- b) - (- a)))) ≡ b
reconBA0W = Q.solve-∀

reconBA0 : ∀ a b → D.sub (D.rayOmegaSquared (0ℚ - a)) (D.rayOmega ((- b) - (- a))) ≡ E.eisenstein a b
reconBA0 a b = D.ext (reconBA0R a b) (reconBA0W a b)

reconA0BR : ∀ (a b : ℚ) → E.realCoordinate (D.sub (D.rayOmega b) (D.rayOne (- a))) ≡ a
reconA0BR = Q.solve-∀

reconA0BW : ∀ (a b : ℚ) → E.omegaCoordinate (D.sub (D.rayOmega b) (D.rayOne (- a))) ≡ b
reconA0BW = Q.solve-∀

reconA0B : ∀ a b → D.sub (D.rayOmega b) (D.rayOne (- a)) ≡ E.eisenstein a b
reconA0B a b = D.ext (reconA0BR a b) (reconA0BW a b)

reconB0AR : ∀ (a b : ℚ) → E.realCoordinate (D.sub (D.rayOne a) (D.rayOmega (- b))) ≡ a
reconB0AR = Q.solve-∀

reconB0AW : ∀ (a b : ℚ) → E.omegaCoordinate (D.sub (D.rayOne a) (D.rayOmega (- b))) ≡ b
reconB0AW = Q.solve-∀

reconB0A : ∀ a b → D.sub (D.rayOne a) (D.rayOmega (- b)) ≡ E.eisenstein a b
reconB0A a b = D.ext (reconB0AR a b) (reconB0AW a b)

recon0ABR : ∀ (a b : ℚ) → E.realCoordinate (D.sub (D.rayOmega (b - a)) (D.rayOmegaSquared (0ℚ - (- a)))) ≡ a
recon0ABR = Q.solve-∀

recon0ABW : ∀ (a b : ℚ) → E.omegaCoordinate (D.sub (D.rayOmega (b - a)) (D.rayOmegaSquared (0ℚ - (- a)))) ≡ b
recon0ABW = Q.solve-∀

recon0AB : ∀ a b → D.sub (D.rayOmega (b - a)) (D.rayOmegaSquared (0ℚ - (- a))) ≡ E.eisenstein a b
recon0AB a b = D.ext (recon0ABR a b) (recon0ABW a b)

recon0BAR : ∀ (a b : ℚ) → E.realCoordinate (D.sub (D.rayOne (a - b)) (D.rayOmegaSquared (0ℚ - (- b)))) ≡ a
recon0BAR = Q.solve-∀

recon0BAW : ∀ (a b : ℚ) → E.omegaCoordinate (D.sub (D.rayOne (a - b)) (D.rayOmegaSquared (0ℚ - (- b)))) ≡ b
recon0BAW = Q.solve-∀

recon0BA : ∀ a b → D.sub (D.rayOne (a - b)) (D.rayOmegaSquared (0ℚ - (- b))) ≡ E.eisenstein a b
recon0BA a b = D.ext (recon0BAR a b) (recon0BAW a b)

-- ALL rational magnitudes: explicit six-chamber transport.
antipodalExact : ∀ x → D.sub (D.coarse x) (D.coarse (anti x)) ≡ x
antipodalExact (E.eisenstein a b)
  with P.≤-total a b | P.≤-total b 0ℚ | P.≤-total a 0ℚ
... | inj₁ ab | inj₁ bz | _ =
  trans (cong₂ D.sub (coarseAB0 a b ab bz)
    (coarse0BA (- a) (- b) (negLE bz) (negLE ab))) (reconAB0 a b)
... | inj₁ ab | inj₂ zb | inj₁ az =
  trans (cong₂ D.sub (coarseA0B a b az zb)
    (coarseB0A (- a) (- b) (negLE zb) (negLE az))) (reconA0B a b)
... | inj₁ ab | inj₂ zb | inj₂ za =
  trans (cong₂ D.sub (coarse0AB a b za ab)
    (coarseBA0 (- a) (- b) (negLE ab) (negLE za))) (recon0AB a b)
... | inj₂ ba | _ | inj₁ az =
  trans (cong₂ D.sub (coarseBA0 a b ba az)
    (coarse0AB (- a) (- b) (negLE az) (negLE ba))) (reconBA0 a b)
... | inj₂ ba | inj₁ bz | inj₂ za =
  trans (cong₂ D.sub (coarseB0A a b bz za)
    (coarseA0B (- a) (- b) (negLE za) (negLE bz))) (reconB0A a b)
... | inj₂ ba | inj₂ zb | inj₂ za =
  trans (cong₂ D.sub (coarse0BA a b zb ba)
    (coarseAB0 (- a) (- b) (negLE ba) (negLE zb))) (recon0BA a b)

antipodalReopening : F.CoarseFineReopening E.Eisenstein
antipodalReopening = F.coarseFineReopening E.Eisenstein E.Eisenstein
  D.coarse (λ x → D.coarse (anti x)) D.sub antipodalExact

fineQuestions : Query.InquiryQuestionFamily E.Eisenstein ⊤
fineQuestions = Query.inquiryQuestionFamily (λ _ → E.Eisenstein) (λ _ x → x)

identityFactorsThroughAntipodes :
  Query.FactorsThrough fineQuestions (F.coarseFineObserver antipodalReopening) tt
identityFactorsThroughAntipodes =
  Query.factorsThrough (λ { (u , v) → D.sub u v }) (λ x → sym (antipodalExact x))

-- Lift the weak-order chambers to a raw PolySign coefficient triple.
minusMono : ∀ {a b} c → a ≤ b → a - c ≤ b - c
minusMono c ab = P.+-monoˡ-≤ (- c) ab

minusNonpos : ∀ {a b} → a ≤ b → a - b ≤ 0ℚ
minusNonpos {a} {b} ab =
  subst (λ x → a - b ≤ x) (minusSelf b) (minusMono b ab)

minusNonneg : ∀ {a b} → b ≤ a → 0ℚ ≤ a - b
minusNonneg {a} {b} ba =
  subst (λ x → x ≤ a - b) (minusSelf b) (minusMono b ba)

reverseSub : ∀ (a b : ℚ) → 0ℚ - (a - b) ≡ b - a
reverseSub = Q.solve-∀

shiftSub : ∀ (a b c : ℚ) → (a - c) - (b - c) ≡ a - b
shiftSub = Q.solve-∀

chartABC : ∀ a b c → a ≤ b → b ≤ c →
  D.coarse (chart (T.triple a b c)) ≡ D.rayOmegaSquared (c - b)
chartABC a b c ab bc = trans
  (coarseAB0 (a - c) (b - c) (minusMono c ab) (minusNonpos bc))
  (cong D.rayOmegaSquared (reverseSub b c))

chartBAC : ∀ a b c → b ≤ a → a ≤ c →
  D.coarse (chart (T.triple a b c)) ≡ D.rayOmegaSquared (c - a)
chartBAC a b c ba ac = trans
  (coarseBA0 (a - c) (b - c) (minusMono c ba) (minusNonpos ac))
  (cong D.rayOmegaSquared (reverseSub a c))

chartACB : ∀ a b c → a ≤ c → c ≤ b →
  D.coarse (chart (T.triple a b c)) ≡ D.rayOmega (b - c)
chartACB a b c ac cb = coarseA0B (a - c) (b - c) (minusNonpos ac) (minusNonneg cb)

chartBCA : ∀ a b c → b ≤ c → c ≤ a →
  D.coarse (chart (T.triple a b c)) ≡ D.rayOne (a - c)
chartBCA a b c bc ca = coarseB0A (a - c) (b - c) (minusNonpos bc) (minusNonneg ca)

chartCAB : ∀ a b c → c ≤ a → a ≤ b →
  D.coarse (chart (T.triple a b c)) ≡ D.rayOmega (b - a)
chartCAB a b c ca ab = trans
  (coarse0AB (a - c) (b - c) (minusNonneg ca) (minusMono c ab))
  (cong D.rayOmega (shiftSub b a c))

chartCBA : ∀ a b c → c ≤ b → b ≤ a →
  D.coarse (chart (T.triple a b c)) ≡ D.rayOne (a - b)
chartCBA a b c cb ba = trans
  (coarse0BA (a - c) (b - c) (minusNonneg cb) (minusMono c ba))
  (cong D.rayOne (shiftSub a b c))

-- Literal Basrak Eq.(4) and multisign addition, with their source phase labels.
-- The output is embedded into E, so all zero-labelled rays agree.
-- The parity theorem below requires nonnegative input magnitudes.
ray : Ph.TernaryPhase → ℚ → E.Eisenstein
ray Ph.phaseOne = D.rayOne
ray Ph.phaseOmega = D.rayOmega
ray Ph.phaseOmegaSquared = D.rayOmegaSquared

different : Ph.TernaryPhase → Ph.TernaryPhase → ℚ → ℚ → E.Eisenstein
different p q a b with a ≤? b
... | yes _ = ray q (b - a)
... | no _ = ray p (a - b)

spiderAdd : Ph.TernaryPhase → Ph.TernaryPhase → ℚ → ℚ → E.Eisenstein
spiderAdd Ph.phaseOne Ph.phaseOne a b = D.rayOne (a + b)
spiderAdd Ph.phaseOne Ph.phaseOmega a b = different Ph.phaseOne Ph.phaseOmega a b
spiderAdd Ph.phaseOne Ph.phaseOmegaSquared a b = different Ph.phaseOne Ph.phaseOmegaSquared a b
spiderAdd Ph.phaseOmega Ph.phaseOne a b = different Ph.phaseOmega Ph.phaseOne a b
spiderAdd Ph.phaseOmega Ph.phaseOmega a b = D.rayOmega (a + b)
spiderAdd Ph.phaseOmega Ph.phaseOmegaSquared a b = different Ph.phaseOmega Ph.phaseOmegaSquared a b
spiderAdd Ph.phaseOmegaSquared Ph.phaseOne a b = different Ph.phaseOmegaSquared Ph.phaseOne a b
spiderAdd Ph.phaseOmegaSquared Ph.phaseOmega a b = different Ph.phaseOmegaSquared Ph.phaseOmega a b
spiderAdd Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b = D.rayOmegaSquared (a + b)

pairRaw : Ph.TernaryPhase → Ph.TernaryPhase → ℚ → ℚ → Triple
pairRaw Ph.phaseOne Ph.phaseOne a b = T.triple (a + b) 0ℚ 0ℚ
pairRaw Ph.phaseOne Ph.phaseOmega a b = T.triple a b 0ℚ
pairRaw Ph.phaseOne Ph.phaseOmegaSquared a b = T.triple a 0ℚ b
pairRaw Ph.phaseOmega Ph.phaseOne a b = T.triple b a 0ℚ
pairRaw Ph.phaseOmega Ph.phaseOmega a b = T.triple 0ℚ (a + b) 0ℚ
pairRaw Ph.phaseOmega Ph.phaseOmegaSquared a b = T.triple 0ℚ a b
pairRaw Ph.phaseOmegaSquared Ph.phaseOne a b = T.triple b 0ℚ a
pairRaw Ph.phaseOmegaSquared Ph.phaseOmega a b = T.triple 0ℚ b a
pairRaw Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b = T.triple 0ℚ 0ℚ (a + b)

pair00R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOne Ph.phaseOne a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOne a) (ray Ph.phaseOne b))
pair00R = Q.solve-∀

pair00W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOne Ph.phaseOne a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOne a) (ray Ph.phaseOne b))
pair00W = Q.solve-∀

pair01R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOne Ph.phaseOmega a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOne a) (ray Ph.phaseOmega b))
pair01R = Q.solve-∀

pair01W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOne Ph.phaseOmega a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOne a) (ray Ph.phaseOmega b))
pair01W = Q.solve-∀

pair02R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOne Ph.phaseOmegaSquared a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOne a) (ray Ph.phaseOmegaSquared b))
pair02R = Q.solve-∀

pair02W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOne Ph.phaseOmegaSquared a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOne a) (ray Ph.phaseOmegaSquared b))
pair02W = Q.solve-∀

pair10R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOmega Ph.phaseOne a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOmega a) (ray Ph.phaseOne b))
pair10R = Q.solve-∀

pair10W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOmega Ph.phaseOne a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOmega a) (ray Ph.phaseOne b))
pair10W = Q.solve-∀

pair11R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOmega Ph.phaseOmega a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOmega a) (ray Ph.phaseOmega b))
pair11R = Q.solve-∀

pair11W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOmega Ph.phaseOmega a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOmega a) (ray Ph.phaseOmega b))
pair11W = Q.solve-∀

pair12R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOmega Ph.phaseOmegaSquared a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOmega a) (ray Ph.phaseOmegaSquared b))
pair12R = Q.solve-∀

pair12W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOmega Ph.phaseOmegaSquared a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOmega a) (ray Ph.phaseOmegaSquared b))
pair12W = Q.solve-∀

pair20R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOmegaSquared Ph.phaseOne a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOne b))
pair20R = Q.solve-∀

pair20W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOmegaSquared Ph.phaseOne a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOne b))
pair20W = Q.solve-∀

pair21R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOmegaSquared Ph.phaseOmega a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmega b))
pair21R = Q.solve-∀

pair21W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOmegaSquared Ph.phaseOmega a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmega b))
pair21W = Q.solve-∀

pair22R : ∀ (a b : ℚ) → E.realCoordinate (chart (pairRaw Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b)) ≡ E.realCoordinate (E.add (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmegaSquared b))
pair22R = Q.solve-∀

pair22W : ∀ (a b : ℚ) → E.omegaCoordinate (chart (pairRaw Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b)) ≡ E.omegaCoordinate (E.add (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmegaSquared b))
pair22W = Q.solve-∀

pairChart : ∀ p q a b → chart (pairRaw p q a b) ≡ E.add (ray p a) (ray q b)
pairChart Ph.phaseOne Ph.phaseOne a b = D.ext (pair00R a b) (pair00W a b)
pairChart Ph.phaseOne Ph.phaseOmega a b = D.ext (pair01R a b) (pair01W a b)
pairChart Ph.phaseOne Ph.phaseOmegaSquared a b = D.ext (pair02R a b) (pair02W a b)
pairChart Ph.phaseOmega Ph.phaseOne a b = D.ext (pair10R a b) (pair10W a b)
pairChart Ph.phaseOmega Ph.phaseOmega a b = D.ext (pair11R a b) (pair11W a b)
pairChart Ph.phaseOmega Ph.phaseOmegaSquared a b = D.ext (pair12R a b) (pair12W a b)
pairChart Ph.phaseOmegaSquared Ph.phaseOne a b = D.ext (pair20R a b) (pair20W a b)
pairChart Ph.phaseOmegaSquared Ph.phaseOmega a b = D.ext (pair21R a b) (pair21W a b)
pairChart Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b = D.ext (pair22R a b) (pair22W a b)

nonnegativeSum : ∀ {a b : ℚ} → 0ℚ ≤ a → 0ℚ ≤ b → 0ℚ ≤ a + b
nonnegativeSum ha hb = P.+-mono-≤ ha hb

otherOrder : ∀ {a b : ℚ} → (a ≤ b → Data.Empty.⊥) → b ≤ a
otherOrder n = P.<⇒≤ (P.≰⇒> n)

-- Source parity for every nonnegative rational magnitude, not just units.
spiderAddParity : ∀ p q a b → 0ℚ ≤ a → 0ℚ ≤ b →
  D.coarse (E.add (ray p a) (ray q b)) ≡ spiderAdd p q a b
spiderAddParity Ph.phaseOne Ph.phaseOne a b ha hb =
  trans (cong D.coarse (sym (pairChart Ph.phaseOne Ph.phaseOne a b)))
    (trans (chartBCA (a + b) 0ℚ 0ℚ P.≤-refl (nonnegativeSum ha hb))
      (cong D.rayOne (minusZero (a + b))))
spiderAddParity Ph.phaseOne Ph.phaseOmega a b ha hb with a ≤? b
... | yes ab = trans (cong D.coarse (sym (pairChart Ph.phaseOne Ph.phaseOmega a b)))
    (chartCAB a b 0ℚ ha ab)
... | no n = trans (cong D.coarse (sym (pairChart Ph.phaseOne Ph.phaseOmega a b)))
    (chartCBA a b 0ℚ hb (otherOrder n))
spiderAddParity Ph.phaseOne Ph.phaseOmegaSquared a b ha hb with a ≤? b
... | yes ab = trans (cong D.coarse (sym (pairChart Ph.phaseOne Ph.phaseOmegaSquared a b)))
    (chartBAC a 0ℚ b ha ab)
... | no n = trans (cong D.coarse (sym (pairChart Ph.phaseOne Ph.phaseOmegaSquared a b)))
    (chartBCA a 0ℚ b hb (otherOrder n))
spiderAddParity Ph.phaseOmega Ph.phaseOne a b ha hb with a ≤? b
... | yes ab = trans (cong D.coarse (sym (pairChart Ph.phaseOmega Ph.phaseOne a b)))
    (chartCBA b a 0ℚ ha ab)
... | no n = trans (cong D.coarse (sym (pairChart Ph.phaseOmega Ph.phaseOne a b)))
    (chartCAB b a 0ℚ hb (otherOrder n))
spiderAddParity Ph.phaseOmega Ph.phaseOmega a b ha hb =
  trans (cong D.coarse (sym (pairChart Ph.phaseOmega Ph.phaseOmega a b)))
    (trans (chartACB 0ℚ (a + b) 0ℚ P.≤-refl (nonnegativeSum ha hb))
      (cong D.rayOmega (minusZero (a + b))))
spiderAddParity Ph.phaseOmega Ph.phaseOmegaSquared a b ha hb with a ≤? b
... | yes ab = trans (cong D.coarse (sym (pairChart Ph.phaseOmega Ph.phaseOmegaSquared a b)))
    (chartABC 0ℚ a b ha ab)
... | no n = trans (cong D.coarse (sym (pairChart Ph.phaseOmega Ph.phaseOmegaSquared a b)))
    (chartACB 0ℚ a b hb (otherOrder n))
spiderAddParity Ph.phaseOmegaSquared Ph.phaseOne a b ha hb with a ≤? b
... | yes ab = trans (cong D.coarse (sym (pairChart Ph.phaseOmegaSquared Ph.phaseOne a b)))
    (chartBCA b 0ℚ a ha ab)
... | no n = trans (cong D.coarse (sym (pairChart Ph.phaseOmegaSquared Ph.phaseOne a b)))
    (chartBAC b 0ℚ a hb (otherOrder n))
spiderAddParity Ph.phaseOmegaSquared Ph.phaseOmega a b ha hb with a ≤? b
... | yes ab = trans (cong D.coarse (sym (pairChart Ph.phaseOmegaSquared Ph.phaseOmega a b)))
    (chartACB 0ℚ b a ha ab)
... | no n = trans (cong D.coarse (sym (pairChart Ph.phaseOmegaSquared Ph.phaseOmega a b)))
    (chartABC 0ℚ b a hb (otherOrder n))
spiderAddParity Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b ha hb =
  trans (cong D.coarse (sym (pairChart Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b)))
    (trans (chartABC 0ℚ 0ℚ (a + b) P.≤-refl (nonnegativeSum ha hb))
      (cong D.rayOmegaSquared (minusZero (a + b))))

-- Internal cyclic multiplication belongs to the multisign/PolySign
-- sources, not Basrak's metric-tree addition.
phaseProduct : Ph.TernaryPhase → Ph.TernaryPhase → Ph.TernaryPhase
phaseProduct Ph.phaseOne q = q
phaseProduct Ph.phaseOmega q = Ph.nextPhase q
phaseProduct Ph.phaseOmegaSquared q = Ph.nextPhase (Ph.nextPhase q)

spiderMul : Ph.TernaryPhase → Ph.TernaryPhase → ℚ → ℚ → E.Eisenstein
spiderMul p q a b = ray (phaseProduct p q) (a * b)

product00R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOne a) (ray Ph.phaseOne b)) ≡ E.realCoordinate (spiderMul Ph.phaseOne Ph.phaseOne a b)
product00R = Q.solve-∀

product00W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOne a) (ray Ph.phaseOne b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOne Ph.phaseOne a b)
product00W = Q.solve-∀

product01R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOne a) (ray Ph.phaseOmega b)) ≡ E.realCoordinate (spiderMul Ph.phaseOne Ph.phaseOmega a b)
product01R = Q.solve-∀

product01W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOne a) (ray Ph.phaseOmega b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOne Ph.phaseOmega a b)
product01W = Q.solve-∀

product02R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOne a) (ray Ph.phaseOmegaSquared b)) ≡ E.realCoordinate (spiderMul Ph.phaseOne Ph.phaseOmegaSquared a b)
product02R = Q.solve-∀

product02W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOne a) (ray Ph.phaseOmegaSquared b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOne Ph.phaseOmegaSquared a b)
product02W = Q.solve-∀

product10R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOmega a) (ray Ph.phaseOne b)) ≡ E.realCoordinate (spiderMul Ph.phaseOmega Ph.phaseOne a b)
product10R = Q.solve-∀

product10W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOmega a) (ray Ph.phaseOne b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOmega Ph.phaseOne a b)
product10W = Q.solve-∀

product11R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOmega a) (ray Ph.phaseOmega b)) ≡ E.realCoordinate (spiderMul Ph.phaseOmega Ph.phaseOmega a b)
product11R = Q.solve-∀

product11W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOmega a) (ray Ph.phaseOmega b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOmega Ph.phaseOmega a b)
product11W = Q.solve-∀

product12R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOmega a) (ray Ph.phaseOmegaSquared b)) ≡ E.realCoordinate (spiderMul Ph.phaseOmega Ph.phaseOmegaSquared a b)
product12R = Q.solve-∀

product12W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOmega a) (ray Ph.phaseOmegaSquared b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOmega Ph.phaseOmegaSquared a b)
product12W = Q.solve-∀

product20R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOne b)) ≡ E.realCoordinate (spiderMul Ph.phaseOmegaSquared Ph.phaseOne a b)
product20R = Q.solve-∀

product20W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOne b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOmegaSquared Ph.phaseOne a b)
product20W = Q.solve-∀

product21R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmega b)) ≡ E.realCoordinate (spiderMul Ph.phaseOmegaSquared Ph.phaseOmega a b)
product21R = Q.solve-∀

product21W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmega b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOmegaSquared Ph.phaseOmega a b)
product21W = Q.solve-∀

product22R : ∀ (a b : ℚ) → E.realCoordinate (E.multiply (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmegaSquared b)) ≡ E.realCoordinate (spiderMul Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b)
product22R = Q.solve-∀

product22W : ∀ (a b : ℚ) → E.omegaCoordinate (E.multiply (ray Ph.phaseOmegaSquared a) (ray Ph.phaseOmegaSquared b)) ≡ E.omegaCoordinate (spiderMul Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b)
product22W = Q.solve-∀

spiderMulParity : ∀ p q a b → E.multiply (ray p a) (ray q b) ≡ spiderMul p q a b
spiderMulParity Ph.phaseOne Ph.phaseOne a b = D.ext (product00R a b) (product00W a b)
spiderMulParity Ph.phaseOne Ph.phaseOmega a b = D.ext (product01R a b) (product01W a b)
spiderMulParity Ph.phaseOne Ph.phaseOmegaSquared a b = D.ext (product02R a b) (product02W a b)
spiderMulParity Ph.phaseOmega Ph.phaseOne a b = D.ext (product10R a b) (product10W a b)
spiderMulParity Ph.phaseOmega Ph.phaseOmega a b = D.ext (product11R a b) (product11W a b)
spiderMulParity Ph.phaseOmega Ph.phaseOmegaSquared a b = D.ext (product12R a b) (product12W a b)
spiderMulParity Ph.phaseOmegaSquared Ph.phaseOne a b = D.ext (product20R a b) (product20W a b)
spiderMulParity Ph.phaseOmegaSquared Ph.phaseOmega a b = D.ext (product21R a b) (product21W a b)
spiderMulParity Ph.phaseOmegaSquared Ph.phaseOmegaSquared a b = D.ext (product22R a b) (product22W a b)
