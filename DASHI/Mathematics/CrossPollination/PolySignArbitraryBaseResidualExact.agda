module DASHI.Mathematics.CrossPollination.PolySignArbitraryBaseResidualExact where

-- Golden / von Eitzen: P_n is the cyclic polynomial quotient by the
-- all-ones relation (not a product of independent Eisenstein fields).
-- Basrak Eq.(4) and Aliaga-Rojas et al. remain owners of spider/multisign
-- addition. Reuse their three-sign rational observation proof.
-- New DASHI consumer: exact arbitrary-length anchored and adjacent-gap
-- charts; local ternary rechart, raw cyclic product and operation transport.
-- Kernel acceptance pending. No claim of arbitrary-base analytic universality.

open import DASHI.Core.Prelude using
  (Nat; zero; suc; _≡_; refl; cong; cong₂; trans; sym; _×_; _,_; ⊤; tt)
open import Data.Vec.Base using (Vec; []; _∷_; head; tail)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_)
import Data.Rational.Tactic.RingSolver as Solver
import DASHI.Biology.EisensteinNineRingInterferenceExact as E
import DASHI.Mathematics.CrossPollination.DirectionalMultisignResidualExact as D
import DASHI.Mathematics.CrossPollination.BasrakPolySignThreeExact as Source
import DASHI.Codec.TriadicMaskSignFactorization as Triple
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ResidualAlgebraTransportExact as Transport
import DASHI.Core.QueryFactorisationSufficiency as Query

-- Full raw state has n+1 coefficients; the quotient chart has n.
differences : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
differences a [] = []
differences a (x ∷ xs) = (x - a) ∷ differences a xs

shift : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
shift t [] = []
shift t (x ∷ xs) = (x + t) ∷ shift t xs

chart : ∀ {n} → Vec ℚ (suc n) → Vec ℚ n
chart (a ∷ xs) = differences a xs

section : ∀ {n} → Vec ℚ n → Vec ℚ (suc n)
section xs = 0ℚ ∷ xs

zeroDifferences : ∀ {n} (xs : Vec ℚ n) → differences 0ℚ xs ≡ xs
zeroDifferences [] = refl
zeroDifferences (x ∷ xs) =
  cong₂ _∷_ (Source.minusZero x) (zeroDifferences xs)

sectionExact : ∀ {n} (xs : Vec ℚ n) → chart (section xs) ≡ xs
sectionExact = zeroDifferences

differencesShift : ∀ {n} a t (xs : Vec ℚ n) →
  differences (a + t) (shift t xs) ≡ differences a xs
differencesShift a t [] = refl
differencesShift a t (x ∷ xs) =
  cong₂ _∷_ (Source.shiftScalar x a t) (differencesShift a t xs)

chartShift : ∀ {n} t (xs : Vec ℚ (suc n)) →
  chart (shift t xs) ≡ chart xs
chartShift t (a ∷ xs) = differencesShift a t xs

differencesKernel : ∀ {n} a b (xs ys : Vec ℚ n) →
  differences a xs ≡ differences b ys → shift (b - a) xs ≡ ys
differencesKernel a b [] [] eq = refl
differencesKernel a b (x ∷ xs) (y ∷ ys) eq =
  cong₂ _∷_ (Source.shiftFromDiff x a y b (cong head eq))
            (differencesKernel a b xs ys (cong tail eq))

chartKernel : ∀ {n} a b (xs ys : Vec ℚ n) →
  chart (a ∷ xs) ≡ chart (b ∷ ys) →
  shift (b - a) (a ∷ xs) ≡ (b ∷ ys)
chartKernel a b xs ys eq =
  cong₂ _∷_ (Source.thirdShift a b) (differencesKernel a b xs ys eq)

restore : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ (suc n)
restore a xs = a ∷ shift a xs

restoreTailExact : ∀ {n} a (xs : Vec ℚ n) →
  shift a (differences a xs) ≡ xs
restoreTailExact a [] = refl
restoreTailExact a (x ∷ xs) =
  cong₂ _∷_ (Source.diffCancel x a) (restoreTailExact a xs)

restoreExact : ∀ {n} a (xs : Vec ℚ n) →
  restore a (chart (a ∷ xs)) ≡ (a ∷ xs)
restoreExact a xs = cong (a ∷_) (restoreTailExact a xs)

-- Adjacent-gap chart for ANY labelled traversal; sorting is optional.
-- Given a sorted label order, these are exactly the nonnegative gaps.
gaps : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
gaps a [] = []
gaps a (b ∷ bs) = (b - a) ∷ gaps b bs

reopenGaps : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
reopenGaps a [] = []
reopenGaps a (g ∷ gs) = (a + g) ∷ reopenGaps (a + g) gs

gapsExact : ∀ {n} a (xs : Vec ℚ n) →
  reopenGaps a (gaps a xs) ≡ xs
gapsExact a [] = refl
gapsExact a (b ∷ bs) rewrite Source.thirdShift a b | gapsExact b bs = refl

addMinus : ∀ (a g : ℚ) → (a + g) - a ≡ g
addMinus = Solver.solve-∀

gapsInverse : ∀ {n} a (gs : Vec ℚ n) →
  gaps a (reopenGaps a gs) ≡ gs
gapsInverse a [] = refl
gapsInverse a (g ∷ gs)
  rewrite addMinus a g | gapsInverse (a + g) gs = refl

gapsShift : ∀ {n} a t (xs : Vec ℚ n) →
  gaps (a + t) (shift t xs) ≡ gaps a xs
gapsShift a t [] = refl
gapsShift a t (b ∷ bs) =
  cong₂ _∷_ (Source.shiftScalar b a t) (gapsShift b t bs)

-- Arbitrary-base chart using the original antipodal observer on local
-- pairs of independent coefficient differences. The last scalar is padded
-- with zero only in odd dimension; the length index prevents its readback.
Probe : Set
Probe = F.Coarse Source.antipodalReopening × F.RelativeFine Source.antipodalReopening

probe : E.Eisenstein → Probe
probe = F.coarseFineObserver Source.antipodalReopening

unprobe : Probe → E.Eisenstein
unprobe (u , v) = D.sub u v

unprobeProbe : ∀ x → unprobe (probe x) ≡ x
unprobeProbe = Source.antipodalExact

Code : Nat → Set
Code zero = ⊤
Code (suc zero) = Probe
Code (suc (suc n)) = Probe × Code n

chartCount : Nat → Nat
chartCount zero = zero
chartCount (suc zero) = 1
chartCount (suc (suc n)) = suc (chartCount n)

encode : ∀ {n} → Vec ℚ n → Code n
encode [] = tt
encode (a ∷ []) = probe (E.eisenstein a 0ℚ)
encode (a ∷ b ∷ xs) = probe (E.eisenstein a b) , encode xs

decode : ∀ {n} → Code n → Vec ℚ n
decode {zero} tt = []
decode {suc zero} p = E.realCoordinate (unprobe p) ∷ []
decode {suc (suc n)} (p , ps) =
  E.realCoordinate (unprobe p) ∷ E.omegaCoordinate (unprobe p) ∷ decode {n} ps

decodeEncode : ∀ {n} (xs : Vec ℚ n) → decode (encode xs) ≡ xs
decodeEncode [] = refl
decodeEncode (a ∷ []) rewrite unprobeProbe (E.eisenstein a 0ℚ) = refl
decodeEncode (a ∷ b ∷ xs)
  rewrite unprobeProbe (E.eisenstein a b) | decodeEncode xs = refl

encodeSeparates : ∀ {n} {xs ys : Vec ℚ n} → encode xs ≡ encode ys → xs ≡ ys
encodeSeparates {xs = xs} {ys = ys} eq =
  trans (sym (decodeEncode xs)) (trans (cong decode eq) (decodeEncode ys))

-- Exact common-mode raw reconstruction, distinct from quotient reconstruction.
RawCode : Nat → Set
RawCode n = ℚ × Code n

encodeRaw : ∀ {n} → Vec ℚ (suc n) → RawCode n
encodeRaw (a ∷ xs) = a , encode (differences a xs)

decodeRaw : ∀ {n} → RawCode n → Vec ℚ (suc n)
decodeRaw (a , code) = restore a (decode code)

rawRoundTrip : ∀ {n} (xs : Vec ℚ (suc n)) → decodeRaw (encodeRaw xs) ≡ xs
rawRoundTrip (a ∷ xs)
  rewrite decodeEncode (differences a xs) = restoreExact a xs

questions : (n : Nat) → Query.InquiryQuestionFamily (Vec ℚ n) ⊤
questions n = Query.inquiryQuestionFamily (λ _ → Vec ℚ n) (λ _ x → x)

identityFactorsThroughCharts : ∀ n →
  Query.FactorsThrough (questions n) encode tt
identityFactorsThroughCharts n =
  Query.factorsThrough decode (λ x → sym (decodeEncode x))

-- Existing generic operation-law transport instantiated on the actual codec.
reopening : (n : Nat) → F.CoarseFineReopening (Vec ℚ n)
reopening n = F.coarseFineReopening (Code n) ⊤ encode (λ _ → tt)
  (λ c _ → decode c) decodeEncode

module Operations (n : Nat) where
  module Laws = Transport.Transport (reopening n)

-- Literal arbitrary-length coefficient convolution. The shift is a cyclic
-- right rotation, so the i-th coefficient scales t^i times the second word.
addVec : ∀ {n} → Vec ℚ n → Vec ℚ n → Vec ℚ n
addVec [] [] = []
addVec (a ∷ as) (b ∷ bs) = (a + b) ∷ addVec as bs

scaleVec : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
scaleVec k [] = []
scaleVec k (x ∷ xs) = (k * x) ∷ scaleVec k xs

zeros : (n : Nat) → Vec ℚ n
zeros zero = []
zeros (suc n) = 0ℚ ∷ zeros n

lastFrom : ∀ {n} → ℚ → Vec ℚ n → ℚ
lastFrom a [] = a
lastFrom a (b ∷ bs) = lastFrom b bs

prefixFrom : ∀ {n} → ℚ → Vec ℚ n → Vec ℚ n
prefixFrom a [] = []
prefixFrom a (b ∷ bs) = a ∷ prefixFrom b bs

rotateRight : ∀ {n} → Vec ℚ (suc n) → Vec ℚ (suc n)
rotateRight (a ∷ xs) = lastFrom a xs ∷ prefixFrom a xs

convolveInto : ∀ {m n} → Vec ℚ m → Vec ℚ (suc n) → Vec ℚ (suc n)
convolveInto {n = n} [] ys = zeros (suc n)
convolveInto (a ∷ xs) ys =
  addVec (scaleVec a ys) (convolveInto xs (rotateRight ys))

rawMul : ∀ {n} → Vec ℚ (suc n) → Vec ℚ (suc n) → Vec ℚ (suc n)
rawMul = convolveInto

normalMul : ∀ {n} → Vec ℚ n → Vec ℚ n → Vec ℚ n
normalMul x y = chart (rawMul (section x) (section y))

encodedMul : ∀ {n} → Code n → Code n → Code n
encodedMul x y = encode (normalMul (decode x) (decode y))

encodedMulReadback : ∀ {n} (x y : Vec ℚ n) →
  decode (encodedMul (encode x) (encode y)) ≡ normalMul x y
encodedMulReadback x y
  rewrite decodeEncode x | decodeEncode y = decodeEncode (normalMul x y)

-- The n=3 case is the ORIGINAL source multiplication, not an independent
-- arbitrary-base blockwise product. Compare literal raw vector coordinates.
tripleVec : Source.Triple → Vec ℚ 3
tripleVec (Triple.triple a b c) = a ∷ b ∷ c ∷ []

mulThreeR : ∀ (a b c d e f : ℚ) →
  head (rawMul (a ∷ b ∷ c ∷ []) (d ∷ e ∷ f ∷ []))
  ≡ Triple.first (Source.mulRaw (Triple.triple a b c) (Triple.triple d e f))
mulThreeR = Solver.solve-∀

mulThreeW : ∀ (a b c d e f : ℚ) →
  head (tail (rawMul (a ∷ b ∷ c ∷ []) (d ∷ e ∷ f ∷ [])))
  ≡ Triple.second (Source.mulRaw (Triple.triple a b c) (Triple.triple d e f))
mulThreeW = Solver.solve-∀

mulThreeC : ∀ (a b c d e f : ℚ) →
  head (tail (tail (rawMul (a ∷ b ∷ c ∷ []) (d ∷ e ∷ f ∷ []))))
  ≡ Triple.third (Source.mulRaw (Triple.triple a b c) (Triple.triple d e f))
mulThreeC = Solver.solve-∀

rawMulThree : ∀ x y →
  rawMul (tripleVec x) (tripleVec y) ≡ tripleVec (Source.mulRaw x y)
rawMulThree (Triple.triple a b c) (Triple.triple d e f) =
  cong₂ _∷_ (mulThreeR a b c d e f)
    (cong₂ _∷_ (mulThreeW a b c d e f)
      (cong (_∷ []) (mulThreeC a b c d e f)))

-- Reconcile first-anchor (b-a,c-a) to the original last-anchor (a-c,b-c).
firstToLast : Vec ℚ 2 → E.Eisenstein
firstToLast (u ∷ v ∷ []) = E.eisenstein (0ℚ - v) (u - v)

firstToLastR : ∀ (a c : ℚ) → 0ℚ - (c - a) ≡ a - c
firstToLastR = Solver.solve-∀

firstToLastW : ∀ (a b c : ℚ) → (b - a) - (c - a) ≡ b - c
firstToLastW = Solver.solve-∀

threeChartCompatible : ∀ x → firstToLast (chart (tripleVec x)) ≡ Source.chart x
threeChartCompatible (Triple.triple a b c) =
  D.ext (firstToLastR a c) (firstToLastW a b c)

-- Native quotient multiplication congruence for arbitrary length is a
-- separate proof gate: the prose proof uses const convolution = const sum.
-- The implemented normalized product is total, not a claim of kernel-certified
-- ring laws for every n.
