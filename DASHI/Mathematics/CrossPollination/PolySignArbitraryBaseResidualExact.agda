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

-- Row k has entries y_(k-i). Starting at (y0,y[n-1],...,y1),
-- a right rotation advances k by one. This direct coefficient definition
-- makes both diagonal-shift laws structural at arbitrary length.
snoc : ∀ {n} → Vec ℚ n → ℚ → Vec ℚ (suc n)
snoc [] a = a ∷ []
snoc (x ∷ xs) a = x ∷ snoc xs a

reverse : ∀ {n} → Vec ℚ n → Vec ℚ n
reverse [] = []
reverse (x ∷ xs) = snoc (reverse xs) x

rowZero : ∀ {n} → Vec ℚ (suc n) → Vec ℚ (suc n)
rowZero (y ∷ ys) = y ∷ reverse ys

sum : ∀ {n} → Vec ℚ n → ℚ
sum [] = 0ℚ
sum (x ∷ xs) = x + sum xs

dot : ∀ {n} → Vec ℚ n → Vec ℚ n → ℚ
dot [] [] = 0ℚ
dot (x ∷ xs) (y ∷ ys) = x * y + dot xs ys

rows : ∀ {n} → (m : Nat) → Vec ℚ (suc n) → Vec ℚ (suc n) → Vec ℚ m
rows zero xs row = []
rows (suc m) xs row = dot xs row ∷ rows m xs (rotateRight row)

rawMul : ∀ {n} → Vec ℚ (suc n) → Vec ℚ (suc n) → Vec ℚ (suc n)
rawMul {n} xs ys = rows (suc n) xs (rowZero ys)

snocShift : ∀ {n} t (xs : Vec ℚ n) a →
  snoc (shift t xs) (a + t) ≡ shift t (snoc xs a)
snocShift t [] a = refl
snocShift t (x ∷ xs) a = cong ((x + t) ∷_) (snocShift t xs a)

reverseShift : ∀ {n} t (xs : Vec ℚ n) →
  reverse (shift t xs) ≡ shift t (reverse xs)
reverseShift t [] = refl
reverseShift t (x ∷ xs) =
  trans (cong (λ z → snoc z (x + t)) (reverseShift t xs))
        (snocShift t (reverse xs) x)

rowZeroShift : ∀ {n} t (xs : Vec ℚ (suc n)) →
  rowZero (shift t xs) ≡ shift t (rowZero xs)
rowZeroShift t (x ∷ xs) = cong ((x + t) ∷_) (reverseShift t xs)

lastShift : ∀ {n} a t (xs : Vec ℚ n) →
  lastFrom (a + t) (shift t xs) ≡ lastFrom a xs + t
lastShift a t [] = refl
lastShift a t (b ∷ bs) = lastShift b t bs

prefixShift : ∀ {n} a t (xs : Vec ℚ n) →
  prefixFrom (a + t) (shift t xs) ≡ shift t (prefixFrom a xs)
prefixShift a t [] = refl
prefixShift a t (b ∷ bs) = cong ((a + t) ∷_) (prefixShift b t bs)

rotateShift : ∀ {n} t (xs : Vec ℚ (suc n)) →
  rotateRight (shift t xs) ≡ shift t (rotateRight xs)
rotateShift t (a ∷ xs) =
  cong₂ _∷_ (lastShift a t xs) (prefixShift a t xs)

sumBase : ∀ (a : ℚ) → 0ℚ + a ≡ a + 0ℚ
sumBase = Solver.solve-∀

sumReassoc : ∀ (a b c : ℚ) → (a + b) + c ≡ a + (b + c)
sumReassoc = Solver.solve-∀

sumCommute : ∀ (a b : ℚ) → a + b ≡ b + a
sumCommute = Solver.solve-∀

prefixLastSum : ∀ {n} a (xs : Vec ℚ n) →
  sum (prefixFrom a xs) + lastFrom a xs ≡ a + sum xs
prefixLastSum a [] = sumBase a
prefixLastSum a (b ∷ bs) =
  trans (sumReassoc a (sum (prefixFrom b bs)) (lastFrom b bs))
        (cong (a +_) (prefixLastSum b bs))

sumRotate : ∀ {n} (xs : Vec ℚ (suc n)) →
  sum (rotateRight xs) ≡ sum xs
sumRotate (a ∷ xs) =
  trans (sumCommute (lastFrom a xs) (sum (prefixFrom a xs)))
        (prefixLastSum a xs)

dotBase : ∀ (t : ℚ) → 0ℚ ≡ 0ℚ + t * 0ℚ
dotBase = Solver.solve-∀

dotLeftScalar : ∀ (a b d t s : ℚ) →
  (a + t) * b + (d + t * s) ≡ (a * b + d) + t * (b + s)
dotLeftScalar = Solver.solve-∀

dotRightScalar : ∀ (a b d t s : ℚ) →
  a * (b + t) + (d + t * s) ≡ (a * b + d) + t * (a + s)
dotRightScalar = Solver.solve-∀

dotShiftLeft : ∀ {n} t (xs ys : Vec ℚ n) →
  dot (shift t xs) ys ≡ dot xs ys + t * sum ys
dotShiftLeft t [] [] = dotBase t
dotShiftLeft t (a ∷ as) (b ∷ bs) =
  trans (cong (((a + t) * b) +_) (dotShiftLeft t as bs))
        (dotLeftScalar a b (dot as bs) t (sum bs))

dotShiftRight : ∀ {n} t (xs ys : Vec ℚ n) →
  dot xs (shift t ys) ≡ dot xs ys + t * sum xs
dotShiftRight t [] [] = dotBase t
dotShiftRight t (a ∷ as) (b ∷ bs) =
  trans (cong ((a * (b + t)) +_) (dotShiftRight t as bs))
        (dotRightScalar a b (dot as bs) t (sum as))

rowsShiftLeft : ∀ {n} m t (xs row : Vec ℚ (suc n)) →
  rows m (shift t xs) row ≡ shift (t * sum row) (rows m xs row)
rowsShiftLeft zero t xs row = refl
rowsShiftLeft (suc m) t xs row =
  cong₂ _∷_ (dotShiftLeft t xs row)
    (trans (rowsShiftLeft m t xs (rotateRight row))
      (cong (λ s → shift (t * s) (rows m xs (rotateRight row))) (sumRotate row)))

rowsShiftRight : ∀ {n} m t (xs row : Vec ℚ (suc n)) →
  rows m xs (shift t row) ≡ shift (t * sum xs) (rows m xs row)
rowsShiftRight zero t xs row = refl
rowsShiftRight (suc m) t xs row =
  cong₂ _∷_ (dotShiftRight t xs row)
    (trans (cong (rows m xs) (rotateShift t row))
           (rowsShiftRight m t xs (rotateRight row)))

rawMulShiftLeft : ∀ {n} t (xs ys : Vec ℚ (suc n)) →
  rawMul (shift t xs) ys ≡ shift (t * sum (rowZero ys)) (rawMul xs ys)
rawMulShiftLeft {n} t xs ys = rowsShiftLeft (suc n) t xs (rowZero ys)

rawMulShiftRight : ∀ {n} t (xs ys : Vec ℚ (suc n)) →
  rawMul xs (shift t ys) ≡ shift (t * sum xs) (rawMul xs ys)
rawMulShiftRight {n} t xs ys =
  trans (cong (rows (suc n) xs) (rowZeroShift t ys))
        (rowsShiftRight (suc n) t xs (rowZero ys))

chartMulShiftLeft : ∀ {n} t (xs ys : Vec ℚ (suc n)) →
  chart (rawMul (shift t xs) ys) ≡ chart (rawMul xs ys)
chartMulShiftLeft t xs ys =
  trans (cong chart (rawMulShiftLeft t xs ys))
        (chartShift (t * sum (rowZero ys)) (rawMul xs ys))

chartMulShiftRight : ∀ {n} t (xs ys : Vec ℚ (suc n)) →
  chart (rawMul xs (shift t ys)) ≡ chart (rawMul xs ys)
chartMulShiftRight t xs ys =
  trans (cong chart (rawMulShiftRight t xs ys))
        (chartShift (t * sum xs) (rawMul xs ys))

chartMulShiftBoth : ∀ {n} t s (xs ys : Vec ℚ (suc n)) →
  chart (rawMul (shift t xs) (shift s ys)) ≡ chart (rawMul xs ys)
chartMulShiftBoth t s xs ys =
  trans (chartMulShiftLeft t xs (shift s ys)) (chartMulShiftRight s xs ys)

-- Full congruence on the original diagonal-translation equivalence, not
-- merely equality for canonical representatives.
chartMulCongruence : ∀ {n} (a b c d : ℚ) (xs ys us vs : Vec ℚ n) →
  chart (a ∷ xs) ≡ chart (b ∷ ys) →
  chart (c ∷ us) ≡ chart (d ∷ vs) →
  chart (rawMul (a ∷ xs) (c ∷ us)) ≡ chart (rawMul (b ∷ ys) (d ∷ vs))
chartMulCongruence a b c d xs ys us vs ex ey =
  trans (sym (chartMulShiftBoth (b - a) (d - c) (a ∷ xs) (c ∷ us)))
    (cong chart (cong₂ rawMul
      (chartKernel a b xs ys ex) (chartKernel c d us vs ey)))

differenceAddScalar : ∀ (x y a b : ℚ) →
  (x + y) - (a + b) ≡ (x - a) + (y - b)
differenceAddScalar = Solver.solve-∀

differenceAdd : ∀ {n} a b (xs ys : Vec ℚ n) →
  differences (a + b) (addVec xs ys) ≡ addVec (differences a xs) (differences b ys)
differenceAdd a b [] [] = refl
differenceAdd a b (x ∷ xs) (y ∷ ys) =
  cong₂ _∷_ (differenceAddScalar x y a b) (differenceAdd a b xs ys)

chartAdd : ∀ {n} (xs ys : Vec ℚ (suc n)) →
  chart (addVec xs ys) ≡ addVec (chart xs) (chart ys)
chartAdd (a ∷ xs) (b ∷ ys) = differenceAdd a b xs ys


normalMul : ∀ {n} → Vec ℚ n → Vec ℚ n → Vec ℚ n
normalMul x y = chart (rawMul (section x) (section y))

normalMulRawParity : ∀ {n} (xs ys : Vec ℚ (suc n)) →
  normalMul (chart xs) (chart ys) ≡ chart (rawMul xs ys)
normalMulRawParity (a ∷ xs) (b ∷ ys) =
  chartMulCongruence 0ℚ a 0ℚ b
    (chart (a ∷ xs)) xs (chart (b ∷ ys)) ys
    (sectionExact (chart (a ∷ xs))) (sectionExact (chart (b ∷ ys)))

encodedMul : ∀ {n} → Code n → Code n → Code n
encodedMul {n} x y = encode (normalMul (decode {n} x) (decode {n} y))

encodedMulReadback : ∀ {n} (x y : Vec ℚ n) →
  decode (encodedMul {n} (encode x) (encode y)) ≡ normalMul x y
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
      (cong (λ z → z ∷ []) (mulThreeC a b c d e f)))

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

-- The arbitrary-length diagonal-shift and quotient-operation congruence
-- proof bodies are now written above. Generic raw cyclic associativity and
-- the native full ring instance remain separate from this transport; the
-- mathematical quotient-ring identification is classical. Kernel pending.
