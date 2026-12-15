module DASHI.Foundations.Base369CyclotomicPantsRefinementExact where

-- Original resolution, puncture and pants owners; no new digit carrier.
-- Arithmetic field/ring interpretation and rank proof in Portfolio92.
open import DASHI.Core.Prelude
open import Data.Vec using () renaming ([] to vnil; _∷_ to _vcons_)
import DASHI.Foundations.Base369BinaryTernaryRefinement as R
import DASHI.Foundations.TernaryThirteenFibrePunctureExact as P
import DASHI.Geometry.SSP369Ultrametric as U
import DASHI.Topology.TernaryCylinderPantsGeometryExact as C
import DASHI.Topology.TernaryPantsFrontierExact as F

cyclotomicResolution : Nat → R.Resolution23
cyclotomicResolution n = R.resolution23 1 n

cyclotomicSectorCount : (n : Nat) →
  R.sectorCount (cyclotomicResolution n) ≡ 2 * R.pow 3 n
cyclotomicSectorCount n = refl

cyclotomicRefinement : (n : Nat) →
  R.ternaryRefine (cyclotomicResolution n) ≡ cyclotomicResolution (suc n)
cyclotomicRefinement n = refl

digitValue : U.Digit369 → Nat
digitValue U.digit3 = 0
digitValue U.digit6 = 1
digitValue U.digit9 = 2

orientationValue : P.NonzeroTrit → Nat
orientationValue P.negativeNonzero = 0
orientationValue P.positiveNonzero = 1

evalFrom : ∀ {n} → Nat → U.Address n → Nat
evalFrom a vnil = a
evalFrom a (d vcons ds) = evalFrom (3 * a + digitValue d) ds

evalAppend : ∀ {n} (a : Nat) (ds : U.Address n) (d : U.Digit369) →
  evalFrom a (C.appendDigit ds d) ≡ 3 * evalFrom a ds + digitValue d
evalAppend a vnil d = refl
evalAppend a (x vcons xs) d = evalAppend (3 * a + digitValue x) xs d

OrientedAddress : Nat → Set
OrientedAddress n = P.NonzeroTrit × U.Address n

monomialIndex : ∀ {n} → OrientedAddress n → Nat
monomialIndex (s , ds) = evalFrom (orientationValue s) ds

refineZero : ∀ {n} → OrientedAddress n → OrientedAddress (suc n)
refineZero (s , ds) = s , C.appendDigit ds U.digit3

-- The +0 is kept explicit to avoid any imported arithmetic rewriting.
refineZeroIndex : ∀ {n} (a : OrientedAddress n) →
  monomialIndex (refineZero a) ≡ 3 * monomialIndex a + 0
refineZeroIndex (s , ds) = evalAppend (orientationValue s) ds U.digit3

splitLast : ∀ {n} → U.Address (suc n) → U.Address n × U.Digit369
splitLast {zero} (x vcons vnil) = vnil , x
splitLast {suc n} (x vcons xs) =
  (x vcons proj₁ (splitLast xs)) , proj₂ (splitLast xs)

splitAppend : ∀ {n} (ds : U.Address n) (d : U.Digit369) →
  splitLast (C.appendDigit ds d) ≡ (ds , d)
splitAppend vnil d = refl
splitAppend (x vcons xs) d rewrite splitAppend xs d = refl

appendSplit : ∀ {n} (ds : U.Address (suc n)) →
  C.appendDigit (proj₁ (splitLast ds)) (proj₂ (splitLast ds)) ≡ ds
appendSplit {zero} (x vcons vnil) = refl
appendSplit {suc n} (x vcons xs) rewrite appendSplit xs = refl

pantsZeroRefines : ∀ {n} (a : U.Address n) →
  F.addressToPantsPath (C.appendDigit a U.digit3) ≡
  F.appendSlot (F.addressToPantsPath a) C.slot3
pantsZeroRefines a = F.addressToPantsPathAppend a U.digit3

reopen : ∀ {n} → OrientedAddress (suc n) →
  OrientedAddress n × U.Digit369
reopen (s , ds) = (s , proj₁ (splitLast ds)) , proj₂ (splitLast ds)

reopenZero : ∀ {n} (a : OrientedAddress n) →
  reopen (refineZero a) ≡ (a , U.digit3)
reopenZero (s , ds) rewrite splitAppend ds U.digit3 = refl

reclose : ∀ {n} → OrientedAddress n × U.Digit369 →
  OrientedAddress (suc n)
reclose ((s , ds) , d) = s , C.appendDigit ds d

reopenReclose : ∀ {n} (a : OrientedAddress n × U.Digit369) →
  reopen (reclose a) ≡ a
reopenReclose ((s , ds) , d) rewrite splitAppend ds d = refl

recloseReopen : ∀ {n} (a : OrientedAddress (suc n)) →
  reclose (reopen a) ≡ a
recloseReopen (s , ds) rewrite appendSplit ds = refl

-- Portfolio95: dual monomial address for the actual socle pairing.
-- The dual label is not arithmetic inversion or a circle antipode.
flipOrientation : P.NonzeroTrit → P.NonzeroTrit
flipOrientation P.negativeNonzero = P.positiveNonzero
flipOrientation P.positiveNonzero = P.negativeNonzero

flipOrientationTwice : (s : P.NonzeroTrit) → flipOrientation (flipOrientation s) ≡ s
flipOrientationTwice P.negativeNonzero = refl
flipOrientationTwice P.positiveNonzero = refl

dualDigit : U.Digit369 → U.Digit369
dualDigit U.digit3 = U.digit9
dualDigit U.digit6 = U.digit6
dualDigit U.digit9 = U.digit3

dualDigitTwice : (d : U.Digit369) → dualDigit (dualDigit d) ≡ d
dualDigitTwice U.digit3 = refl
dualDigitTwice U.digit6 = refl
dualDigitTwice U.digit9 = refl

dualDigits : ∀ {n} → U.Address n → U.Address n
dualDigits vnil = vnil
dualDigits (d vcons ds) = dualDigit d vcons dualDigits ds

dualDigitsTwice : ∀ {n} (ds : U.Address n) → dualDigits (dualDigits ds) ≡ ds
dualDigitsTwice vnil = refl
dualDigitsTwice (d vcons ds) rewrite dualDigitTwice d | dualDigitsTwice ds = refl

dualAppend : ∀ {n} (ds : U.Address n) (d : U.Digit369) →
  dualDigits (C.appendDigit ds d) ≡ C.appendDigit (dualDigits ds) (dualDigit d)
dualAppend vnil d = refl
dualAppend (x vcons xs) d rewrite dualAppend xs d = refl

dualAddress : ∀ {n} → OrientedAddress n → OrientedAddress n
dualAddress (s , ds) = flipOrientation s , dualDigits ds

dualAddressTwice : ∀ {n} (a : OrientedAddress n) → dualAddress (dualAddress a) ≡ a
dualAddressTwice (s , ds) rewrite flipOrientationTwice s | dualDigitsTwice ds = refl

dualReclose : ∀ {n} (a : OrientedAddress n) (d : U.Digit369) →
  dualAddress (reclose (a , d)) ≡ reclose (dualAddress a , dualDigit d)
dualReclose (s , ds) d rewrite dualAppend ds d = refl

dualZeroRefine : ∀ {n} (a : OrientedAddress n) →
  dualAddress (refineZero a) ≡ reclose (dualAddress a , U.digit9)
dualZeroRefine (s , ds) rewrite dualAppend ds U.digit3 = refl
