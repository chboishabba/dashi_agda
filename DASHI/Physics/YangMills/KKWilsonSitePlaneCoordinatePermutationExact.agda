module DASHI.Physics.YangMills.KKWilsonSitePlaneCoordinatePermutationExact where

-- Literal shared-link enumeration in the original base/upper/vertical
-- order. Produce a real donor LinkPermutation by stable sector sorting.
-- No assumed arbitrary permutation, independent new link variables,
-- or quotient that forgets the fifth winding.
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
import Agda.Builtin.List as L
open import Data.Nat using (_≤_)
import Data.Nat.Properties as NP
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Data.Vec.Base using (Vec; []; _∷_; map)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym; subst)
open import DASHI.Foundations.RealAnalysisAxioms using (ℝ)
import DASHI.Physics.YangMills.YMClayFiniteProductHaarPermutationExact as P
import DASHI.Physics.YangMills.KKWilsonSideFourSitePlaneSupportExact as S
import DASHI.Physics.YangMills.KKWilsonSideFourOriginalTimeReflectionExact as R
import DASHI.Physics.YangMills.KKWilsonSharedPeriodicFibreExact as KK
import DASHI.Physics.YangMills.KKAdmittedSharedPeriodicFibreExact as Adm
import DASHI.Physics.YangMills.BalabanPeriodicTorus4Carrier as T
import DASHI.Physics.YangMills.YMClayNativePositiveBondEnumerationVectorExact as C
import DASHI.Physics.YangMills.SUNMatrixCarrier as SUN
import DASHI.Physics.YangMills.YMClaySUNMatrixWilsonTraceGaugeExact as Trace
import DASHI.Physics.YangMills.YMClayStrictPositiveRealExponentialCoreExact as Exp
import DASHI.Physics.YangMills.CompactLieAnalyticPackage as Haar

-- Existing donor permutation constructors, with their literal inverse.
inverse : ∀ {n} → P.LinkPermutation n → P.LinkPermutation n
inverse P.identity = P.identity
inverse (P.compose p q) = P.compose (inverse q) (inverse p)
inverse (P.fixHead p) = P.fixHead (inverse p)
inverse P.swapHead = P.swapHead

undo : ∀ {A : Set} {n} (p : P.LinkPermutation n) (xs : Vec A n) →
  P.permuteLinks (inverse p) (P.permuteLinks p xs) ≡ xs
undo P.identity xs = refl
undo (P.compose p q) xs =
  trans (cong (P.permuteLinks (inverse q)) (undo p (P.permuteLinks q xs))) (undo q xs)
undo (P.fixHead p) (x ∷ xs) = cong (x ∷_) (undo p xs)
undo P.swapHead (x ∷ y ∷ xs) = refl

inverseInvolutive : ∀ {n} (p : P.LinkPermutation n) → inverse (inverse p) ≡ p
inverseInvolutive P.identity = refl
inverseInvolutive (P.compose p q) =
  cong₂ P.compose (inverseInvolutive p) (inverseInvolutive q)
inverseInvolutive (P.fixHead p) = cong P.fixHead (inverseInvolutive p)
inverseInvolutive P.swapHead = refl

redo : ∀ {A : Set} {n} (p : P.LinkPermutation n) (xs : Vec A n) →
  P.permuteLinks p (P.permuteLinks (inverse p) xs) ≡ xs
redo p xs = trans (cong (λ q → P.permuteLinks q (P.permuteLinks (inverse p) xs))
  (sym (inverseInvolutive p))) (undo (inverse p) xs)

mapPermute : ∀ {A B : Set} {n} (f : A → B) (p : P.LinkPermutation n) (xs : Vec A n) →
  map f (P.permuteLinks p xs) ≡ P.permuteLinks p (map f xs)
mapPermute f P.identity xs = refl
mapPermute f (P.compose p q) xs = trans (mapPermute f p (P.permuteLinks q xs))
  (cong (P.permuteLinks p) (mapPermute f q xs))
mapPermute f (P.fixHead p) (x ∷ xs) = cong (f x ∷_) (mapPermute f p xs)
mapPermute f P.swapHead (x ∷ y ∷ xs) = refl

-- A stable finite sort, but its output is a proof-language permutation
-- rather than a new coordinate list with an assumed equality.
module Sort {A : Set} (rank : A → Nat) where
  data All (Q : A → Set) : ∀ {n} → Vec A n → Set where
    nil : All Q []
    cons : ∀ {n x} {xs : Vec A n} → Q x → All Q xs → All Q (x ∷ xs)

  data Ordered : ∀ {n} → Vec A n → Set where
    empty : Ordered []
    front : ∀ {n x} {xs : Vec A n} →
      All (λ y → rank x ≤ rank y) xs → Ordered xs → Ordered (x ∷ xs)

  allMap : ∀ {Q R : A → Set} {n} {xs : Vec A n} →
    (∀ x → Q x → R x) → All Q xs → All R xs
  allMap f nil = nil
  allMap f (cons {x = x} px ps) = cons (f x px) (allMap f ps)

  allPermute : ∀ {Q : A → Set} {n} (p : P.LinkPermutation n)
    {xs : Vec A n} → All Q xs → All Q (P.permuteLinks p xs)
  allPermute P.identity ps = ps
  allPermute (P.compose p q) ps = allPermute p (allPermute q ps)
  allPermute (P.fixHead p) (cons px ps) = cons px (allPermute p ps)
  allPermute P.swapHead (cons px (cons py ps)) = cons py (cons px ps)

  insert : ∀ {n} → A → Vec A n → P.LinkPermutation (suc n)
  insert x [] = P.identity
  insert x (y ∷ ys) with NP._≤?_ (rank x) (rank y)
  ... | yes p = P.identity
  ... | no p = P.compose (P.fixHead (insert x ys)) P.swapHead

  otherOrder : (a b : Nat) → (a ≤ b → ⊥) → b ≤ a
  otherOrder a b noAB with NP.≤-total a b
  ... | inj₁ ab = ⊥-elim (noAB ab)
  ... | inj₂ ba = ba

  insertOrdered : ∀ {n} (x : A) (ys : Vec A n) → Ordered ys →
    Ordered (P.permuteLinks (insert x ys) (x ∷ ys))
  insertOrdered x [] empty = front nil empty
  insertOrdered x (y ∷ ys) (front allY orderedY) with NP._≤?_ (rank x) (rank y)
  ... | yes p = front (cons p (allMap (λ z yz → NP.≤-trans p yz) allY))
    (front allY orderedY)
  ... | no p = front
    (allPermute (insert x ys) (cons (otherOrder (rank x) (rank y) p) allY))
    (insertOrdered x ys orderedY)

  sort : ∀ {n} → Vec A n → P.LinkPermutation n
  sort [] = P.identity
  sort (x ∷ xs) = P.compose
    (insert x (P.permuteLinks (sort xs) xs)) (P.fixHead (sort xs))

  sorted : ∀ {n} (xs : Vec A n) → Ordered (P.permuteLinks (sort xs) xs)
  sorted [] = empty
  sorted (x ∷ xs) = insertOrdered x (P.permuteLinks (sort xs) xs) (sorted xs)

append : ∀ {A : Set} {m n} → Vec A m → Vec A n → Vec A (m + n)
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

mapAppend : ∀ {A B : Set} {m n} (f : A → B) (xs : Vec A m) (ys : Vec A n) →
  map f (append xs ys) ≡ append (map f xs) (map f ys)
mapAppend f [] ys = refl
mapAppend f (x ∷ xs) ys = cong (f x ∷_) (mapAppend f xs ys)

mapValues : ∀ {A B D : Set} (xs : L.List A) (f : A → B) (g : B → D) →
  map g (C.listValues xs f) ≡ C.listValues xs (λ a → g (f a))
mapValues L.[] f g = refl
mapValues (L._∷_ x xs) f g = cong (g (f x) ∷_) (mapValues xs f g)

module _
  {Matrix Complex : Set} {N : Nat}
  (theory : SUN.CertifiedSUNMatrixTheory N Matrix Complex)
  (traceData : Trace.SUNMatrixRealTrace {Scalar = ℝ} theory)
  (exponential : Exp.StrictPositiveRealExponential) (k : Nat) where

  module K = KK theory traceData exponential 3 k
  module M = R theory traceData exponential k
  open K using (Link; Links; Layer; Site; baseCount; upperCount; verticalCount)
  open K.Links using (horizontal; vertical)

  data Label : Set where
    h : Layer → T.PositiveBond 4 → Label
    v : Layer → Site → Label

  Count : Nat
  Count = baseCount + (upperCount + verticalCount)

  sector : Label → S.Sector
  sector (h y b) = S.bondSector b
  sector (v y x) = S.spatialSector (S.timeOf x)

  rank : Label → Nat
  rank l with sector l
  ... | S.boundary = 0
  ... | S.positive = 1
  ... | S.negative = 2

  module O = Sort rank

  baseLabels : Vec Label baseCount
  baseLabels = C.encodeField (C.originalPositiveBondFinite 4) (h T.zeroᵢ)

  upperLabels : Vec Label upperCount
  upperLabels = C.encodeField K.upperFinite (λ { (T.pair y b) → h (T.sucᵢ y) b })

  verticalLabels : Vec Label verticalCount
  verticalLabels = C.encodeField K.verticalFinite (λ { (T.pair y x) → v y x })

  labels : Vec Label Count
  labels = append baseLabels (append upperLabels verticalLabels)

  permutation : P.LinkPermutation Count
  permutation = O.sort labels

  sectorLabels : Vec Label Count
  sectorLabels = P.permuteLinks permutation labels

  orderedSectors : O.Ordered sectorLabels
  orderedSectors = O.sorted labels

  read : Links → Label → Link
  read U (h y b) = horizontal U y b
  read U (v y x) = vertical U y x

  encode : Links → Vec Link Count
  encode U = append (C.encodeOriginalBonds 4 (horizontal U T.zeroᵢ))
    (append (K.encodeUpper (K.split U)) (K.encodeVertical (K.split U)))

  encodeLabels : (U : Links) → map (read U) labels ≡ encode U
  encodeLabels U = trans (mapAppend (read U) baseLabels (append upperLabels verticalLabels))
    (cong₂ append
      (mapValues (T.elements (C.originalPositiveBondFinite 4)) (h T.zeroᵢ) (read U))
      (trans (mapAppend (read U) upperLabels verticalLabels)
        (cong₂ append
          (mapValues (T.elements K.upperFinite) (λ { (T.pair y b) → h (T.sucᵢ y) b }) (read U))
          (mapValues (T.elements K.verticalFinite) (λ { (T.pair y x) → v y x }) (read U)))))

  sectorEncode : Links → Vec Link Count
  sectorEncode U = P.permuteLinks permutation (encode U)

  sectorRead : (U : Links) → map (read U) sectorLabels ≡ sectorEncode U
  sectorRead U = trans (mapPermute (read U) permutation labels)
    (cong (P.permuteLinks permutation) (encodeLabels U))

  recoverOrder : (U : Links) → P.permuteLinks (inverse permutation) (sectorEncode U) ≡ encode U
  recoverOrder U = undo permutation (encode U)

  -- Actual reflection label and inversion, directly matching R445
  -- and the existing mixed plaquette word transport.
  mirrorLabel : Label → Label
  mirrorLabel (h y (T.pair x T.zeroᵢ)) = h y (T.pair (M.reversedOrigin x) T.zeroᵢ)
  mirrorLabel (h y (T.pair x (T.sucᵢ a))) = h y (T.pair (M.mirrorSite x) (T.sucᵢ a))
  mirrorLabel (v y x) = v y (M.mirrorSite x)

  temporal : Label → Bool
  temporal (h y (T.pair x T.zeroᵢ)) = true
  temporal (h y (T.pair x (T.sucᵢ a))) = false
  temporal (v y x) = false

  invertIf : Bool → Link → Link
  invertIf true = K.inv
  invertIf false x = x

  mirrorRead : (U : Links) (l : Label) →
    read (M.mirror U) l ≡ invertIf (temporal l) (read U (mirrorLabel l))
  mirrorRead U (h y (T.pair x T.zeroᵢ)) = refl
  mirrorRead U (h y (T.pair x (T.sucᵢ a))) = refl
  mirrorRead U (v y x) = refl

  mirrorLabelInvolutive : (l : Label) → mirrorLabel (mirrorLabel l) ≡ l
  mirrorLabelInvolutive (h y (T.pair x T.zeroᵢ)) =
    cong (λ z → h y (T.pair z T.zeroᵢ)) (M.reversedOriginInvolution x)
  mirrorLabelInvolutive (h y (T.pair x (T.sucᵢ a))) =
    cong (λ z → h y (T.pair z (T.sucᵢ a))) (M.siteInvolution x)
  mirrorLabelInvolutive (v y x) = cong (v y) (M.siteInvolution x)

  mirrorSector : (l : Label) → sector (mirrorLabel l) ≡ S.reverseSector (sector l)
  mirrorSector (h y (T.pair x T.zeroᵢ)) = S.temporalReflect x
  mirrorSector (h y (T.pair x (T.sucᵢ a))) = S.spatialReflect x
  mirrorSector (v y x) = S.spatialReflect x

  inversionMask : Vec Bool Count
  inversionMask = map temporal sectorLabels

  reflectedLabels : Vec Label Count
  reflectedLabels = map mirrorLabel sectorLabels

  reflectedValues : ∀ {n} → Links → Vec Label n → Vec Link n
  reflectedValues U [] = []
  reflectedValues U (l ∷ ls) = invertIf (temporal l) (read U (mirrorLabel l)) ∷ reflectedValues U ls

  reflectedRead : ∀ {n} (U : Links) (ls : Vec Label n) →
    map (read (M.mirror U)) ls ≡ reflectedValues U ls
  reflectedRead U [] = refl
  reflectedRead U (l ∷ ls) = cong₂ _∷_ (mirrorRead U l) (reflectedRead U ls)

  reflectedSectorRead : (U : Links) → sectorEncode (M.mirror U) ≡ reflectedValues U sectorLabels
  reflectedSectorRead U = trans (sym (sectorRead (M.mirror U))) (reflectedRead U sectorLabels)
