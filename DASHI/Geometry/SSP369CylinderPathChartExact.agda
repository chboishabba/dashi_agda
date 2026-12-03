module DASHI.Geometry.SSP369CylinderPathChartExact where

-- Exact public path address chart. Reuse the actual SSP369 prefix,
-- pants frontier, recursive radix hypervoxel and SSP grid edge.
-- Labels 3/6/9 index low/mid/high in this declared chart only.
-- No physical or periodic operator identification by cardinality.
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Empty using (⊥)
import DASHI.Geometry.SSP369Ultrametric as U
import DASHI.Topology.TernaryCylinderPantsGeometryExact as B
import DASHI.Topology.TernaryPantsFrontierExact as P
import DASHI.Foundations.RecursiveRadixHypervoxel as H
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Foundations.Base369Ternary27HypervoxelFabricGeometryExact as G
import DASHI.Reasoning.Trialectic369RubikRefinementExact as R

digitAxis : U.Digit369 → H.Axis3
digitAxis U.digit3 = H.axis-low
digitAxis U.digit6 = H.axis-mid
digitAxis U.digit9 = H.axis-high

axisDigit : H.Axis3 → U.Digit369
axisDigit H.axis-low = U.digit3
axisDigit H.axis-mid = U.digit6
axisDigit H.axis-high = U.digit9

digitAxisBack : ∀ d → axisDigit (digitAxis d) ≡ d
digitAxisBack U.digit3 = refl
digitAxisBack U.digit6 = refl
digitAxisBack U.digit9 = refl

axisDigitBack : ∀ a → digitAxis (axisDigit a) ≡ a
axisDigitBack H.axis-low = refl
axisDigitBack H.axis-mid = refl
axisDigitBack H.axis-high = refl

axisIndex : H.Axis3 → Fin 3
axisIndex H.axis-low = fzero
axisIndex H.axis-mid = fsuc fzero
axisIndex H.axis-high = fsuc (fsuc fzero)

indexAxis : Fin 3 → H.Axis3
indexAxis fzero = H.axis-low
indexAxis (fsuc fzero) = H.axis-mid
indexAxis (fsuc (fsuc fzero)) = H.axis-high
indexAxis (fsuc (fsuc (fsuc ())))

axisIndexBack : ∀ a → indexAxis (axisIndex a) ≡ a
axisIndexBack H.axis-low = refl
axisIndexBack H.axis-mid = refl
axisIndexBack H.axis-high = refl

indexAxisBack : ∀ i → axisIndex (indexAxis i) ≡ i
indexAxisBack fzero = refl
indexAxisBack (fsuc fzero) = refl
indexAxisBack (fsuc (fsuc fzero)) = refl
indexAxisBack (fsuc (fsuc (fsuc ())))

oneBlock : H.Axis3 → H.AxisBlock 1
oneBlock a = H.block-cons a H.block-root

-- Native snoc representation already owned by RecursiveRadixHypervoxel.
prependAxis : ∀ {n} → H.Axis3 → H.TernaryAddress 1 n →
  H.TernaryAddress 1 (suc n)
prependAxis a H.address-root = H.address-refine H.address-root (oneBlock a)
prependAxis a (H.address-refine p b) = H.address-refine (prependAxis a p) b

toRadix : ∀ {n} → U.Address n → H.TernaryAddress 1 n
toRadix [] = H.address-root
toRadix (d ∷ ds) = prependAxis (digitAxis d) (toRadix ds)

fromRadix : ∀ {n} → H.TernaryAddress 1 n → U.Address n
fromRadix H.address-root = []
fromRadix (H.address-refine p (H.block-cons a H.block-root)) =
  B.appendDigit (fromRadix p) (axisDigit a)

fromPrepend : ∀ {n} a (p : H.TernaryAddress 1 n) →
  fromRadix (prependAxis a p) ≡ axisDigit a ∷ fromRadix p
fromPrepend a H.address-root = refl
fromPrepend a (H.address-refine p (H.block-cons b H.block-root))
  rewrite fromPrepend a p = refl

toAppend : ∀ {n} (p : U.Address n) d →
  toRadix (B.appendDigit p d) ≡ H.address-refine (toRadix p) (oneBlock (digitAxis d))
toAppend [] d = refl
toAppend (a ∷ p) d rewrite toAppend p d = refl

addressRoundTrip : ∀ {n} (p : U.Address n) → fromRadix (toRadix p) ≡ p
addressRoundTrip [] = refl
addressRoundTrip (d ∷ p)
  rewrite fromPrepend (digitAxis d) (toRadix p)
        | digitAxisBack d | addressRoundTrip p = refl

radixRoundTrip : ∀ {n} (p : H.TernaryAddress 1 n) → toRadix (fromRadix p) ≡ p
radixRoundTrip H.address-root = refl
radixRoundTrip (H.address-refine p (H.block-cons a H.block-root))
  rewrite toAppend (fromRadix p) (axisDigit a)
        | radixRoundTrip p | axisDigitBack a = refl

coarsenAppend : ∀ {n} (p : U.Address n) d →
  H.coarsen (toRadix (B.appendDigit p d)) ≡ toRadix p
coarsenAppend p d rewrite toAppend p d = refl

-- Reuse the actual pants frontier conversion, not a second path type.
pantsToRadix : ∀ {n} → P.PantsPath n → H.TernaryAddress 1 n
pantsToRadix p = toRadix (P.pantsPathToAddress p)

pantsAppend : ∀ {n} (p : P.PantsPath n) s →
  pantsToRadix (P.appendSlot p s) ≡
    H.address-refine (pantsToRadix p) (oneBlock (digitAxis (B.digitOfSlot s)))
pantsAppend p s rewrite P.pantsPathToAddressAppend p s =
  toAppend (P.pantsPathToAddress p) (B.digitOfSlot s)

-- The original grid has four directed one-axis edges. In particular
-- 0->2 is not admitted as a periodic wrap edge.
data IndexStep : Fin 3 → Fin 3 → Set where
  lowMid : IndexStep fzero (fsuc fzero)
  midLow : IndexStep (fsuc fzero) fzero
  midHigh : IndexStep (fsuc fzero) (fsuc (fsuc fzero))
  highMid : IndexStep (fsuc (fsuc fzero)) (fsuc fzero)

tritIndex : S.SSPTrit → Fin 3
tritIndex t = axisIndex (R.tritToAxis3 t)

gridToIndex : ∀ {a b} → G.TritGridStep a b → IndexStep (tritIndex a) (tritIndex b)
gridToIndex G.negToZero = lowMid
gridToIndex G.zeroToNeg = midLow
gridToIndex G.zeroToPos = midHigh
gridToIndex G.posToZero = highMid

indexToGrid : ∀ {i j} → IndexStep i j →
  G.TritGridStep (R.axis3ToTrit (indexAxis i)) (R.axis3ToTrit (indexAxis j))
indexToGrid lowMid = G.negToZero
indexToGrid midLow = G.zeroToNeg
indexToGrid midHigh = G.zeroToPos
indexToGrid highMid = G.posToZero

noWrap : IndexStep fzero (fsuc (fsuc fzero)) → ⊥
noWrap ()
