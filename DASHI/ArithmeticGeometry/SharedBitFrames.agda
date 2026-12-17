module DASHI.ArithmeticGeometry.SharedBitFrames where

-- DASHI extension. Restricted coordinate flags for the common-bit question in
-- https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/main/research/intrinsic-comparison/alphabet-descent.md §6.
-- No claim about arbitrary harmonic flags or arithmetic heights.
open import Agda.Builtin.Equality
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Unit using (⊤)
import DASHI.Core.CoarseFineRelativeFibreExact as F
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.KernelRenormalization as RG
import DASHI.Reasoning.TypedHyperfabricCore as H

data Bit : Set where lo hi : Bit
data Frame : Set where ab ac ad : Frame
data Axis : Set where a b c d : Axis
record Pair (A : Set) : Set where
  constructor pair
  field fst snd : A
open Pair

Word : Set
Word = Pair (Pair Bit)

chart : Frame → Word → Word
chart ab x = x
chart ac (pair (pair i j) (pair k l)) = pair (pair i k) (pair j l)
chart ad (pair (pair i j) (pair k l)) = pair (pair i l) (pair j k)

decode : Frame → Word → Word
decode ab x = x
decode ac x = chart ac x
decode ad (pair (pair i l) (pair j k)) = pair (pair i j) (pair k l)

back : (f : Frame) (x : Word) → decode f (chart f x) ≡ x
back ab x = refl
back ac x = refl
back ad x = refl

reopening : Frame → F.CoarseFineReopening Word
reopening f = F.coarseFineReopening (Pair Bit) (Pair Bit)
  (λ x → fst (chart f x)) (λ x → snd (chart f x))
  (λ u v → decode f (pair u v)) (back f)

readBit : Axis → Word → Bit
readBit a x = fst (fst x)
readBit b x = snd (fst x)
readBit c x = fst (snd x)
readBit d x = snd (snd x)

fabric : H.TypedHyperfabric Frame Axis
fabric = record
  { vertexStalk = λ _ → Word
  ; edgeStalk = λ _ → Bit
  ; incidence = λ _ _ → ⊤
  ; restrict = λ {f} {i} _ x → readBit i (decode f x)
  ; edgeProvenance = λ _ → []
  ; edgeSalience = λ _ → 1
  ; fabricLabel = "three pairings over four labelled bits" }

sectionFor : Word → H.GlobalSection fabric
sectionFor x = record
  { vertexValue = λ f → chart f x
  ; edgeValue = λ i → readBit i x
  ; compatible = λ {f} {i} _ → agree f i (back f x)
  ; sectionReceipt = "physical bit equality after decoding" }
  where
  agree : (f : Frame) (i : Axis) {y : Word} → y ≡ x → readBit i y ≡ readBit i x
  agree f i refl = refl

mapPair : {A : Set} → (A → A) → Pair A → Pair A
mapPair u x = pair (u (fst x)) (u (snd x))

square : (f : Frame) (u : Bit → Bit) →
  RG.StrictRenormalizationSquare (mapPair (mapPair u)) (mapPair u)
    (F.coarse (reopening f))
square ab u = record { commutes = λ x → refl }
square ac u = record { commutes = λ x → refl }
square ad u = record { commutes = λ x → refl }

descent : (f : Frame) {Y : Set} (v : Pair Bit → Y) →
  C.FibreConstantFor (F.coarse (reopening f)) (λ x → v (F.coarse (reopening f) x))
descent f v x y eq = liftEq eq
  where
  liftEq : {s t : Pair Bit} → s ≡ t → v s ≡ v t
  liftEq refl = refl
