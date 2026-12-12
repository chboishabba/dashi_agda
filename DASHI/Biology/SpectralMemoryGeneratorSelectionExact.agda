module DASHI.Biology.SpectralMemoryGeneratorSelectionExact where

open import DASHI.Core.Prelude using (_≡_; refl; cong; Bool; true; false)
import DASHI.Biology.SpectralMemoryAttributionExact as Attr

-- Johl Brown rotational memory proposal; DASHI source-masked selection.
-- The finite word-level law does not claim floating FFT or gradient parity.
data EdgeRole (G R : Set) : Set where
  tied : G → EdgeRole G R
  replacement : R → EdgeRole G R
  absent : EdgeRole G R

weight : {G R W : Set} → W → (G → W) → (R → W) → EdgeRole G R → W
weight zero g r (tied i) = g i
weight zero g r (replacement i) = r i
weight zero g r absent = zero

replacementIndependent : {G R W : Set} (zero : W) (g h : G → W)
  (r : R → W) (i : R) →
  weight zero g r (replacement i) ≡ weight zero h r (replacement i)
replacementIndependent zero g h r i = refl

absentIndependent : {G R W : Set} (zero : W) (g h : G → W)
  (r s : R → W) → weight zero g r absent ≡ weight zero h s absent
absentIndependent zero g h r s = refl

tiedUpdate : {G R W : Set} (zero : W) (g h : G → W)
  (r : R → W) (i : G) → g i ≡ h i →
  weight zero g r (tied i) ≡ weight zero h r (tied i)
tiedUpdate zero g h r i eq = eq

record Envelope {G R W : Set} (Allowed : W → Set) (zero : W)
    (g : G → W) (r : R → W) : Set where
  field
    zeroAllowed : Allowed zero
    generatorAllowed : (i : G) → Allowed (g i)
    replacementAllowed : (i : R) → Allowed (r i)

selectionPreservesEnvelope : {G R W : Set} {Allowed : W → Set}
  {zero : W} {g : G → W} {r : R → W} →
  Envelope Allowed zero g r → (e : EdgeRole G R) →
  Allowed (weight zero g r e)
selectionPreservesEnvelope p (tied i) = Envelope.generatorAllowed p i
selectionPreservesEnvelope p (replacement i) = Envelope.replacementAllowed p i
selectionPreservesEnvelope p absent = Envelope.zeroAllowed p

selectionKeepsAttribution : {S W : Set} (f : S → W)
  (x : Attr.AttributedFibre S) →
  Attr.provenance (Attr.rechart f x) ≡ Attr.provenance x
selectionKeepsAttribution = Attr.rechartKeepsProvenance
