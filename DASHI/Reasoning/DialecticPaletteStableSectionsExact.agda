module DASHI.Reasoning.DialecticPaletteStableSectionsExact where

-- Original three-face palette cycle, not a replacement for canonical
-- Pants.InterfaceMatch or the independent trialectic attached face.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (cong; trans; sym)
import DASHI.Reasoning.Dialectic27ThreeColourPantsSeamExact as P
import DASHI.Foundations.SSPTritCarrier as T

holonomy : P.ThreeFaceColourCycle → P.Paint3 → P.Paint3
holonomy c p = P.chartCA c (P.chartBC c (P.chartAB c p))

record Section (c : P.ThreeFaceColourCycle) : Set where
  constructor section
  field
    a b d : P.Paint3
    ab : P.chartAB c a ≡ b
    bc : P.chartBC c b ≡ d
    ca : P.chartCA c d ≡ a
open Section

fixedFromSection : ∀ {c} (s : Section c) → holonomy c (a s) ≡ a s
fixedFromSection {c} s =
  trans (cong (λ p → P.chartCA c (P.chartBC c p)) (ab s))
    (trans (cong (P.chartCA c) (bc s)) (ca s))

sectionFromFixed : (c : P.ThreeFaceColourCycle) (p : P.Paint3) →
  holonomy c p ≡ p → Section c
sectionFromFixed c p h =
  section p (P.chartAB c p) (P.chartBC c (P.chartAB c p)) refl refl h

-- The original pairwise transported face paint yields a genuine
-- pointwise compatible section, irrespective of full chart triviality.
siteSection : (c : P.ThreeFaceColourCycle) (u v : T.SSPTrit) → Section c
siteSection c u v =
  section (P.patchAB c (u , v)) (P.patchBC c (u , v)) (P.patchCA c (u , v))
    (P.colourTransportAB c u v) (P.colourTransportBC c u v) (P.colourTransportCA c u v)

siteHolonomyFixes : (c : P.ThreeFaceColourCycle) (u v : T.SSPTrit) →
  holonomy c (P.patchAB c (u , v)) ≡ P.patchAB c (u , v)
siteHolonomyFixes c u v = fixedFromSection (siteSection c u v)

redOnly : (p : P.Paint3) → holonomy P.observedRedCycle p ≡ p → p ≡ P.red
redOnly P.red h = refl
redOnly P.green ()
redOnly P.blue ()

observedStable : Section P.observedRedCycle
observedStable = sectionFromFixed P.observedRedCycle P.red P.redIsFixedEvenInBadCycle

observedSectionUniqueColour : (s : Section P.observedRedCycle) → a s ≡ P.red
observedSectionUniqueColour s = redOnly (a s) (fixedFromSection s)

observedSectionAllRed : (s : Section P.observedRedCycle) → b s ≡ P.red
observedSectionAllRed s =
  trans (sym (ab s)) (cong (P.chartAB P.observedRedCycle) (observedSectionUniqueColour s))

observedSectionThirdRed : (s : Section P.observedRedCycle) → d s ≡ P.red
observedSectionThirdRed s =
  trans (sym (bc s)) (cong (P.chartBC P.observedRedCycle) (observedSectionAllRed s))
