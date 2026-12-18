module DASHI.Physics.QuantumSensors.QuadraticTightFrameTraceExact where

-- Derive the previous weightTrace premise from the actual five
-- normalized diagonal frame entries. Classical trace of a frame operator.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Integer using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational as Rat
open import Data.Rational.Tactic.RingSolver using (solve)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Physics.QuantumSensors.QuadraticTightFrameCentroidExact as C
import DASHI.Physics.QuantumSensors.NVGoldenQuadraticActionExact as H
open C using (Sample; sample; x; y; z; weight; moment; aa; bb; cc; dd; ee; unit; norm)

-- We use six times the frame trace: 3a²+b²+3c²+3d²+3e²=4 ||n||⁴.
three four fifteen : ℚ
three = (+ 3) Rat./ 1
four = (+ 4) Rat./ 1
fifteen = (+ 15) Rat./ 1

pointTrace : (p : Sample) →
  three * aa p + bb p + three * cc p + three * dd p + three * ee p ≡
  four * (norm p * norm p)
pointTrace (sample x y z w u) = solve (x ∷ y ∷ z ∷ [])

pointUnitTrace : (p : Sample) →
  three * aa p + bb p + three * cc p + three * dd p + three * ee p ≡ four
pointUnitTrace p = trans (pointTrace p)
  (trans (cong (λ n → four * (n * n)) (C.unitNorm p)) refl)

momentTrace : (ps : List Sample) →
  three * moment aa ps + moment bb ps + three * moment cc ps +
  three * moment dd ps + three * moment ee ps ≡ four * moment unit ps
momentTrace [] = refl
momentTrace (p ∷ ps) =
  trans (rearrange p ps)
    (trans (cong₂ _+_ (cong (λ q → weight p * q) (pointUnitTrace p)) (momentTrace ps))
      (solve (weight p ∷ moment unit ps ∷ [])))
  where
  rearrange : (p : Sample) (ps : List Sample) →
    three * moment aa (p ∷ ps) + moment bb (p ∷ ps) +
    three * moment cc (p ∷ ps) + three * moment dd (p ∷ ps) +
    three * moment ee (p ∷ ps) ≡
    weight p * (three * aa p + bb p + three * cc p + three * dd p + three * ee p) +
      (three * moment aa ps + moment bb ps + three * moment cc ps +
      three * moment dd ps + three * moment ee ps)
  rearrange p ps = solve (weight p ∷ aa p ∷ bb p ∷ cc p ∷ dd p ∷ ee p ∷
    moment aa ps ∷ moment bb ps ∷ moment cc ps ∷ moment dd ps ∷ moment ee ps ∷ [])

traceNormalization : (ps : List Sample) (α : ℚ) →
  moment aa ps ≡ H.two * α →
  moment bb ps ≡ ((+ 6) Rat./ 1) * α →
  moment cc ps ≡ H.two * α →
  moment dd ps ≡ H.two * α →
  moment ee ps ≡ H.two * α →
  moment unit ps ≡ ((+ 15) Rat./ 2) * α
traceNormalization ps α ha hb hc hd he =
  trans (solve (moment unit ps ∷ []))
    (trans (cong (λ w → ((+ 1) Rat./ 4) * w) (symTrace ps))
      (finish ps α ha hb hc hd he))
  where
  symTrace : (ps : List Sample) →
    four * moment unit ps ≡ three * moment aa ps + moment bb ps +
      three * moment cc ps + three * moment dd ps + three * moment ee ps
  symTrace ps = sym (momentTrace ps)
  finish : (ps : List Sample) (α : ℚ) →
    moment aa ps ≡ H.two * α →
    moment bb ps ≡ ((+ 6) Rat./ 1) * α →
    moment cc ps ≡ H.two * α →
    moment dd ps ≡ H.two * α →
    moment ee ps ≡ H.two * α →
    ((+ 1) Rat./ 4) * (three * moment aa ps + moment bb ps +
      three * moment cc ps + three * moment dd ps + three * moment ee ps) ≡
      ((+ 15) Rat./ 2) * α
  finish ps α ha hb hc hd he rewrite ha | hb | hc | hd | he = solve (α ∷ [])
