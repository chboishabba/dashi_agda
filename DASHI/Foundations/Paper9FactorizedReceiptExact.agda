module DASHI.Foundations.Paper9FactorizedReceiptExact where

-- Literal readout of the compact certificate. Reuse the checked compact
-- decoder, the signed merge and the original literal source. No digest
-- equality or producer-supplied expanded coordinate is an authority.
open import DASHI.Core.Prelude
open import Data.Nat.Base using (_^_)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Data.Integer as I
import Data.Integer.Properties as IP
import DASHI.Foundations.Paper9IndependentReplayReuseExact as R
import DASHI.Foundations.Paper9CompactTraceDecoderExact as D
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH

record Corners : Set where
  constructor corners
  field lowN lowD highN highD : I.ℤ

orderedCorners : Nat → Nat → S.SplitNode → S.SplitNode → Corners
orderedCorners bits root lo hi =
  corners
    (I._*_ (I._*_ (I.+ 426880) (I.+ root)) (S.Q hi))
    (I._*_ (I.+ (2 ^ bits)) (S.T hi))
    (I._*_ (I._*_ (I.+ 426880) (I.+ (suc root))) (S.Q lo))
    (I._*_ (I.+ (2 ^ bits)) (S.T lo))

window : Nat → Nat → S.SplitNode → S.SplitNode → Corners
window bits root a b
  with IP._≤?_ (I._*_ (S.T a) (S.Q b)) (I._*_ (S.T b) (S.Q a))
... | yes _ = orderedCorners bits root a b
... | no _ = orderedCorners bits root b a

record Expanded : Set where
  constructor expanded
  field prefix adjacent : S.SplitNode
        scale : Nat
        endpoints : Corners

readout : Nat → Nat → Nat → S.SplitNode → Expanded
readout n bits root a =
  expanded a b (2 ^ bits) (window bits root a b)
  where b = S.merge a (CH.sourceLeaf n)

-- Fixed literal bytes and cutoff determine every omitted coordinate.
expand : ∀ {n bytes} → Nat → Nat → D.Reuse.Receipt (R.key zero n bytes) → Expanded
expand {n} bits root checked = readout n bits root (D.Reuse.value checked)

uniqueExpansion : ∀ {n bytes} bits root
  (a b : D.Reuse.Receipt (R.key zero n bytes)) →
  expand bits root a ≡ expand bits root b
uniqueExpansion {n} bits root a b =
  cong (readout n bits root) (D.Reuse.sameKey a b)

-- Strict sqrt, positive views, source-prefix ratio and decimal bucket
-- admission remain the existing literal-cross and endpoint owners.
-- Concrete native/Python text-decoder refinement and kernel checking
-- are separate obligations, not assumed by uniqueExpansion.
