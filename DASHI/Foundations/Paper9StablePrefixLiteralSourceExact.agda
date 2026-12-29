module DASHI.Foundations.Paper9StablePrefixLiteralSourceExact where

-- Bind the whole-tree result to the existing literal Chudnovsky owner.
-- A receipt supplies finite-atlas exponent coordinates for each leaf.
-- No postulate that the native SPF producer is a certified compiler.
open import DASHI.Core.Prelude
import Data.Vec.Base as V
import Data.Integer as I
import DASHI.Foundations.BishopChudnovskyRationalMidpointExact as CH
import DASHI.Foundations.HypergeometricBSplitIntegerMergeExact as S
import DASHI.Foundations.Paper9StablePrefixGaugeExact as G
import DASHI.Foundations.Paper9StablePrefixGaugeLiftExact as L
import DASHI.Foundations.Paper9StablePrefixTreeExact as T

module Source {n : Nat} (bases : V.Vec Nat n) where
  open L.Atlas bases
  open T.AtlasTree bases

  pExponents qExponents : Chart → Exponents
  pExponents = V.map G.supplyCount
  qExponents = V.map G.demandCount

  record LeafReceipt (j : Nat) : Set where
    constructor receipt
    field chart : Chart
          pExact : decode (pExponents chart) ≡ I.∣ CH.sourceP j ∣
          qExact : decode (qExponents chart) ≡ I.∣ CH.sourceQ j ∣
  open LeafReceipt public

  -- Same literal signed source at j, including j=0; no sign erasure.
  literal : (j : Nat) → LeafReceipt j → Leaf
  literal j r = leaf (chart r) (CH.sourceLeaf j)

  -- A finite atlas only has to cover the requested finite prefix.
  -- Never require one finite prime support to cover every natural j.
  data Receipts : Nat → Set where
    none : Receipts zero
    snoc : ∀ {j} → Receipts j → LeafReceipt j → Receipts (suc j)

  ordered : ∀ {j} → Receipts j → List Leaf
  ordered none = []
  ordered (snoc {j} rs r) = T.append (ordered rs) (literal j r ∷ [])

  literalFold : ∀ {j} (rs : Receipts j) → RawFold.word (ordered rs) ≡ CH.sourcePrefix j
  literalFold none = refl
  literalFold (snoc {j} rs r) =
    trans (RawFold.appendLaw (ordered rs) (literal j r ∷ []))
      (cong₂ S.merge (literalFold rs) (T.rawRight (CH.sourceLeaf j)))

  literalReopening : ∀ {t x j} (rs : Receipts j) → Checked t x →
    T.leaves t ≡ ordered rs →
    CH.sourcePrefix j ≡ L.scale (I.+ (decode (removed t))) x
  literalReopening {t} rs checked address =
    trans (sym (literalFold rs))
      (trans (cong RawFold.word (sym address))
        (trans (sym (RawFold.treeWord t)) (reopenTree checked)))

  literalSameCutoff : ∀ {l r x y j} (rs : Receipts j) → Checked l x → Checked r y →
    T.leaves l ≡ ordered rs → T.leaves r ≡ ordered rs → x ≡ y
  literalSameCutoff rs cl cr left right = exactSameLeaves cl cr (trans left (sym right))

-- Source leaf receipts and local exact division witnesses are constructive
-- inputs. Master HyperfabricPrimeMultiplicityExact gives product-count
-- uniqueness and divisibility. Integrate its actual SPF/atlas witnesses
-- before promoting this to an unconditional compiler theorem.
