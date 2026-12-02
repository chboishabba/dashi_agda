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

  module Prefix (receiptAt : (j : Nat) → LeafReceipt j) where
    ordered : Nat → List Leaf
    ordered zero = []
    ordered (suc j) = T.append (ordered j) (literal j (receiptAt j) ∷ [])

    literalFold : (j : Nat) → RawFold.word (ordered j) ≡ CH.sourcePrefix j
    literalFold zero = refl
    literalFold (suc j) =
      trans (RawFold.appendLaw (ordered j) (literal j (receiptAt j) ∷ []))
        (cong₂ S.merge (literalFold j) (T.rawRight (CH.sourceLeaf j)))

    literalReopening : ∀ {t x} (j : Nat) → Checked t x →
      T.leaves t ≡ ordered j →
      CH.sourcePrefix j ≡ L.scale (I.+ (decode (removed t))) x
    literalReopening {t} j checked address =
      trans (sym (literalFold j))
        (trans (cong RawFold.word (sym address))
          (trans (sym (RawFold.treeWord t)) (reopenTree checked)))

    literalSameCutoff : ∀ {l r x y} (j : Nat) → Checked l x → Checked r y →
      T.leaves l ≡ ordered j → T.leaves r ≡ ordered j → x ≡ y
    literalSameCutoff j cl cr left right = exactSameLeaves cl cr (trans left (sym right))

-- Source leaf receipts and local exact division witnesses are constructive
-- inputs. Master HyperfabricPrimeMultiplicityExact gives product-count
-- uniqueness and divisibility. Integrate its actual SPF/atlas witnesses
-- before promoting this to an unconditional compiler theorem.
