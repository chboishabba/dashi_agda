module DASHI.Mathematics.Complexity.PNPQuadraticMobiusExact where

-- Classical finite-field completion of the square and Boolean
-- inclusion-exclusion. Reuse the actual Base369 F3 and C3 histogram
-- owners. Native source; full table and kernel reification are separate.
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Relation.Binary.PropositionalEquality using (cong₂; trans)
open import Base369 using (TriTruth; tri-low; tri-mid; tri-high)
import DASHI.Foundations.Base369TriTruthField as F
import DASHI.Mathematics.Complexity.PNPF3SyndromeBoundaryExact as S
import DASHI.Mathematics.Complexity.PNPSignedCharacterTailExact as H
import DASHI.Mathematics.Complexity.PNPDualSyndromeFourierExact as D

square : TriTruth → TriTruth
square x = F.triMul x x

quad : TriTruth → TriTruth → TriTruth → TriTruth
quad a b x = F.triAdd (F.triMul a (square x)) (F.triMul b x)

shift : TriTruth → TriTruth → TriTruth → TriTruth
shift a b x = F.triAdd (F.triNeg (F.triMul a b)) x

unshift : TriTruth → TriTruth → TriTruth → TriTruth
unshift a b x = F.triAdd (F.triMul a b) x

shiftUnshift : ∀ a b x → shift a b (unshift a b x) ≡ x
shiftUnshift a b x = S.cancelTrit (F.triMul a b) x

unshiftShift : ∀ a b x → unshift a b (shift a b x) ≡ x
unshiftShift a b x = S.restoreTrit (F.triMul a b) x

completed : TriTruth → TriTruth → TriTruth → TriTruth
completed a b x =
  F.triAdd (F.triMul a (square (shift a b x)))
    (F.triNeg (F.triMul a (square b)))

completeMid : ∀ b x → quad tri-mid b x ≡ completed tri-mid b x
completeMid tri-low tri-low = refl
completeMid tri-low tri-mid = refl
completeMid tri-low tri-high = refl
completeMid tri-mid tri-low = refl
completeMid tri-mid tri-mid = refl
completeMid tri-mid tri-high = refl
completeMid tri-high tri-low = refl
completeMid tri-high tri-mid = refl
completeMid tri-high tri-high = refl

completeHigh : ∀ b x → quad tri-high b x ≡ completed tri-high b x
completeHigh tri-low tri-low = refl
completeHigh tri-low tri-mid = refl
completeHigh tri-low tri-high = refl
completeHigh tri-mid tri-low = refl
completeHigh tri-mid tri-mid = refl
completeHigh tri-mid tri-high = refl
completeHigh tri-high tri-low = refl
completeHigh tri-high tri-mid = refl
completeHigh tri-high tri-high = refl

axisQuad : TriTruth → TriTruth → H.Hist
axisQuad a b = S.hadd (D.phase (quad a b tri-low))
  (S.hadd (D.phase (quad a b tri-mid)) (D.phase (quad a b tri-high)))

factorAxis : TriTruth → TriTruth → H.Hist
factorAxis a b =
  H.conv (D.phase (F.triNeg (F.triMul a (square b)))) (axisQuad a tri-low)

gaussMid : ∀ b → axisQuad tri-mid b ≡ factorAxis tri-mid b
gaussMid tri-low = refl
gaussMid tri-mid = refl
gaussMid tri-high = refl

gaussHigh : ∀ b → axisQuad tri-high b ≡ factorAxis tri-high b
gaussHigh tri-low = refl
gaussHigh tri-mid = refl
gaussHigh tri-high = refl

-- Falsifying clause fibres are Boolean partial assignments. Impossible
-- is retained until the indicator vanishes, never interpreted as a
-- refused or unexamined source.
data Pin : Set where
  any off on impossible : Pin

_and_ : Bool → Bool → Bool
true and b = b
false and b = false

allows : Pin → Bool → Bool
allows any b = true
allows off false = true
allows off true = false
allows on false = false
allows on true = true
allows impossible b = false

meet : Pin → Pin → Pin
meet any q = q
meet off any = off
meet off off = off
meet off on = impossible
meet off impossible = impossible
meet on any = on
meet on off = impossible
meet on on = on
meet on impossible = impossible
meet impossible q = impossible

pinMeetExact : ∀ p q b → allows (meet p q) b ≡ (allows p b and allows q b)
pinMeetExact any any false = refl
pinMeetExact any any true = refl
pinMeetExact any off false = refl
pinMeetExact any off true = refl
pinMeetExact any on false = refl
pinMeetExact any on true = refl
pinMeetExact any impossible false = refl
pinMeetExact any impossible true = refl
pinMeetExact off any false = refl
pinMeetExact off any true = refl
pinMeetExact off off false = refl
pinMeetExact off off true = refl
pinMeetExact off on false = refl
pinMeetExact off on true = refl
pinMeetExact off impossible false = refl
pinMeetExact off impossible true = refl
pinMeetExact on any false = refl
pinMeetExact on any true = refl
pinMeetExact on off false = refl
pinMeetExact on off true = refl
pinMeetExact on on false = refl
pinMeetExact on on true = refl
pinMeetExact on impossible false = refl
pinMeetExact on impossible true = refl
pinMeetExact impossible any false = refl
pinMeetExact impossible any true = refl
pinMeetExact impossible off false = refl
pinMeetExact impossible off true = refl
pinMeetExact impossible on false = refl
pinMeetExact impossible on true = refl
pinMeetExact impossible impossible false = refl
pinMeetExact impossible impossible true = refl

andInterchange : ∀ a b c d → ((a and b) and (c and d)) ≡ ((a and c) and (b and d))
andInterchange false false false false = refl
andInterchange false false false true = refl
andInterchange false false true false = refl
andInterchange false false true true = refl
andInterchange false true false false = refl
andInterchange false true false true = refl
andInterchange false true true false = refl
andInterchange false true true true = refl
andInterchange true false false false = refl
andInterchange true false false true = refl
andInterchange true false true false = refl
andInterchange true false true true = refl
andInterchange true true false false = refl
andInterchange true true false true = refl
andInterchange true true true false = refl
andInterchange true true true true = refl

Cube : Nat → Set
Cube n = Vec Pin n

intersect : ∀ {n} → Cube n → Cube n → Cube n
intersect [] [] = []
intersect (p ∷ ps) (q ∷ qs) = meet p q ∷ intersect ps qs

holds : ∀ {n} → Cube n → Vec Bool n → Bool
holds [] [] = true
holds (p ∷ ps) (b ∷ bs) = allows p b and holds ps bs

intersectionExact : ∀ {n} (p q : Cube n) x →
  holds (intersect p q) x ≡ (holds p x and holds q x)
intersectionExact [] [] [] = refl
intersectionExact (p ∷ ps) (q ∷ qs) (x ∷ xs) =
  trans (cong₂ _and_ (pinMeetExact p q x) (intersectionExact ps qs xs))
    (andInterchange (allows p x) (allows q x) (holds ps xs) (holds qs xs))


-- Native F3 fibre arithmetic, complementary to the existing Gauss
-- completion. A joint zero quadratic restriction is a genuine
-- affine fibre, not a separate normal form for each equation.
module SimultaneousFibre where
  open import Data.Empty using (⊥)
  open import Data.Product using (Σ; _,_; _×_)
  import DASHI.Foundations.SSPTritCarrier as SSP
  import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as A

  residue : SSP.SSPTrit → TriTruth
  residue SSP.sspNegOne = tri-high
  residue SSP.sspZero = tri-low
  residue SSP.sspPosOne = tri-mid

  signedNegation : ∀ t → residue (A.strictAntipode t) ≡ F.triNeg (residue t)
  signedNegation SSP.sspNegOne = refl
  signedNegation SSP.sspZero = refl
  signedNegation SSP.sspPosOne = refl

  difference : TriTruth → TriTruth → TriTruth
  difference x y = F.triAdd x (F.triNeg y)

  squareZero : ∀ x → square x ≡ tri-low → x ≡ tri-low
  squareZero tri-low refl = refl
  squareZero tri-mid ()
  squareZero tri-high ()

  squareActive : ∀ x → (x ≡ tri-low → ⊥) → square x ≡ tri-mid
  squareActive tri-low h with h refl
  ... | ()
  squareActive tri-mid h = refl
  squareActive tri-high h = refl

  squareNoTwo : ∀ x → square x ≡ tri-high → ⊥
  squareNoTwo tri-low ()
  squareNoTwo tri-mid ()
  squareNoTwo tri-high ()

  edgeZero : ∀ x y → square (difference x y) ≡ tri-low → x ≡ y
  edgeZero tri-low tri-low refl = refl
  edgeZero tri-low tri-mid ()
  edgeZero tri-low tri-high ()
  edgeZero tri-mid tri-low ()
  edgeZero tri-mid tri-mid refl = refl
  edgeZero tri-mid tri-high ()
  edgeZero tri-high tri-low ()
  edgeZero tri-high tri-mid ()
  edgeZero tri-high tri-high refl = refl

  edgeActive : ∀ x y → (x ≡ y → ⊥) → square (difference x y) ≡ tri-mid
  edgeActive tri-low tri-low h with h refl
  ... | ()
  edgeActive tri-low tri-mid h = refl
  edgeActive tri-low tri-high h = refl
  edgeActive tri-mid tri-low h = refl
  edgeActive tri-mid tri-mid h with h refl
  ... | ()
  edgeActive tri-mid tri-high h = refl
  edgeActive tri-high tri-low h = refl
  edgeActive tri-high tri-mid h = refl
  edgeActive tri-high tri-high h with h refl
  ... | ()

  -- Bilinear monomial expansion is the local arithmetic used for
  -- every pair of coordinates of the joint polar restriction.
  expandProduct : ∀ x y u v →
    F.triMul (F.triAdd x u) (F.triAdd y v) ≡
    F.triAdd (F.triMul x y)
      (F.triAdd (F.triAdd (F.triMul x v) (F.triMul u y))
                (F.triMul u v))
  expandProduct tri-low tri-low tri-low tri-low = refl
  expandProduct tri-low tri-low tri-low tri-mid = refl
  expandProduct tri-low tri-low tri-low tri-high = refl
  expandProduct tri-low tri-low tri-mid tri-low = refl
  expandProduct tri-low tri-low tri-mid tri-mid = refl
  expandProduct tri-low tri-low tri-mid tri-high = refl
  expandProduct tri-low tri-low tri-high tri-low = refl
  expandProduct tri-low tri-low tri-high tri-mid = refl
  expandProduct tri-low tri-low tri-high tri-high = refl
  expandProduct tri-low tri-mid tri-low tri-low = refl
  expandProduct tri-low tri-mid tri-low tri-mid = refl
  expandProduct tri-low tri-mid tri-low tri-high = refl
  expandProduct tri-low tri-mid tri-mid tri-low = refl
  expandProduct tri-low tri-mid tri-mid tri-mid = refl
  expandProduct tri-low tri-mid tri-mid tri-high = refl
  expandProduct tri-low tri-mid tri-high tri-low = refl
  expandProduct tri-low tri-mid tri-high tri-mid = refl
  expandProduct tri-low tri-mid tri-high tri-high = refl
  expandProduct tri-low tri-high tri-low tri-low = refl
  expandProduct tri-low tri-high tri-low tri-mid = refl
  expandProduct tri-low tri-high tri-low tri-high = refl
  expandProduct tri-low tri-high tri-mid tri-low = refl
  expandProduct tri-low tri-high tri-mid tri-mid = refl
  expandProduct tri-low tri-high tri-mid tri-high = refl
  expandProduct tri-low tri-high tri-high tri-low = refl
  expandProduct tri-low tri-high tri-high tri-mid = refl
  expandProduct tri-low tri-high tri-high tri-high = refl
  expandProduct tri-mid tri-low tri-low tri-low = refl
  expandProduct tri-mid tri-low tri-low tri-mid = refl
  expandProduct tri-mid tri-low tri-low tri-high = refl
  expandProduct tri-mid tri-low tri-mid tri-low = refl
  expandProduct tri-mid tri-low tri-mid tri-mid = refl
  expandProduct tri-mid tri-low tri-mid tri-high = refl
  expandProduct tri-mid tri-low tri-high tri-low = refl
  expandProduct tri-mid tri-low tri-high tri-mid = refl
  expandProduct tri-mid tri-low tri-high tri-high = refl
  expandProduct tri-mid tri-mid tri-low tri-low = refl
  expandProduct tri-mid tri-mid tri-low tri-mid = refl
  expandProduct tri-mid tri-mid tri-low tri-high = refl
  expandProduct tri-mid tri-mid tri-mid tri-low = refl
  expandProduct tri-mid tri-mid tri-mid tri-mid = refl
  expandProduct tri-mid tri-mid tri-mid tri-high = refl
  expandProduct tri-mid tri-mid tri-high tri-low = refl
  expandProduct tri-mid tri-mid tri-high tri-mid = refl
  expandProduct tri-mid tri-mid tri-high tri-high = refl
  expandProduct tri-mid tri-high tri-low tri-low = refl
  expandProduct tri-mid tri-high tri-low tri-mid = refl
  expandProduct tri-mid tri-high tri-low tri-high = refl
  expandProduct tri-mid tri-high tri-mid tri-low = refl
  expandProduct tri-mid tri-high tri-mid tri-mid = refl
  expandProduct tri-mid tri-high tri-mid tri-high = refl
  expandProduct tri-mid tri-high tri-high tri-low = refl
  expandProduct tri-mid tri-high tri-high tri-mid = refl
  expandProduct tri-mid tri-high tri-high tri-high = refl
  expandProduct tri-high tri-low tri-low tri-low = refl
  expandProduct tri-high tri-low tri-low tri-mid = refl
  expandProduct tri-high tri-low tri-low tri-high = refl
  expandProduct tri-high tri-low tri-mid tri-low = refl
  expandProduct tri-high tri-low tri-mid tri-mid = refl
  expandProduct tri-high tri-low tri-mid tri-high = refl
  expandProduct tri-high tri-low tri-high tri-low = refl
  expandProduct tri-high tri-low tri-high tri-mid = refl
  expandProduct tri-high tri-low tri-high tri-high = refl
  expandProduct tri-high tri-mid tri-low tri-low = refl
  expandProduct tri-high tri-mid tri-low tri-mid = refl
  expandProduct tri-high tri-mid tri-low tri-high = refl
  expandProduct tri-high tri-mid tri-mid tri-low = refl
  expandProduct tri-high tri-mid tri-mid tri-mid = refl
  expandProduct tri-high tri-mid tri-mid tri-high = refl
  expandProduct tri-high tri-mid tri-high tri-low = refl
  expandProduct tri-high tri-mid tri-high tri-mid = refl
  expandProduct tri-high tri-mid tri-high tri-high = refl
  expandProduct tri-high tri-high tri-low tri-low = refl
  expandProduct tri-high tri-high tri-low tri-mid = refl
  expandProduct tri-high tri-high tri-low tri-high = refl
  expandProduct tri-high tri-high tri-mid tri-low = refl
  expandProduct tri-high tri-high tri-mid tri-mid = refl
  expandProduct tri-high tri-high tri-mid tri-high = refl
  expandProduct tri-high tri-high tri-high tri-low = refl
  expandProduct tri-high tri-high tri-high tri-mid = refl
  expandProduct tri-high tri-high tri-high tri-high = refl

  -- The original signed-pair section works for either nonzero anchor.
  anchoredPair : ∀ x t → (t ≡ tri-low → ⊥) →
    Σ TriTruth (λ u → Σ TriTruth (λ v →
      (u ≡ tri-low → ⊥) × ((v ≡ tri-low → ⊥) ×
      (F.triMul t (F.triAdd u v) ≡ x))))
  anchoredPair tri-low tri-low h with h refl
  ... | ()
  anchoredPair tri-low tri-mid h = tri-mid , tri-high , (λ ()) , (λ ()) , refl
  anchoredPair tri-low tri-high h = tri-mid , tri-high , (λ ()) , (λ ()) , refl
  anchoredPair tri-mid tri-low h with h refl
  ... | ()
  anchoredPair tri-mid tri-mid h = tri-high , tri-high , (λ ()) , (λ ()) , refl
  anchoredPair tri-mid tri-high h = tri-mid , tri-mid , (λ ()) , (λ ()) , refl
  anchoredPair tri-high tri-low h with h refl
  ... | ()
  anchoredPair tri-high tri-mid h = tri-mid , tri-mid , (λ ()) , (λ ()) , refl
  anchoredPair tri-high tri-high h = tri-high , tri-high , (λ ()) , (λ ()) , refl


-- §114: eliminate the common quadratic contribution before selecting
-- the common fibre. This is pointwise arithmetic on actual source rows.
module AffineRowCancellation where
  open import Data.Empty using (⊥)
  open import Data.Product using (_×_; _,_)
  add = F.triAdd
  neg = F.triNeg

  cancel : ∀ q l c → add (add q l) c ≡ tri-low →
    add q c ≡ tri-low → l ≡ tri-low
  cancel tri-low tri-low tri-low refl refl = refl
  cancel tri-low tri-low tri-mid () _
  cancel tri-low tri-low tri-high () _
  cancel tri-low tri-mid tri-low () _
  cancel tri-low tri-mid tri-mid () _
  cancel tri-low tri-mid tri-high refl ()
  cancel tri-low tri-high tri-low () _
  cancel tri-low tri-high tri-mid refl ()
  cancel tri-low tri-high tri-high () _
  cancel tri-mid tri-low tri-low () _
  cancel tri-mid tri-low tri-mid () _
  cancel tri-mid tri-low tri-high refl refl = refl
  cancel tri-mid tri-mid tri-low () _
  cancel tri-mid tri-mid tri-mid refl ()
  cancel tri-mid tri-mid tri-high () _
  cancel tri-mid tri-high tri-low refl ()
  cancel tri-mid tri-high tri-mid () _
  cancel tri-mid tri-high tri-high () _
  cancel tri-high tri-low tri-low () _
  cancel tri-high tri-low tri-mid refl refl = refl
  cancel tri-high tri-low tri-high () _
  cancel tri-high tri-mid tri-low refl ()
  cancel tri-high tri-mid tri-mid () _
  cancel tri-high tri-mid tri-high () _
  cancel tri-high tri-high tri-low () _
  cancel tri-high tri-high tri-mid () _
  cancel tri-high tri-high tri-high refl ()

  restore : ∀ q l c → l ≡ tri-low → add q c ≡ tri-low →
    add (add q l) c ≡ tri-low
  restore tri-low tri-low tri-low refl h = h
  restore tri-low tri-low tri-mid refl h = h
  restore tri-low tri-low tri-high refl h = h
  restore tri-mid tri-low tri-low refl h = h
  restore tri-mid tri-low tri-mid refl h = h
  restore tri-mid tri-low tri-high refl h = h
  restore tri-high tri-low tri-low refl h = h
  restore tri-high tri-low tri-mid refl h = h
  restore tri-high tri-low tri-high refl h = h
  restore tri-low tri-mid tri-low () _
  restore tri-low tri-high tri-low () _
  restore tri-low tri-mid tri-mid () _
  restore tri-low tri-high tri-mid () _
  restore tri-low tri-mid tri-high () _
  restore tri-low tri-high tri-high () _
  restore tri-mid tri-mid tri-low () _
  restore tri-mid tri-high tri-low () _
  restore tri-mid tri-mid tri-mid () _
  restore tri-mid tri-high tri-mid () _
  restore tri-mid tri-mid tri-high () _
  restore tri-mid tri-high tri-high () _
  restore tri-high tri-mid tri-low () _
  restore tri-high tri-high tri-low () _
  restore tri-high tri-mid tri-mid () _
  restore tri-high tri-high tri-mid () _
  restore tri-high tri-mid tri-high () _
  restore tri-high tri-high tri-high () _

  -- Row replacement with the original base row retained in both directions.
  forward : ∀ q l c → (add q c ≡ tri-low) ×
    (add (add q l) c ≡ tri-low) →
    (add q c ≡ tri-low) × (l ≡ tri-low)
  forward q l c (h , k) = h , cancel q l c k h

  backward : ∀ q l c → (add q c ≡ tri-low) × (l ≡ tri-low) →
    (add q c ≡ tri-low) × (add (add q l) c ≡ tri-low)
  backward q l c (h , k) = h , restore q l c k h


-- §115: relative signs are the literal products in the native F3
-- carrier. Zero is distinguished. Do not identify a diagonal lift
-- with a joint original witness.
module RelativeGram where
  open import Data.Product using (Σ; _×_; _,_)
  open import Relation.Binary.PropositionalEquality using (sym)

  mul : TriTruth → TriTruth → TriTruth
  mul = F.triMul

  relativeTriad : ∀ x y z → square y ≡ tri-mid →
    mul (mul x y) (mul y z) ≡ mul x z
  relativeTriad tri-low tri-low tri-low ()
  relativeTriad tri-low tri-low tri-mid ()
  relativeTriad tri-low tri-low tri-high ()
  relativeTriad tri-low tri-mid tri-low refl = refl
  relativeTriad tri-low tri-mid tri-mid refl = refl
  relativeTriad tri-low tri-mid tri-high refl = refl
  relativeTriad tri-low tri-high tri-low refl = refl
  relativeTriad tri-low tri-high tri-mid refl = refl
  relativeTriad tri-low tri-high tri-high refl = refl
  relativeTriad tri-mid tri-low tri-low ()
  relativeTriad tri-mid tri-low tri-mid ()
  relativeTriad tri-mid tri-low tri-high ()
  relativeTriad tri-mid tri-mid tri-low refl = refl
  relativeTriad tri-mid tri-mid tri-mid refl = refl
  relativeTriad tri-mid tri-mid tri-high refl = refl
  relativeTriad tri-mid tri-high tri-low refl = refl
  relativeTriad tri-mid tri-high tri-mid refl = refl
  relativeTriad tri-mid tri-high tri-high refl = refl
  relativeTriad tri-high tri-low tri-low ()
  relativeTriad tri-high tri-low tri-mid ()
  relativeTriad tri-high tri-low tri-high ()
  relativeTriad tri-high tri-mid tri-low refl = refl
  relativeTriad tri-high tri-mid tri-mid refl = refl
  relativeTriad tri-high tri-mid tri-high refl = refl
  relativeTriad tri-high tri-high tri-low refl = refl
  relativeTriad tri-high tri-high tri-mid refl = refl
  relativeTriad tri-high tri-high tri-high refl = refl

  antipodal : ∀ x y → mul (F.triNeg x) (F.triNeg y) ≡ mul x y
  antipodal tri-low tri-low = refl
  antipodal tri-low tri-mid = refl
  antipodal tri-low tri-high = refl
  antipodal tri-mid tri-low = refl
  antipodal tri-mid tri-mid = refl
  antipodal tri-mid tri-high = refl
  antipodal tri-high tri-low = refl
  antipodal tri-high tri-mid = refl
  antipodal tri-high tri-high = refl

  reopen : ∀ x a → square a ≡ tri-mid →
    mul a (mul x a) ≡ x
  reopen tri-low tri-low ()
  reopen tri-low tri-mid refl = refl
  reopen tri-low tri-high refl = refl
  reopen tri-mid tri-low ()
  reopen tri-mid tri-mid refl = refl
  reopen tri-mid tri-high refl = refl
  reopen tri-high tri-low ()
  reopen tri-high tri-mid refl = refl
  reopen tri-high tri-high refl = refl

  -- Full matrix reconstruction from a single actual anchor column.
  record Anchored {I : Set} (G : I → I → TriTruth) (a : I) : Set where
    field
      diagonal : ∀ i → G i i ≡ tri-mid
      products : ∀ i j → G i j ≡ mul (G i a) (G j a)

  columnActive : ∀ {I : Set} {G : I → I → TriTruth} {a : I} →
    Anchored G a → ∀ i → square (G i a) ≡ tri-mid
  columnActive h i = trans (sym (Anchored.products h i i))
    (Anchored.diagonal h i)

  anchorImage : ∀ {I : Set} (x : I → TriTruth) →
    (∀ i → square (x i) ≡ tri-mid) → (a : I) →
    Anchored (λ i j → mul (x i) (x j)) a
  anchorImage x active a = record
    { diagonal = active
    ; products = λ i j → same (x i) (x j) (x a) (active a)
    }
    where
    same : ∀ u v t → square t ≡ tri-mid →
      mul u v ≡ mul (mul u t) (mul v t)
    same tri-low tri-low tri-low ()
    same tri-low tri-low tri-mid refl = refl
    same tri-low tri-low tri-high refl = refl
    same tri-low tri-mid tri-low ()
    same tri-low tri-mid tri-mid refl = refl
    same tri-low tri-mid tri-high refl = refl
    same tri-low tri-high tri-low ()
    same tri-low tri-high tri-mid refl = refl
    same tri-low tri-high tri-high refl = refl
    same tri-mid tri-low tri-low ()
    same tri-mid tri-low tri-mid refl = refl
    same tri-mid tri-low tri-high refl = refl
    same tri-mid tri-mid tri-low ()
    same tri-mid tri-mid tri-mid refl = refl
    same tri-mid tri-mid tri-high refl = refl
    same tri-mid tri-high tri-low ()
    same tri-mid tri-high tri-mid refl = refl
    same tri-mid tri-high tri-high refl = refl
    same tri-high tri-low tri-low ()
    same tri-high tri-low tri-mid refl = refl
    same tri-high tri-low tri-high refl = refl
    same tri-high tri-mid tri-low ()
    same tri-high tri-mid tri-mid refl = refl
    same tri-high tri-mid tri-high refl = refl
    same tri-high tri-high tri-low ()
    same tri-high tri-high tri-mid refl = refl
    same tri-high tri-high tri-high refl = refl

  -- Pointwise reconstruction, with the original orientation retained
  -- separately. No assumption of function extensionality is needed.
  reconstruct : ∀ {I : Set} (x : I → TriTruth) (a : I) →
    square (x a) ≡ tri-mid → ∀ i →
    mul (x a) (mul (x i) (x a)) ≡ x i
  reconstruct x a active i = reopen (x i) (x a) active
