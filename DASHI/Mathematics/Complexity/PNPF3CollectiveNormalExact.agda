module DASHI.Mathematics.Complexity.PNPF3CollectiveNormalExact where

-- Reuse the exact F3 vector and image owner. A pairwise factor graph
-- alone is not an independence certificate; agreement is on the entire
-- collective intersection. Native table/rank reification remains separate.
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Base369 using (TriTruth; tri-low; tri-mid; tri-high)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans; sym)
import DASHI.Foundations.Base369TriTruthField as F
import DASHI.Foundations.FiniteLinear.F3Subspace as L
import DASHI.Foundations.FiniteLinear.AntiDiagonalKernel as Scalar
import DASHI.Mathematics.Complexity.PNPF3SyndromeBoundaryExact as S
open S using (V; addV; minusV; negV; scaleV; syndromeSpace; restoreV)

exchangeTrit : ∀ a b c d →
  F.triAdd a b ≡ F.triAdd c d →
  F.triAdd (F.triNeg c) a ≡ F.triAdd (F.triNeg b) d
exchangeTrit a b c d eq =
  trans (sym (F.triAdd-identityʳ (F.triAdd (F.triNeg c) a)))
    (trans (cong (F.triAdd (F.triAdd (F.triNeg c) a)) (sym (F.triAdd-inverseˡ b)))
      (trans (L.addInterchange (F.triNeg c) a (F.triNeg b) b)
        (trans (cong (F.triAdd (F.triAdd (F.triNeg c) (F.triNeg b))) eq)
          (trans (sym (L.addInterchange (F.triNeg c) c (F.triNeg b) d))
            (trans (cong (λ x → F.triAdd x (F.triAdd (F.triNeg b) d))
              (F.triAdd-inverseˡ c))
              (F.triAdd-identityˡ (F.triAdd (F.triNeg b) d)))))))

exchangeV : ∀ {n} (a b c d : V n) → addV a b ≡ addV c d →
  minusV a c ≡ minusV d b
exchangeV [] [] [] [] refl = refl
exchangeV (a ∷ as) (b ∷ bs) (c ∷ cs) (d ∷ ds) eq =
  cong₂ _∷_ (exchangeTrit a b c d (cong head eq))
    (exchangeV as bs cs ds (cong tail eq))
  where
    head : ∀ {n} → V (suc n) → TriTruth
    head (x ∷ xs) = x
    tail : ∀ {n} → V (suc n) → V n
    tail (x ∷ xs) = xs

negScaleTrit : ∀ x → F.triMul tri-high x ≡ F.triNeg x
negScaleTrit tri-low = refl
negScaleTrit tri-mid = refl
negScaleTrit tri-high = refl

negScaleV : ∀ {n} (v : V n) → scaleV tri-high v ≡ negV v
negScaleV [] = refl
negScaleV (x ∷ xs) = cong₂ _∷_ (negScaleTrit x) (negScaleV xs)

differenceMember : ∀ {n} (U : L.F3Subspace (syndromeSpace n))
  {a c : V n} → L.Member U a → L.Member U c → L.Member U (minusV a c)
differenceMember U {a} {c} ha hc =
  transport (negScaleV c) (L.addMember U (L.scaleMember U tri-high hc) ha)
  where
    transport : ∀ {x y} → x ≡ y → L.Member U (addV x a) → L.Member U (addV y a)
    transport refl h = h

module Glue {n : Nat}
  (U W : L.F3Subspace (syndromeSpace n))
  (f g : L.F3LinearMap (syndromeSpace n) Scalar.scalarSpace)
  (agree : ∀ x → L.Member U x → L.Member W x → L.apply f x ≡ L.apply g x)
  where

  evaluatedRestore : ∀ (m : L.F3LinearMap (syndromeSpace n) Scalar.scalarSpace)
    x y → F.triAdd (L.apply m x) (L.apply m (minusV y x)) ≡ L.apply m y
  evaluatedRestore m x y =
    trans (sym (L.preservesAdd m x (minusV y x))) (cong (L.apply m) (restoreV x y))

  stable : ∀ a b c d → L.Member U a → L.Member W b →
    L.Member U c → L.Member W d → addV a b ≡ addV c d →
    F.triAdd (L.apply f a) (L.apply g b) ≡ F.triAdd (L.apply f c) (L.apply g d)
  stable a b c d ha hb hc hd eq =
    trans (cong (λ x → F.triAdd x (L.apply g b)) (sym (evaluatedRestore f c a)))
      (trans (sym (F.triAdd-assoc (L.apply f c) (L.apply f (minusV a c)) (L.apply g b)))
        (trans (cong (F.triAdd (L.apply f c))
          (trans (cong (λ x → F.triAdd x (L.apply g b)) evalEq)
            (F.triAdd-comm (L.apply g (minusV d b)) (L.apply g b))))
          (cong (F.triAdd (L.apply f c)) (evaluatedRestore g b d))))
    where
      diffEq = exchangeV a b c d eq
      inW : L.Member W (minusV a c)
      inW = transport (sym diffEq) (differenceMember W hd hb)
        where
          transport : ∀ {x y} → x ≡ y → L.Member W x → L.Member W y
          transport refl h = h
      evalEq : L.apply f (minusV a c) ≡ L.apply g (minusV d b)
      evalEq = trans (agree (minusV a c) (differenceMember U ha hc) inW)
        (cong (L.apply g) diffEq)


-- §96: the prime-field Frobenius is identity, not an extension-field
-- rotation. Use the original Base369 field and vector carrier.
module PrimeFrobenius where
  cube : TriTruth → TriTruth
  cube x = F.triMul x (F.triMul x x)

  cube-id : ∀ x → cube x ≡ x
  cube-id tri-low = refl
  cube-id tri-mid = refl
  cube-id tri-high = refl

  cubeV : ∀ {n} → V n → V n
  cubeV [] = []
  cubeV (x ∷ xs) = cube x ∷ cubeV xs

  cubeV-id : ∀ {n} (v : V n) → cubeV v ≡ v
  cubeV-id [] = refl
  cubeV-id (x ∷ xs) = cong₂ _∷_ (cube-id x) (cubeV-id xs)

  carry : TriTruth → TriTruth
  carry x = F.triAdd (cube x) (F.triNeg x)

  carry-zero : ∀ x → carry x ≡ F.triZero
  carry-zero x =
    trans (cong (λ z → F.triAdd z (F.triNeg x)) (cube-id x))
      (F.triAdd-inverseʳ x)


-- §97: a normalized leading coefficient exposes the row weight.
-- Lower-pivot rows have zero at that coordinate. A vanishing high
-- coordinate therefore forces the weight of the leading row to zero.
module DegreeFiltration where
  pivotWeight : ∀ w p t →
    p ≡ F.triOne → t ≡ F.triZero →
    F.triAdd (F.triMul w p) t ≡ w
  pivotWeight w .F.triOne .F.triZero refl refl =
    trans (F.triAdd-identityʳ (F.triMul w F.triOne))
      (F.triMul-identityʳ w)

  vanishingWeight : ∀ w p t →
    p ≡ F.triOne → t ≡ F.triZero →
    F.triAdd (F.triMul w p) t ≡ F.triZero →
    w ≡ F.triZero
  vanishingWeight w p t hp ht hz =
    trans (sym (pivotWeight w p t hp ht)) hz

  -- Exact cancellation example in the original ternary carrier.
  cancelQuadratic : ∀ x →
    F.triAdd (F.triAdd (F.triMul x x) x)
      (F.triNeg (F.triAdd (F.triMul x x) F.triOne))
      ≡ F.triAdd x (F.triNeg F.triOne)
  cancelQuadratic tri-low = refl
  cancelQuadratic tri-mid = refl
  cancelQuadratic tri-high = refl


-- §98: consume the original graph homomorphism and proper-paint owner,
-- not the equality-of-paint seam predicate. The signed edge difference
-- is nonzero precisely when the original palette edge is present.
module ColourTension where
  open import Data.Empty using (⊥)
  import Base369 as Base
  import DASHI.Reasoning.Dialectic27ThreeColourPantsSeamExact as Paint
  import DASHI.Combinatorics.Dialectic27PantsNativeGridAdjacencyExact as Grid
  import DASHI.Combinatorics.GraphColouringHomomorphismCoreExact as Graph
  import DASHI.Algebra.Trit as Trit
  import DASHI.Algebra.BalancedTernaryRankReconstructionExact as Rank
  import Data.Fin.Base as Fin
  open import Data.Vec.Base using (Vec)

  difference : Paint.Paint3 → Paint.Paint3 → TriTruth
  difference a b = F.triAdd (Paint.paintToTri b)
    (F.triNeg (Paint.paintToTri a))

  differentNonzero : ∀ {a b} → Grid.DifferentPaint a b →
    difference a b ≡ F.triZero → ⊥
  differentNonzero Grid.redGreen ()
  differentNonzero Grid.greenRed ()
  differentNonzero Grid.redBlue ()
  differentNonzero Grid.blueRed ()
  differentNonzero Grid.greenBlue ()
  differentNonzero Grid.blueGreen ()

  nonzeroDifferent : (a b : Paint.Paint3) →
    (difference a b ≡ F.triZero → ⊥) → Grid.DifferentPaint a b
  nonzeroDifferent Paint.red Paint.red h with h refl
  ... | ()
  nonzeroDifferent Paint.red Paint.green h = Grid.redGreen
  nonzeroDifferent Paint.red Paint.blue h = Grid.redBlue
  nonzeroDifferent Paint.green Paint.red h = Grid.greenRed
  nonzeroDifferent Paint.green Paint.green h with h refl
  ... | ()
  nonzeroDifferent Paint.green Paint.blue h = Grid.greenBlue
  nonzeroDifferent Paint.blue Paint.red h = Grid.blueRed
  nonzeroDifferent Paint.blue Paint.green h = Grid.blueGreen
  nonzeroDifferent Paint.blue Paint.blue h with h refl
  ... | ()

  graphTensionNonzero : ∀ {G : Graph.RelGraph}
    (h : Graph.GraphHom G Grid.paintPalette)
    {u v : Graph.Vertex G} → Graph.Adj G u v →
    difference (Graph.onVertex h u) (Graph.onVertex h v) ≡ F.triZero → ⊥
  graphTensionNonzero h edge = differentNonzero (Graph.preservesAdj h edge)

  -- Prime-field residue zero is tri-low, but the centered positional
  -- zero is Trit.zer, not the least rank digit. Preserve both tags.
  residueToBalanced : TriTruth → Trit.Trit
  residueToBalanced tri-low = Trit.zer
  residueToBalanced tri-mid = Trit.pos
  residueToBalanced tri-high = Trit.neg

  balancedToResidue : Trit.Trit → TriTruth
  balancedToResidue Trit.neg = tri-high
  balancedToResidue Trit.zer = tri-low
  balancedToResidue Trit.pos = tri-mid

  balancedWord : ∀ {n} → V n → Vec Trit.Trit n
  balancedWord [] = []
  balancedWord (a ∷ as) = residueToBalanced a ∷ balancedWord as

  residueWord : ∀ {n} → Vec Trit.Trit n → V n
  residueWord [] = []
  residueWord (a ∷ as) = balancedToResidue a ∷ residueWord as

  residueRoundTrip : ∀ {n} (as : V n) →
    residueWord (balancedWord as) ≡ as
  residueRoundTrip [] = refl
  residueRoundTrip (tri-low ∷ as) = cong (tri-low ∷_) (residueRoundTrip as)
  residueRoundTrip (tri-mid ∷ as) = cong (tri-mid ∷_) (residueRoundTrip as)
  residueRoundTrip (tri-high ∷ as) = cong (tri-high ∷_) (residueRoundTrip as)

  dualRank : ∀ {n} → V n → Fin.Fin (Rank.pow3Right n)
  dualRank as = Rank.rankWord (balancedWord as)

  dualUnrank : (n : Nat) → Fin.Fin (Rank.pow3Right n) → V n
  dualUnrank n i = residueWord (Rank.unrankWord n i)

  dualRankRoundTrip : ∀ {n} (as : V n) → dualUnrank n (dualRank as) ≡ as
  dualRankRoundTrip as = trans
    (cong residueWord (Rank.unrankRankWord (balancedWord as)))
    (residueRoundTrip as)

  centeredFourRank : Fin.toℕ
    (dualRank (tri-low ∷ tri-low ∷ tri-low ∷ tri-low ∷ [])) ≡ 40
  centeredFourRank = refl


  balancedRoundTrip : ∀ {n} (as : Vec Trit.Trit n) →
    balancedWord (residueWord as) ≡ as
  balancedRoundTrip [] = refl
  balancedRoundTrip (Trit.neg ∷ as) = cong (Trit.neg ∷_) (balancedRoundTrip as)
  balancedRoundTrip (Trit.zer ∷ as) = cong (Trit.zer ∷_) (balancedRoundTrip as)
  balancedRoundTrip (Trit.pos ∷ as) = cong (Trit.pos ∷_) (balancedRoundTrip as)

  dualUnrankRoundTrip : (n : Nat) (i : Fin.Fin (Rank.pow3Right n)) →
    dualRank (dualUnrank n i) ≡ i
  dualUnrankRoundTrip n i = trans
    (cong Rank.rankWord (balancedRoundTrip (Rank.unrankWord n i)))
    (Rank.rankUnrankWord n i)

  -- Also consume the original finite Karp palette, not only the
  -- specialized native pants-grid graph.
  open import Agda.Builtin.Bool using (true; false)
  import Data.Vec.Base as VecBase
  import DASHI.Mathematics.Complexity.Karp21FiniteColouringCliqueCoverExact as Karp
  import DASHI.Mathematics.Complexity.Karp21SimpleGraphComplementExact as Simple

  finPaint : Fin.Fin 3 → Paint.Paint3
  finPaint Fin.zero = Paint.red
  finPaint (Fin.suc Fin.zero) = Paint.green
  finPaint (Fin.suc (Fin.suc Fin.zero)) = Paint.blue

  finiteDifferent : (a b : Fin.Fin 3) →
    Karp.samePaletteColour a b ≡ false →
    Grid.DifferentPaint (finPaint a) (finPaint b)
  finiteDifferent Fin.zero Fin.zero ()
  finiteDifferent Fin.zero (Fin.suc Fin.zero) h = Grid.redGreen
  finiteDifferent Fin.zero (Fin.suc (Fin.suc Fin.zero)) h = Grid.redBlue
  finiteDifferent (Fin.suc Fin.zero) Fin.zero h = Grid.greenRed
  finiteDifferent (Fin.suc Fin.zero) (Fin.suc Fin.zero) ()
  finiteDifferent (Fin.suc Fin.zero) (Fin.suc (Fin.suc Fin.zero)) h = Grid.greenBlue
  finiteDifferent (Fin.suc (Fin.suc Fin.zero)) Fin.zero h = Grid.blueRed
  finiteDifferent (Fin.suc (Fin.suc Fin.zero)) (Fin.suc Fin.zero) h = Grid.blueGreen
  finiteDifferent (Fin.suc (Fin.suc Fin.zero)) (Fin.suc (Fin.suc Fin.zero)) ()

  finiteColouringEdgeNonzero : ∀ {n} (G : Simple.SimpleGraph n)
    (cs : Karp.ColourLabels n 3) →
    Karp.FiniteProperColouring G cs →
    (u v : Fin.Fin n) → (u ≡ v → ⊥) →
    Simple.adjacency G u v ≡ true →
    difference (finPaint (VecBase.lookup cs u))
      (finPaint (VecBase.lookup cs v)) ≡ F.triZero → ⊥
  finiteColouringEdgeNonzero G cs proper u v distinct edge =
    differentNonzero (finiteDifferent (VecBase.lookup cs u)
      (VecBase.lookup cs v) (proper u v distinct edge))


-- §99: the same-neighbourhood representative is a graph endomorphism
-- on the original source, not an assumed palette equivalence.
-- The executable quotient checks complete/empty class incidence.
module NeighbourhoodRetraction where
  import DASHI.Combinatorics.GraphColouringHomomorphismCoreExact as Graph

  module Source (G : Graph.RelGraph)
    (reverseEdge : ∀ {u v} → Graph.Adj G u v → Graph.Adj G v u)
    (representative : Graph.Vertex G → Graph.Vertex G)
    (sameNeighbours : ∀ {u v} →
      Graph.Adj G u v → Graph.Adj G (representative u) v)
    where

    preserve : ∀ {u v} → Graph.Adj G u v →
      Graph.Adj G (representative u) (representative v)
    preserve edge =
      reverseEdge (sameNeighbours (reverseEdge (sameNeighbours edge)))

    representativeHom : Graph.GraphHom G G
    representativeHom = Graph.graphHom representative preserve

    recolour : ∀ {Palette : Graph.RelGraph} →
      Graph.GraphHom G Palette → Graph.GraphHom G Palette
    recolour h = Graph.composeHom representativeHom h

    -- The original witness receiver can check each lifted edge.
    reopenEdge : ∀ {Palette : Graph.RelGraph}
      (h : Graph.GraphHom G Palette) {u v : Graph.Vertex G} →
      Graph.Adj G u v →
      Graph.Adj Palette (Graph.onVertex h (representative u))
        (Graph.onVertex h (representative v))
    reopenEdge h edge = Graph.preservesAdj h (preserve edge)


-- §100: a functional Boolean gate in the ORIGINAL prime field.
-- z = xor, w = and, s = neither; the field relation alone is not enough.
module FunctionalMotif where
  open import Agda.Builtin.Bool using (Bool; true; false)
  open import Data.Product using (_×_; _,_)
  bit : Bool → TriTruth
  bit false = tri-low
  bit true = tri-mid

  xorB : Bool → Bool → Bool
  xorB false b = b
  xorB true false = true
  xorB true true = false

  andB : Bool → Bool → Bool
  andB false b = false
  andB true b = b

  neitherB : Bool → Bool → Bool
  neitherB false false = true
  neitherB false true = false
  neitherB true b = false

  eq₁ : Bool → Bool → Bool → Bool → Set
  eq₁ a b z w =
    F.triAdd (bit a) (bit b) ≡
      F.triAdd (bit z) (F.triMul tri-high (bit w))

  eq₂ : Bool → Bool → Bool → Set
  eq₂ z w s = F.triAdd (F.triAdd (bit z) (bit w)) (bit s) ≡ tri-mid

  gateLift : ∀ a b → eq₁ a b (xorB a b) (andB a b) ×
    eq₂ (xorB a b) (andB a b) (neitherB a b)
  gateLift false false = refl , refl
  gateLift false true = refl , refl
  gateLift true false = refl , refl
  gateLift true true = refl , refl

  gateUnique : ∀ a b z w s → eq₁ a b z w → eq₂ z w s →
    (z ≡ xorB a b) × ((w ≡ andB a b) × (s ≡ neitherB a b))
  gateUnique false false false false false _ ()
  gateUnique false false false false true refl refl = refl , (refl , refl)
  gateUnique false false false true false () _
  gateUnique false false false true true () _
  gateUnique false false true false false () _
  gateUnique false false true false true () _
  gateUnique false false true true false _ ()
  gateUnique false false true true true _ ()
  gateUnique false true false false false () _
  gateUnique false true false false true () _
  gateUnique false true false true false () _
  gateUnique false true false true true () _
  gateUnique false true true false false refl refl = refl , (refl , refl)
  gateUnique false true true false true _ ()
  gateUnique false true true true false () _
  gateUnique false true true true true () _
  gateUnique true false false false false () _
  gateUnique true false false false true () _
  gateUnique true false false true false () _
  gateUnique true false false true true () _
  gateUnique true false true false false refl refl = refl , (refl , refl)
  gateUnique true false true false true _ ()
  gateUnique true false true true false () _
  gateUnique true false true true true () _
  gateUnique true true false false false () _
  gateUnique true true false false true () _
  gateUnique true true false true false refl refl = refl , (refl , refl)
  gateUnique true true false true true _ ()
  gateUnique true true true false false () _
  gateUnique true true true false true () _
  gateUnique true true true true false () _
  gateUnique true true true true true () _

  -- A fixed motif shape can be reused at each source occurrence;
  -- its actual coordinates are retained in the original source ABI.
  gateOutputExact : ∀ a b z w s → eq₁ a b z w → eq₂ z w s →
    w ≡ andB a b
  gateOutputExact a b z w s h k with gateUnique a b z w s h k
  ... | _ , (e , _) = e


  -- Full support is a signed Boolean fibre. The same reference sign
  -- is kept across all gates and all coordinates.
  reference : Bool → TriTruth
  reference false = tri-mid
  reference true = tri-high

  signedBit : Bool → Bool → TriTruth
  signedBit h b = F.triMul (reference h) (F.triAdd tri-mid (bit b))

  open import Data.Empty using (⊥)
  signedBitNonzero : ∀ h b → signedBit h b ≡ tri-low → ⊥
  signedBitNonzero false false ()
  signedBitNonzero false true ()
  signedBitNonzero true false ()
  signedBitNonzero true true ()

  signedBitReopen : ∀ h b →
    F.triAdd (F.triMul (reference h) (signedBit h b)) tri-high ≡ bit b
  signedBitReopen false false = refl
  signedBitReopen false true = refl
  signedBitReopen true false = refl
  signedBitReopen true true = refl

  import DASHI.Foundations.TernaryGolay.ExplicitCode729 as Golay
  import DASHI.Foundations.TernaryGolay.TernaryGolayWeightEnumerator as Weight

  -- Consume the original actual weight enumerator, not an assumed
  -- general MacWilliams theorem or identification with arbitrary codes.
  originalGolayFullSupport :
    Golay.countWeight 12 Golay.allCodewords ≡
      Weight.coefficient12 Weight.ternaryGolayWeightEnumerator
  originalGolayFullSupport = Weight.coefficient12Computed


-- §101: exact signed contraction in the original F3 carrier.
-- The active coordinates are actual nonzero information-set entries.
module PrimalSignedContraction where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Empty using (⊥)
  open import Data.Unit using (⊤; tt)
  import DASHI.Core.RecoverableQuotientCompositionExact as R
  open FunctionalMotif using (reference; xorB)

  record SignedPair (s : Bool) : Set where
    constructor signedPair
    field
      left right : Bool
      nonzero : F.triAdd (reference left)
        (F.triMul (reference s) (reference right)) ≡ tri-low → ⊥
  open SignedPair

  -- The coefficient sign is fixed by the original linear form.
  -- Every admitted pair has exactly one retained sign.
  reopenPair : (s x : Bool) → SignedPair s
  reopenPair false false = signedPair false false (λ ())
  reopenPair false true = signedPair true true (λ ())
  reopenPair true false = signedPair false true (λ ())
  reopenPair true true = signedPair true false (λ ())

  reopenPairExact : ∀ s (p : SignedPair s) →
    right (reopenPair s (left p)) ≡ right p
  reopenPairExact false (signedPair false false h) = refl
  reopenPairExact false (signedPair false true h) with h refl
  ... | ()
  reopenPairExact false (signedPair true false h) with h refl
  ... | ()
  reopenPairExact false (signedPair true true h) = refl
  reopenPairExact true (signedPair false false h) with h refl
  ... | ()
  reopenPairExact true (signedPair false true h) = refl
  reopenPairExact true (signedPair true false h) = refl
  reopenPairExact true (signedPair true true h) with h refl
  ... | ()

  -- Avoid equality of arbitrary proof functions: recover the actual
  -- coordinate pair, not proof irrelevance. The generic quotient
  -- owner can therefore be used without extra axioms.
  PairCoordinates : Set
  PairCoordinates = Bool

  signedCoordinateProjection : (s : Bool) →
    R.ExactRecoverableProjection PairCoordinates PairCoordinates
  signedCoordinateProjection s = R.exactRecoverableProjection
    ⊤ (xorB s) (λ _ → tt) (λ x _ → xorB s x) inverse
    where
    inverse : (x : Bool) → xorB s (xorB s x) ≡ x
    inverse x with s | x
    ... | false | false = refl
    ... | false | true = refl
    ... | true | false = refl
    ... | true | true = refl

  -- At the same chronological cut, the future is the same vector.
  -- Matching the complete crossing residual is sufficient; matching
  -- an unrelated scalar checksum is not.
  sameContinuation : ∀ {n} (p q suffix : V n) →
    p ≡ q → addV p suffix ≡ addV q suffix
  sameContinuation p q suffix e = cong (λ t → addV t suffix) e


-- §102: use the original dependent support/sign codec and tagged phase
-- source. The choice +1 -> zeta, -1 -> zetaSquared is a chart, not
-- an identification of F3 addition with complex addition.
module MaskSignConsumer where
  import DASHI.Codec.TriadicMaskSignFactorization as M
  import DASHI.Analysis.RHGRHIndexedZeroZetaPhaseResidualWeldExact as Z
  import DASHI.Moonshine.Monster3BZeroZetaSquaredC3SeparationExact as Modes
  import DASHI.Analysis.ZetaIrrationalFibreCommutingSquareBidiExact as Square
  open import Agda.Builtin.Bool using (Bool; false; true)
  open ColourTension using (residueToBalanced; balancedToResidue)
  open FunctionalMotif using (reference)

  encode : TriTruth → M.FactorizedTrit
  encode a = M.encodeTrit (residueToBalanced a)

  decode : M.FactorizedTrit → TriTruth
  decode a = balancedToResidue (M.decodeTrit a)

  roundtrip : ∀ a → decode (encode a) ≡ a
  roundtrip tri-low = refl
  roundtrip tri-mid = refl
  roundtrip tri-high = refl

  inverse : ∀ a → encode (decode a) ≡ a
  inverse M.inactive = refl
  inverse (M.active M.positive) = refl
  inverse (M.active M.negative) = refl

  fieldPhase : TriTruth → Z.Mode
  fieldPhase tri-low = Z.zeroMode
  fieldPhase tri-mid = Z.zetaMode
  fieldPhase tri-high = Z.zetaSquaredMode

  phaseSupport : Z.Mode → Nat
  phaseSupport Modes.scalarZero = 0
  phaseSupport (Modes.nonzeroPhase _) = 1

  supportCommutes : ∀ a → M.isActive (encode a) ≡ phaseSupport (fieldPhase a)
  supportCommutes tri-low = refl
  supportCommutes tri-mid = refl
  supportCommutes tri-high = refl

  supportSquare : Square.StageCommutingSquare TriTruth M.FactorizedTrit Z.Mode Nat
  supportSquare = record
    { toCoarse = encode
    ; toFine = fieldPhase
    ; observeCoarse = M.isActive
    ; observeFine = phaseSupport
    ; commute = supportCommutes
    }

  fieldReflection : ∀ a → fieldPhase (F.triNeg a) ≡ Z.reflectMode (fieldPhase a)
  fieldReflection tri-low = refl
  fieldReflection tri-mid = sym Z.reflectZeta
  fieldReflection tri-high = sym Z.reflectZetaSquared

  activeSign : ∀ b → M.isActive (encode (reference b)) ≡ 1
  activeSign false = refl
  activeSign true = refl

  -- A normalized suffix form forbids a field residue. When the suffix
  -- has just one active sign, forbidding zero is redundant.
  open import Data.Empty using (⊥)
  unaryZeroRedundant : ∀ b → reference b ≡ tri-low → ⊥
  unaryZeroRedundant false ()
  unaryZeroRedundant true ()


-- §103: situated restriction is an action on the *consumer* of a
-- forbidden set. This uses the original context/base-change owner.
module SituatedResidual where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Product using (_×_; _,_; proj₁; proj₂)
  import DASHI.Core.ConsumerQuotientBaseChangeExact as BC
  import DASHI.Core.ConsumerDescentMinimalObserverExact as D
  open FunctionalMotif using (reference)

  Mask : Set
  Mask = TriTruth → Bool

  shift : TriTruth → Mask → Mask
  shift c m t = m (F.triAdd t c)

  shiftCompose : ∀ c d m t →
    shift d (shift c m) t ≡ shift (F.triAdd d c) m t
  shiftCompose c d m t = cong m (sym (F.triAdd-assoc t d c))

  -- Unary observation retains only the two active values. The zero
  -- flag is deliberately outside this consumer.
  activeView : Mask → Bool × Bool
  activeView m = m tri-mid , m tri-high

  select : Bool → Bool × Bool → Bool
  select false = proj₁
  select true = proj₂

  activeRead : (b : Bool) → Mask → Bool
  activeRead b m = m (reference b)

  activeRestriction : (b : Bool) →
    BC.ConsumerBaseChange (activeRead b) activeView (λ x → x)
  activeRestriction false = BC.consumerBaseChange (select false) (λ m → refl)
  activeRestriction true = BC.consumerBaseChange (select true) (λ m → refl)

  activeSufficient : (b : Bool) →
    D.ConsumerSufficient activeView (activeRead b)
  activeSufficient b =
    BC.baseChangeImpliesFibreCompatibility (activeRestriction b)

  -- A future test is evaluated by exactly the same transport even
  -- when the selected observation has changed.
  readAfterTwoRestrictions : ∀ c d m b →
    activeRead b (shift d (shift c m)) ≡
    activeRead b (shift (F.triAdd d c) m)
  readAfterTwoRestrictions c d m b = shiftCompose c d m (reference b)


-- §104: actual finite-field synthesis rule on the existing 27-cell.
-- The selected additive face is a relation, not the bare pair boundary.
module RecursiveHyperfabricSynthesis where
  open import Data.Product using (Σ; _×_; _,_)
  open import Data.Empty using (⊥)
  import DASHI.Reasoning.TernaryComparisonSynthesisExact as Syn
  import DASHI.Foundations.TernaryGolay.GolaySelfDualSubspace as Golay
  import DASHI.Foundations.TernaryGolay.CodeBoundary as GB
  import DASHI.Foundations.TernaryGolay.ExplicitCode729 as GE

  additiveRule : Syn.TotalSynthesisRule
  additiveRule = Syn.totalSynthesisRule F.triAdd

  synthesizeCell : TriTruth → TriTruth → Syn.SynthesisChoice27
  synthesizeCell a b = Syn.applySynthesisRule additiveRule (a , b)

  cellBoundary : ∀ a b →
    Syn.comparisonOfSynthesis (synthesizeCell a b) ≡ (a , b)
  cellBoundary a b = Syn.everyComparisonReceivesSynthesis additiveRule (a , b)

  cellFace : ∀ a b →
    Syn.synthesisCoordinate (synthesizeCell a b) ≡ F.triAdd a b
  cellFace a b = refl

  -- Existence and unique readback for the selected joint face.
  Face : TriTruth → TriTruth → TriTruth → Set
  Face a b c = c ≡ F.triAdd a b

  faceLift : ∀ a b → Σ TriTruth (Face a b)
  faceLift a b = F.triAdd a b , refl

  faceUnique : ∀ a b c d → Face a b c → Face a b d → c ≡ d
  faceUnique a b c d h k = trans h (sym k)

  -- All three pair projections are surjective, but the full face is
  -- not the full 27-cell. This is a literal pairwise-gluing countermodel.
  leftOutputCompletion : ∀ a c → Σ TriTruth (λ b → Face a b c)
  leftOutputCompletion a c = F.triAdd (F.triNeg a) c , proof a c
    where
    proof : ∀ x y → y ≡ F.triAdd x (F.triAdd (F.triNeg x) y)
    proof tri-low tri-low = refl
    proof tri-low tri-mid = refl
    proof tri-low tri-high = refl
    proof tri-mid tri-low = refl
    proof tri-mid tri-mid = refl
    proof tri-mid tri-high = refl
    proof tri-high tri-low = refl
    proof tri-high tri-mid = refl
    proof tri-high tri-high = refl

  rightOutputCompletion : ∀ b c → Σ TriTruth (λ a → Face a b c)
  rightOutputCompletion b c = F.triAdd c (F.triNeg b) , proof b c
    where
    proof : ∀ x y → y ≡ F.triAdd (F.triAdd y (F.triNeg x)) x
    proof tri-low tri-low = refl
    proof tri-low tri-mid = refl
    proof tri-low tri-high = refl
    proof tri-mid tri-low = refl
    proof tri-mid tri-mid = refl
    proof tri-mid tri-high = refl
    proof tri-high tri-low = refl
    proof tri-high tri-mid = refl
    proof tri-high tri-high = refl

  faceNotAll : Face tri-low tri-low tri-mid → ⊥
  faceNotAll ()

  -- Two compatible recursive parenthesizations give exactly the same
  -- root value. Their source occurrence maps remain distinct.
  reassociate : ∀ a b c →
    F.triAdd (F.triAdd a b) c ≡ F.triAdd a (F.triAdd b c)
  reassociate a b c = sym (F.triAdd-assoc a b c)

  data SumTree : Set where
    leaf : TriTruth → SumTree
    join : SumTree → SumTree → SumTree

  evaluate : SumTree → TriTruth
  evaluate (leaf a) = a
  evaluate (join a b) = F.triAdd (evaluate a) (evaluate b)

  data Lift : SumTree → TriTruth → Set where
    leafLift : (a : TriTruth) → Lift (leaf a) a
    joinLift : ∀ {a b x y} → Lift a x → Lift b y →
      Lift (join a b) (F.triAdd x y)

  liftExact : ∀ {t x} → Lift t x → x ≡ evaluate t
  liftExact (leafLift a) = refl
  liftExact (joinLift a b) = cong₂ F.triAdd (liftExact a) (liftExact b)

  liftTree : (t : SumTree) → Σ TriTruth (Lift t)
  liftTree (leaf a) = a , leafLift a
  liftTree (join a b) with liftTree a | liftTree b
  ... | x , p | y , q = F.triAdd x y , joinLift p q

  liftRootUnique : ∀ t a b → Lift t a → Lift t b → a ≡ b
  liftRootUnique t a b p q = trans (liftExact p) (sym (liftExact q))

  treeReassociate : ∀ a b c →
    evaluate (join (join a b) c) ≡ evaluate (join a (join b c))
  treeReassociate a b c = reassociate (evaluate a) (evaluate b) (evaluate c)

  -- Keep the actual special-code reconstruction separately typed.
  golayTailReadback : (word : GB.Word12) →
    Golay.AllDotsZero word GE.generatorRows →
    Golay.dualEncode (Golay.tailMessage word) ≡ word
  golayTailReadback = Golay.dualNormalForm


-- §105: repeated projective directions admit all ternary sums.
-- Original leaves remain active Boolean signs.
module ProjectiveColumnWitness where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Product using (Σ; _,_)
  open FunctionalMotif using (reference)

  pairSection : (t : TriTruth) →
    Σ Bool (λ a → Σ Bool (λ b →
      F.triAdd (reference a) (reference b) ≡ t))
  pairSection tri-low = false , true , refl
  pairSection tri-mid = true , true , refl
  pairSection tri-high = false , false , refl

  -- Any already-fixed prefix contributes the single residue p.
  prefixSection : (p t : TriTruth) →
    Σ Bool (λ a → Σ Bool (λ b →
      F.triAdd p (F.triAdd (reference a) (reference b)) ≡ t))
  prefixSection tri-low tri-low = false , true , refl
  prefixSection tri-low tri-mid = true , true , refl
  prefixSection tri-low tri-high = false , false , refl
  prefixSection tri-mid tri-low = false , false , refl
  prefixSection tri-mid tri-mid = false , true , refl
  prefixSection tri-mid tri-high = true , true , refl
  prefixSection tri-high tri-low = true , true , refl
  prefixSection tri-high tri-mid = false , false , refl
  prefixSection tri-high tri-high = false , true , refl

  scaledPrefixSection : (p : TriTruth) (s u : Bool) (t : TriTruth) →
    Σ Bool (λ a → Σ Bool (λ b →
      F.triAdd p (F.triAdd (F.triMul (reference s) (reference a))
        (F.triMul (reference u) (reference b))) ≡ t))
  scaledPrefixSection tri-low false false tri-low = false , true , refl
  scaledPrefixSection tri-low false false tri-mid = true , true , refl
  scaledPrefixSection tri-low false false tri-high = false , false , refl
  scaledPrefixSection tri-low false true tri-low = false , false , refl
  scaledPrefixSection tri-low false true tri-mid = true , false , refl
  scaledPrefixSection tri-low false true tri-high = false , true , refl
  scaledPrefixSection tri-low true false tri-low = true , true , refl
  scaledPrefixSection tri-low true false tri-mid = false , true , refl
  scaledPrefixSection tri-low true false tri-high = true , false , refl
  scaledPrefixSection tri-low true true tri-low = true , false , refl
  scaledPrefixSection tri-low true true tri-mid = false , false , refl
  scaledPrefixSection tri-low true true tri-high = true , true , refl
  scaledPrefixSection tri-mid false false tri-low = false , false , refl
  scaledPrefixSection tri-mid false false tri-mid = false , true , refl
  scaledPrefixSection tri-mid false false tri-high = true , true , refl
  scaledPrefixSection tri-mid false true tri-low = false , true , refl
  scaledPrefixSection tri-mid false true tri-mid = false , false , refl
  scaledPrefixSection tri-mid false true tri-high = true , false , refl
  scaledPrefixSection tri-mid true false tri-low = true , false , refl
  scaledPrefixSection tri-mid true false tri-mid = true , true , refl
  scaledPrefixSection tri-mid true false tri-high = false , true , refl
  scaledPrefixSection tri-mid true true tri-low = true , true , refl
  scaledPrefixSection tri-mid true true tri-mid = true , false , refl
  scaledPrefixSection tri-mid true true tri-high = false , false , refl
  scaledPrefixSection tri-high false false tri-low = true , true , refl
  scaledPrefixSection tri-high false false tri-mid = false , false , refl
  scaledPrefixSection tri-high false false tri-high = false , true , refl
  scaledPrefixSection tri-high false true tri-low = true , false , refl
  scaledPrefixSection tri-high false true tri-mid = false , true , refl
  scaledPrefixSection tri-high false true tri-high = false , false , refl
  scaledPrefixSection tri-high true false tri-low = false , true , refl
  scaledPrefixSection tri-high true false tri-mid = true , false , refl
  scaledPrefixSection tri-high true false tri-high = true , true , refl
  scaledPrefixSection tri-high true true tri-low = false , false , refl
  scaledPrefixSection tri-high true true tri-mid = true , true , refl
  scaledPrefixSection tri-high true true tri-high = true , false , refl

  directionMerge : (v a b : TriTruth) →
    F.triAdd (F.triMul v a) (F.triMul v b) ≡
    F.triMul v (F.triAdd a b)
  directionMerge tri-low tri-low tri-low = refl
  directionMerge tri-low tri-low tri-mid = refl
  directionMerge tri-low tri-low tri-high = refl
  directionMerge tri-low tri-mid tri-low = refl
  directionMerge tri-low tri-mid tri-mid = refl
  directionMerge tri-low tri-mid tri-high = refl
  directionMerge tri-low tri-high tri-low = refl
  directionMerge tri-low tri-high tri-mid = refl
  directionMerge tri-low tri-high tri-high = refl
  directionMerge tri-mid tri-low tri-low = refl
  directionMerge tri-mid tri-low tri-mid = refl
  directionMerge tri-mid tri-low tri-high = refl
  directionMerge tri-mid tri-mid tri-low = refl
  directionMerge tri-mid tri-mid tri-mid = refl
  directionMerge tri-mid tri-mid tri-high = refl
  directionMerge tri-mid tri-high tri-low = refl
  directionMerge tri-mid tri-high tri-mid = refl
  directionMerge tri-mid tri-high tri-high = refl
  directionMerge tri-high tri-low tri-low = refl
  directionMerge tri-high tri-low tri-mid = refl
  directionMerge tri-high tri-low tri-high = refl
  directionMerge tri-high tri-mid tri-low = refl
  directionMerge tri-high tri-mid tri-mid = refl
  directionMerge tri-high tri-mid tri-high = refl
  directionMerge tri-high tri-high tri-low = refl
  directionMerge tri-high tri-high tri-mid = refl
  directionMerge tri-high tri-high tri-high = refl


-- §106: six distinct projective directions, not repeated columns.
module BinaryCubeSaturation where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Product using (Σ; _,_; _×_)
  import DASHI.ComputerScience.BinaryBalancedTernarySubcarrierExact as Binary
  import DASHI.Foundations.Base369BinaryTernaryRefinement as Resolution
  open FunctionalMotif using (reference)

  -- Original binary/ternary resolution counts, not a base conversion.
  binaryCount : Resolution.sectorCount (Resolution.resolution23 6 0) ≡ 64
  binaryCount = refl
  ternaryCount : Resolution.sectorCount (Resolution.resolution23 0 3) ≡ 27
  ternaryCount = refl

  record SixSigns : Set where
    constructor signs
    field a b c d e f : Bool
  open SixSigns

  sum3 : TriTruth → TriTruth → TriTruth → TriTruth
  sum3 x y z = F.triAdd x (F.triAdd y z)

  xValue : SixSigns → TriTruth
  xValue s = sum3 (reference (a s)) (reference (d s)) (reference (e s))
  yValue : SixSigns → TriTruth
  yValue s = sum3 (reference (b s)) (reference (d s)) (reference (f s))
  zValue : SixSigns → TriTruth
  zValue s = sum3 (reference (c s)) (reference (e s)) (reference (f s))

  -- A constructive section for every point of the whole ternary cube.
  section : (x y z : TriTruth) → Σ SixSigns (λ s →
    (xValue s ≡ x) × ((yValue s ≡ y) × (zValue s ≡ z)))
  section tri-low tri-low tri-low = signs false false false false false false , refl , refl , refl
  section tri-low tri-low tri-mid = signs false false true false false false , refl , refl , refl
  section tri-low tri-low tri-high = signs true true false true true true , refl , refl , refl
  section tri-low tri-mid tri-low = signs false true false false false false , refl , refl , refl
  section tri-low tri-mid tri-mid = signs false true true false false false , refl , refl , refl
  section tri-low tri-mid tri-high = signs true false true true true false , refl , refl , refl
  section tri-low tri-high tri-low = signs true false true true true true , refl , refl , refl
  section tri-low tri-high tri-mid = signs true true false true true false , refl , refl , refl
  section tri-low tri-high tri-high = signs true true true true true false , refl , refl , refl
  section tri-mid tri-low tri-low = signs true false false false false false , refl , refl , refl
  section tri-mid tri-low tri-mid = signs true false true false false false , refl , refl , refl
  section tri-mid tri-low tri-high = signs false false true false true false , refl , refl , refl
  section tri-mid tri-mid tri-low = signs true true false false false false , refl , refl , refl
  section tri-mid tri-mid tri-mid = signs true true true false false false , refl , refl , refl
  section tri-mid tri-mid tri-high = signs false true true false true false , refl , refl , refl
  section tri-mid tri-high tri-low = signs false true false true false false , refl , refl , refl
  section tri-mid tri-high tri-mid = signs false true true true false false , refl , refl , refl
  section tri-mid tri-high tri-high = signs true true true false false true , refl , refl , refl
  section tri-high tri-low tri-low = signs false true true true true true , refl , refl , refl
  section tri-high tri-low tri-mid = signs true false false false true false , refl , refl , refl
  section tri-high tri-low tri-high = signs true false true false true false , refl , refl , refl
  section tri-high tri-mid tri-low = signs true false false true false false , refl , refl , refl
  section tri-high tri-mid tri-mid = signs true false true true false false , refl , refl , refl
  section tri-high tri-mid tri-high = signs true true true false true false , refl , refl , refl
  section tri-high tri-high tri-low = signs true true false true false false , refl , refl , refl
  section tri-high tri-high tri-mid = signs true true true true false false , refl , refl , refl
  section tri-high tri-high tri-high = signs false true true true true false , refl , refl , refl

  -- The image's row reversal is the original complement, applied
  -- to the first bit of each local acceptance pair.
  accept : Bool → Bool → Bool
  accept false false = false
  accept false true = true
  accept true false = true
  accept true true = true

  subsetBit : Bool → Bool → Bool
  subsetBit false _ = true
  subsetBit true v = v

  rowComplement : (a b : Bool) →
    accept (Binary.boolComplement a) b ≡ subsetBit a b
  rowComplement false false = refl
  rowComplement false true = refl
  rowComplement true false = refl
  rowComplement true true = refl


-- §107: the three inhabited Boolean zeta cells are precisely one
-- balanced trit. Reuse the actual codec kernel and its inversion.
module ZetaKernelChart where
  open import Agda.Builtin.Nat using (zero)
  open import Agda.Builtin.Bool using (Bool; false; true)
  import DASHI.Codec.TriadicPAdicCodec as C
  import DASHI.Algebra.Trit as T
  import DASHI.Reasoning.Trialectic369DyadicKernel4DescentCountExact as D
  import DASHI.Foundations.Base369BinaryTernaryRefinement as R

  data Cell : Set where
    low middle high : Cell

  row : Cell → Bool
  row low = false
  row middle = false
  row high = true

  column : Cell → Bool
  column low = false
  column middle = true
  column high = true

  toTrit : Cell → T.Trit
  toTrit low = T.neg
  toTrit middle = T.zer
  toTrit high = T.pos

  fromTrit : T.Trit → Cell
  fromTrit T.neg = low
  fromTrit T.zer = middle
  fromTrit T.pos = high

  cellRoundTrip : ∀ c → fromTrit (toTrit c) ≡ c
  cellRoundTrip low = refl
  cellRoundTrip middle = refl
  cellRoundTrip high = refl

  tritRoundTrip : ∀ t → toTrit (fromTrit t) ≡ t
  tritRoundTrip T.neg = refl
  tritRoundTrip T.zer = refl
  tritRoundTrip T.pos = refl

  reflectCell : Cell → Cell
  reflectCell low = high
  reflectCell middle = middle
  reflectCell high = low

  reflectExact : ∀ c → toTrit (reflectCell c) ≡ T.inv (toTrit c)
  reflectExact low = refl
  reflectExact middle = refl
  reflectExact high = refl

  inhabited : ∀ c → BinaryCubeSaturation.subsetBit (row c) (column c) ≡ true
  inhabited low = refl
  inhabited middle = refl
  inhabited high = refl

  data Address : Nat → Set where
    empty : Address zero
    cons : ∀ {n} → Cell → Address n → Address (suc n)

  encode : ∀ {n} → Address n → C.Kernel n
  encode empty = C.[]ᵥ
  encode (cons c cs) = C._∷ᵥ_ (toTrit c) (encode cs)

  decode : ∀ {n} → C.Kernel n → Address n
  decode C.[]ᵥ = empty
  decode (C._∷ᵥ_ t ts) = cons (fromTrit t) (decode ts)

  encodeDecode : ∀ {n} (k : C.Kernel n) → encode (decode k) ≡ k
  encodeDecode C.[]ᵥ = refl
  encodeDecode (C._∷ᵥ_ t ts) rewrite tritRoundTrip t | encodeDecode ts = refl

  decodeEncode : ∀ {n} (a : Address n) → decode (encode a) ≡ a
  decodeEncode empty = refl
  decodeEncode (cons c cs) rewrite cellRoundTrip c | decodeEncode cs = refl

  kernel4Count : D.localChartStateCount ≡ 81
  kernel4Count = D.localChartStateCountIs81

  kernel5Count : R.sectorCount (R.resolution23 0 5) ≡ 243
  kernel5Count = refl

  overlapCount : D.globalStateCount ≡ 19683
  overlapCount = D.globalStateCountIs19683

  -- Boolean truth-table duality for the actual two-predecessor
  -- acquisition step. This is pointwise, not a uniform size bound.
  complement : Bool → Bool
  complement false = true
  complement true = false

  either : Bool → Bool → Bool
  either false b = b
  either true b = true

  both : Bool → Bool → Bool
  both false b = false
  both true b = b

  missingStep : ∀ a b → complement (either a b) ≡
    both (complement a) (complement b)
  missingStep false false = refl
  missingStep false true = refl
  missingStep true false = refl
  missingStep true true = refl


-- §108: additive conservation of actual dyadic contributions is
-- original overlap equality after the appropriate antipodal rechart.
module DyadicContributionDescent where
  import DASHI.Foundations.SSPTritCarrier as T
  import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as A
  import DASHI.Reasoning.Trialectic369DescentNaturalityExact as D

  residue : T.SSPTrit → TriTruth
  residue T.sspNegOne = tri-high
  residue T.sspZero = tri-low
  residue T.sspPosOne = tri-mid

  conserve : (a b : T.SSPTrit) →
    F.triAdd (residue a) (residue b) ≡ tri-low →
    a ≡ A.strictAntipode b
  conserve T.sspNegOne T.sspNegOne ()
  conserve T.sspNegOne T.sspZero ()
  conserve T.sspNegOne T.sspPosOne refl = refl
  conserve T.sspZero T.sspNegOne ()
  conserve T.sspZero T.sspZero refl = refl
  conserve T.sspZero T.sspPosOne ()
  conserve T.sspPosOne T.sspNegOne refl = refl
  conserve T.sspPosOne T.sspZero ()
  conserve T.sspPosOne T.sspPosOne ()

  normalizeBC : D.BCSection → D.BCSection
  normalizeBC b = D.bc-section (A.strictAntipode (D.bbBC b))
    (D.bc b) (D.cb b) (D.ccBC b)

  normalizeCA : D.CASection → D.CASection
  normalizeCA c = D.ca-section (A.strictAntipode (D.ccCA c))
    (D.ca c) (D.ac c) (A.strictAntipode (D.aaCA c))

  matching : (a : D.ABSection) (b : D.BCSection) (c : D.CASection) →
    F.triAdd (residue (D.aaAB a)) (residue (D.aaCA c)) ≡ tri-low →
    F.triAdd (residue (D.bbAB a)) (residue (D.bbBC b)) ≡ tri-low →
    F.triAdd (residue (D.ccBC b)) (residue (D.ccCA c)) ≡ tri-low →
    D.DyadicMatchingFamily
  matching a b c ha hb hc = D.dyadic-matching-family a (normalizeBC b)
    (normalizeCA c) (conserve (D.aaAB a) (D.aaCA c) ha)
    (conserve (D.bbAB a) (D.bbBC b) hb)
    (conserve (D.ccBC b) (D.ccCA c) hc)

  reopenBC : (b : D.BCSection) → normalizeBC (normalizeBC b) ≡ b
  reopenBC (D.bc-section bb bc cb cc)
    rewrite A.strictAntipodeInvolutive bb = refl

  reopenCA : (c : D.CASection) → normalizeCA (normalizeCA c) ≡ c
  reopenCA (D.ca-section cc ca ac aa)
    rewrite A.strictAntipodeInvolutive cc
          | A.strictAntipodeInvolutive aa = refl

  -- Exact original gluing and reconstruction, retaining the original
  -- signed local values, not only their common projection.
  recoverBC : (f : D.DyadicMatchingFamily) →
    normalizeBC (D.restrictBC (D.glueDyadic f)) ≡ normalizeBC (D.localBC f)
  recoverBC f = cong normalizeBC (D.glueRestrictBC f)

  recoverCA : (f : D.DyadicMatchingFamily) →
    normalizeCA (D.restrictCA (D.glueDyadic f)) ≡ normalizeCA (D.localCA f)
  recoverCA f = cong normalizeCA (D.glueRestrictCA f)


-- §109: normalized triangular observation coordinates have a total
-- section of arbitrary depth. Free nondemanded coordinates are fixed
-- before this chart is evaluated; actual sign membership is separate.
module ObservedTriangularSection where
  open import Agda.Builtin.Nat using (zero)
  open import Data.Product using (Σ; _,_)

  sub : TriTruth → TriTruth → TriTruth
  sub q t = F.triAdd q (F.triNeg t)

  restore : ∀ q t → F.triAdd (sub q t) t ≡ q
  restore tri-low tri-low = refl
  restore tri-low tri-mid = refl
  restore tri-low tri-high = refl
  restore tri-mid tri-low = refl
  restore tri-mid tri-mid = refl
  restore tri-mid tri-high = refl
  restore tri-high tri-low = refl
  restore tri-high tri-mid = refl
  restore tri-high tri-high = refl

  undo : ∀ q t → sub (F.triAdd q t) t ≡ q
  undo tri-low tri-low = refl
  undo tri-low tri-mid = refl
  undo tri-low tri-high = refl
  undo tri-mid tri-low = refl
  undo tri-mid tri-mid = refl
  undo tri-mid tri-high = refl
  undo tri-high tri-low = refl
  undo tri-high tri-mid = refl
  undo tri-high tri-high = refl

  data Chart : Nat → Set where
    end : Chart zero
    pivot : ∀ {n} → (V n → TriTruth) → Chart n → Chart (suc n)

  observe : ∀ {n} → Chart n → V n → V n
  observe end [] = []
  observe (pivot tail rest) (x ∷ xs) =
    F.triAdd x (tail xs) ∷ observe rest xs

  reopen : ∀ {n} → Chart n → V n → V n
  reopen end [] = []
  reopen (pivot tail rest) (q ∷ qs) =
    sub q (tail (reopen rest qs)) ∷ reopen rest qs

  observeReopen : ∀ {n} (c : Chart n) (q : V n) →
    observe c (reopen c q) ≡ q
  observeReopen end [] = refl
  observeReopen (pivot tail rest) (q ∷ qs) =
    cong₂ _∷_ (restore q (tail (reopen rest qs))) (observeReopen rest qs)

  reopenObserve : ∀ {n} (c : Chart n) (x : V n) →
    reopen c (observe c x) ≡ x
  reopenObserve end [] = refl
  reopenObserve (pivot tail rest) (x ∷ xs)
    rewrite reopenObserve rest xs = cong₂ _∷_ (undo x (tail xs)) refl

  -- Changing coordinates does not delete the actual membership test.
  acquire : ∀ {n} (c : Chart n) (P : V n → Set) →
    Σ (V n) (λ q → P (reopen c q)) → Σ (V n) P
  acquire c P (q , proof) = reopen c q , proof

  -- Both signs in a local source span its original direction:
  -- the difference of the two translated signs is the direction itself.
  signedDifference : ∀ t v →
    sub (F.triAdd t (F.triNeg v)) (F.triAdd t v) ≡ v
  signedDifference tri-low tri-low = refl
  signedDifference tri-low tri-mid = refl
  signedDifference tri-low tri-high = refl
  signedDifference tri-mid tri-low = refl
  signedDifference tri-mid tri-mid = refl
  signedDifference tri-mid tri-high = refl
  signedDifference tri-high tri-low = refl
  signedDifference tri-high tri-mid = refl
  signedDifference tri-high tri-high = refl

  signedDifferenceV : ∀ {n} (t v : V n) →
    minusV (addV t (negV v)) (addV t v) ≡ v
  signedDifferenceV [] [] = refl
  signedDifferenceV (t ∷ ts) (v ∷ vs) =
    cong₂ _∷_
      (trans (F.triAdd-comm (F.triNeg (F.triAdd t v))
               (F.triAdd t (F.triNeg v))) (signedDifference t v))
      (signedDifferenceV ts vs)


-- §109: literal graph colouring is already a nonlinear residual
-- of two-sign saturated vertex blocks and active edge signs.
module ColouringResidual where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Product using (Σ; _,_; proj₁; proj₂)
  open import Data.Empty using (⊥; ⊥-elim)
  import DASHI.Combinatorics.GraphColouringHomomorphismCoreExact as G
  open FunctionalMotif using (reference)
  open ProjectiveColumnWitness using (pairSection)
  open ObservedTriangularSection using (sub)

  Different : TriTruth → TriTruth → Set
  Different a b = a ≡ b → ⊥

  nonzero : ∀ b → tri-low ≡ reference b → ⊥
  nonzero false ()
  nonzero true ()

  distinct : ∀ x y b → sub x y ≡ reference b → Different x y
  distinct x .x b eq refl = nonzero b (trans (sym (F.triAdd-inverseʳ x)) eq)

  edgeSection : ∀ x y → Different x y →
    Σ Bool (λ b → sub x y ≡ reference b)
  edgeSection tri-low tri-low h = ⊥-elim (h refl)
  edgeSection tri-low tri-mid h = true , refl
  edgeSection tri-low tri-high h = false , refl
  edgeSection tri-mid tri-low h = false , refl
  edgeSection tri-mid tri-mid h = ⊥-elim (h refl)
  edgeSection tri-mid tri-high h = true , refl
  edgeSection tri-high tri-low h = true , refl
  edgeSection tri-high tri-mid h = false , refl
  edgeSection tri-high tri-high h = ⊥-elim (h refl)

  record SignedGraph (g : G.RelGraph) : Set where
    field
      first second : G.Vertex g → Bool
      edge : ∀ {u v} → G.Adj g u v → Bool
      law : ∀ {u v} (p : G.Adj g u v) →
        sub (F.triAdd (reference (first u)) (reference (second u)))
            (F.triAdd (reference (first v)) (reference (second v)))
        ≡ reference (edge p)
  open SignedGraph

  toColouring : ∀ {g} → SignedGraph g → G.ProperColouring g TriTruth Different
  toColouring s = G.graphHom
    (λ v → F.triAdd (reference (first s v)) (reference (second s v)))
    (λ {u} {v} p → distinct _ _ (edge s p) (law s p))

  fromColouring : ∀ {g} → G.ProperColouring g TriTruth Different → SignedGraph g
  fromColouring {g} c = record
    { first = λ v → proj₁ (pairSection (G.onVertex c v))
    ; second = λ v → proj₁ (proj₂ (pairSection (G.onVertex c v)))
    ; edge = λ {u} {v} p → proj₁ (edgeSection (G.onVertex c u) (G.onVertex c v)
        (G.preservesAdj c p))
    ; law = λ {u} {v} p → trans
        (cong₂ sub (proj₂ (proj₂ (pairSection (G.onVertex c u))))
                   (proj₂ (proj₂ (pairSection (G.onVertex c v)))))
        (proj₂ (edgeSection (G.onVertex c u) (G.onVertex c v) (G.preservesAdj c p)))
    }


-- §110: two boundary vertices have exactly two colour-renaming orbits.
-- The normalizer is constructive; no search over the rest of the graph.
module ColourBoundaryOrbit where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Empty using (⊥)
  open import Data.Product using (_×_; _,_)
  open import Relation.Binary.PropositionalEquality using (subst)

  same : TriTruth → TriTruth → Bool
  same tri-low tri-low = true
  same tri-low tri-mid = false
  same tri-low tri-high = false
  same tri-mid tri-low = false
  same tri-mid tri-mid = true
  same tri-mid tri-high = false
  same tri-high tri-low = false
  same tri-high tri-mid = false
  same tri-high tri-high = true

  rep : Bool → TriTruth
  rep true = tri-low
  rep false = tri-mid

  act : TriTruth → TriTruth → TriTruth → TriTruth
  act a b x = F.triAdd (F.triMul a x) b

  record Normalizer (x y : TriTruth) : Set where
    constructor normalizer
    field
      scale offset : TriTruth
      nonzero : scale ≡ tri-low → ⊥
      first : act scale offset tri-low ≡ x
      second : act scale offset (rep (same x y)) ≡ y

  normalize : (x y : TriTruth) → Normalizer x y
  normalize tri-low tri-low = normalizer tri-mid tri-low (λ ()) refl refl
  normalize tri-low tri-mid = normalizer tri-mid tri-low (λ ()) refl refl
  normalize tri-low tri-high = normalizer tri-high tri-low (λ ()) refl refl
  normalize tri-mid tri-low = normalizer tri-high tri-mid (λ ()) refl refl
  normalize tri-mid tri-mid = normalizer tri-mid tri-mid (λ ()) refl refl
  normalize tri-mid tri-high = normalizer tri-mid tri-mid (λ ()) refl refl
  normalize tri-high tri-low = normalizer tri-mid tri-high (λ ()) refl refl
  normalize tri-high tri-mid = normalizer tri-high tri-high (λ ()) refl refl
  normalize tri-high tri-high = normalizer tri-mid tri-high (λ ()) refl refl

  -- Any actual colour-renaming invariant boundary predicate is completely
  -- determined by its two representatives. Both directions are retained.
  classify : (R : TriTruth → TriTruth → Set) →
    (∀ a b u v → (a ≡ tri-low → ⊥) →
      (R u v → R (act a b u) (act a b v)) ×
      (R (act a b u) (act a b v) → R u v)) →
    ∀ x y →
    (R tri-low (rep (same x y)) → R x y) ×
    (R x y → R tri-low (rep (same x y)))
  classify R invariant x y with normalize x y
  ... | normalizer a b nz hx hy with invariant a b tri-low (rep (same x y)) nz
  ... | forward , backward =
    (λ p → subst (R x) hy
      (subst (λ t → R t (act a b (rep (same x y)))) hx (forward p))) ,
    (λ p → backward
      (subst (R (act a b tri-low)) (sym hy)
        (subst (λ t → R t y) (sym hx) p)))


-- §111: the actual five three-leg colour orbits, with constructive transport.
module PantsColourOrbit where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Empty using (⊥)
  open import Data.Product using (Σ; _×_; _,_)
  open import Relation.Binary.PropositionalEquality using (subst)
  open ColourBoundaryOrbit using (act; same)

  data Pattern : Set where
    allSame firstPair outerPair lastPair rainbow : Pattern

  second : Pattern → TriTruth
  second allSame = tri-low
  second firstPair = tri-low
  second outerPair = tri-mid
  second lastPair = tri-mid
  second rainbow = tri-mid

  third : Pattern → TriTruth
  third allSame = tri-low
  third firstPair = tri-mid
  third outerPair = tri-low
  third lastPair = tri-mid
  third rainbow = tri-high

  patternOf : TriTruth → TriTruth → TriTruth → Pattern
  patternOf tri-low tri-low tri-low = allSame
  patternOf tri-low tri-low tri-mid = firstPair
  patternOf tri-low tri-low tri-high = firstPair
  patternOf tri-low tri-mid tri-low = outerPair
  patternOf tri-low tri-mid tri-mid = lastPair
  patternOf tri-low tri-mid tri-high = rainbow
  patternOf tri-low tri-high tri-low = outerPair
  patternOf tri-low tri-high tri-mid = rainbow
  patternOf tri-low tri-high tri-high = lastPair
  patternOf tri-mid tri-low tri-low = lastPair
  patternOf tri-mid tri-low tri-mid = outerPair
  patternOf tri-mid tri-low tri-high = rainbow
  patternOf tri-mid tri-mid tri-low = firstPair
  patternOf tri-mid tri-mid tri-mid = allSame
  patternOf tri-mid tri-mid tri-high = firstPair
  patternOf tri-mid tri-high tri-low = rainbow
  patternOf tri-mid tri-high tri-mid = outerPair
  patternOf tri-mid tri-high tri-high = lastPair
  patternOf tri-high tri-low tri-low = lastPair
  patternOf tri-high tri-low tri-mid = rainbow
  patternOf tri-high tri-low tri-high = outerPair
  patternOf tri-high tri-mid tri-low = rainbow
  patternOf tri-high tri-mid tri-mid = lastPair
  patternOf tri-high tri-mid tri-high = outerPair
  patternOf tri-high tri-high tri-low = firstPair
  patternOf tri-high tri-high tri-mid = firstPair
  patternOf tri-high tri-high tri-high = allSame

  record Section (x y z : TriTruth) : Set where
    constructor section
    field
      scale offset : TriTruth
      nonzero : scale ≡ tri-low → ⊥
      firstLaw : act scale offset tri-low ≡ x
      secondLaw : act scale offset (second (patternOf x y z)) ≡ y
      thirdLaw : act scale offset (third (patternOf x y z)) ≡ z

  normalize : (x y z : TriTruth) → Section x y z
  normalize tri-low tri-low tri-low = section tri-mid tri-low (λ ()) refl refl refl
  normalize tri-low tri-low tri-mid = section tri-mid tri-low (λ ()) refl refl refl
  normalize tri-low tri-low tri-high = section tri-high tri-low (λ ()) refl refl refl
  normalize tri-low tri-mid tri-low = section tri-mid tri-low (λ ()) refl refl refl
  normalize tri-low tri-mid tri-mid = section tri-mid tri-low (λ ()) refl refl refl
  normalize tri-low tri-mid tri-high = section tri-mid tri-low (λ ()) refl refl refl
  normalize tri-low tri-high tri-low = section tri-high tri-low (λ ()) refl refl refl
  normalize tri-low tri-high tri-mid = section tri-high tri-low (λ ()) refl refl refl
  normalize tri-low tri-high tri-high = section tri-high tri-low (λ ()) refl refl refl
  normalize tri-mid tri-low tri-low = section tri-high tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-low tri-mid = section tri-high tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-low tri-high = section tri-high tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-mid tri-low = section tri-high tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-mid tri-mid = section tri-mid tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-mid tri-high = section tri-mid tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-high tri-low = section tri-mid tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-high tri-mid = section tri-mid tri-mid (λ ()) refl refl refl
  normalize tri-mid tri-high tri-high = section tri-mid tri-mid (λ ()) refl refl refl
  normalize tri-high tri-low tri-low = section tri-mid tri-high (λ ()) refl refl refl
  normalize tri-high tri-low tri-mid = section tri-mid tri-high (λ ()) refl refl refl
  normalize tri-high tri-low tri-high = section tri-mid tri-high (λ ()) refl refl refl
  normalize tri-high tri-mid tri-low = section tri-high tri-high (λ ()) refl refl refl
  normalize tri-high tri-mid tri-mid = section tri-high tri-high (λ ()) refl refl refl
  normalize tri-high tri-mid tri-high = section tri-high tri-high (λ ()) refl refl refl
  normalize tri-high tri-high tri-low = section tri-mid tri-high (λ ()) refl refl refl
  normalize tri-high tri-high tri-mid = section tri-high tri-high (λ ()) refl refl refl
  normalize tri-high tri-high tri-high = section tri-mid tri-high (λ ()) refl refl refl

  -- Exact joint membership, rather than membership in all pair projections.
  classify : (R : TriTruth → TriTruth → TriTruth → Set) →
    (∀ a b u v w → (a ≡ tri-low → ⊥) →
      (R u v w → R (act a b u) (act a b v) (act a b w)) ×
      (R (act a b u) (act a b v) (act a b w) → R u v w)) →
    ∀ x y z →
    (R tri-low (second (patternOf x y z)) (third (patternOf x y z)) → R x y z) ×
    (R x y z → R tri-low (second (patternOf x y z)) (third (patternOf x y z)))
  classify R inv x y z with normalize x y z
  ... | section a b nz hx hy hz with inv a b tri-low (second (patternOf x y z)) (third (patternOf x y z)) nz
  ... | f , g =
    (λ p → subst (R x y) hz
      (subst (λ t → R x t (act a b (third (patternOf x y z)))) hy
        (subst (λ t → R t (act a b (second (patternOf x y z))) (act a b (third (patternOf x y z)))) hx (f p)))) ,
    (λ p → g
      (subst (R (act a b tri-low) (act a b (second (patternOf x y z)))) (sym hz)
        (subst (λ t → R (act a b tri-low) t z) (sym hy)
          (subst (λ t → R t y z) (sym hx) p))))

  -- One eliminated vertex has an extension on every non-rainbow orbit.
  data Repeated : Pattern → Set where
    repeatAll : Repeated allSame
    repeatFirst : Repeated firstPair
    repeatOuter : Repeated outerPair
    repeatLast : Repeated lastPair

  starSection : ∀ p → Repeated p →
    Σ TriTruth (λ t → (same t tri-low ≡ false) ×
      ((same t (second p) ≡ false) × (same t (third p) ≡ false)))
  starSection allSame repeatAll = tri-mid , refl , refl , refl
  starSection firstPair repeatFirst = tri-high , refl , refl , refl
  starSection outerPair repeatOuter = tri-high , refl , refl , refl
  starSection lastPair repeatLast = tri-high , refl , refl , refl

  rainbowImpossible : (t : TriTruth) →
    same t tri-low ≡ false → same t tri-mid ≡ false → same t tri-high ≡ false → ⊥
  rainbowImpossible tri-low () _ _
  rainbowImpossible tri-mid _ () _
  rainbowImpossible tri-high _ _ ()


-- §112: the hard side of the palette-invariant language is already
-- present at a single nonempty relation that excludes the constant.
module PaletteLanguageBoundary where
  open import Agda.Builtin.Bool using (Bool; false; true)
  open import Data.Empty using (⊥; ⊥-elim)
  open import Data.Product using (Σ; _,_; _×_)
  open PantsColourOrbit using (Pattern; allSame; firstPair; outerPair; lastPair; rainbow; patternOf)
  open ColourBoundaryOrbit using (same)

  -- Repeated variables in a single factor are actual identification,
  -- not pairwise relaxation.
  firstLift : ∀ x y → same x y ≡ false → patternOf x x y ≡ firstPair
  firstLift tri-low tri-low ()
  firstLift tri-low tri-mid refl = refl
  firstLift tri-low tri-high refl = refl
  firstLift tri-mid tri-low refl = refl
  firstLift tri-mid tri-mid ()
  firstLift tri-mid tri-high refl = refl
  firstLift tri-high tri-low refl = refl
  firstLift tri-high tri-mid refl = refl
  firstLift tri-high tri-high ()
  outerLift : ∀ x y → same x y ≡ false → patternOf x y x ≡ outerPair
  outerLift tri-low tri-low ()
  outerLift tri-low tri-mid refl = refl
  outerLift tri-low tri-high refl = refl
  outerLift tri-mid tri-low refl = refl
  outerLift tri-mid tri-mid ()
  outerLift tri-mid tri-high refl = refl
  outerLift tri-high tri-low refl = refl
  outerLift tri-high tri-mid refl = refl
  outerLift tri-high tri-high ()
  lastLift : ∀ x y → same x y ≡ false → patternOf x y y ≡ lastPair
  lastLift tri-low tri-low ()
  lastLift tri-low tri-mid refl = refl
  lastLift tri-low tri-high refl = refl
  lastLift tri-mid tri-low refl = refl
  lastLift tri-mid tri-mid ()
  lastLift tri-mid tri-high refl = refl
  lastLift tri-high tri-low refl = refl
  lastLift tri-high tri-mid refl = refl
  lastLift tri-high tri-high ()

  constant : ∀ x → patternOf x x x ≡ allSame
  constant tri-low = refl
  constant tri-mid = refl
  constant tri-high = refl

  -- The rainbow-only language admits a fresh third colour precisely
  -- when the two original endpoint colours differ.
  rainbowSection : ∀ x y → same x y ≡ false →
    Σ TriTruth (λ z → patternOf x y z ≡ rainbow)
  rainbowSection tri-low tri-low ()
  rainbowSection tri-low tri-mid refl = tri-high , refl
  rainbowSection tri-low tri-high refl = tri-mid , refl
  rainbowSection tri-mid tri-low refl = tri-high , refl
  rainbowSection tri-mid tri-mid ()
  rainbowSection tri-mid tri-high refl = tri-low , refl
  rainbowSection tri-high tri-low refl = tri-mid , refl
  rainbowSection tri-high tri-mid refl = tri-low , refl
  rainbowSection tri-high tri-high ()

  rainbowDistinct : ∀ x y z → patternOf x y z ≡ rainbow →
    same x y ≡ false
  rainbowDistinct tri-low tri-low tri-low ()
  rainbowDistinct tri-low tri-low tri-mid ()
  rainbowDistinct tri-low tri-low tri-high ()
  rainbowDistinct tri-low tri-mid tri-low ()
  rainbowDistinct tri-low tri-mid tri-mid ()
  rainbowDistinct tri-low tri-mid tri-high refl = refl
  rainbowDistinct tri-low tri-high tri-low ()
  rainbowDistinct tri-low tri-high tri-mid refl = refl
  rainbowDistinct tri-low tri-high tri-high ()
  rainbowDistinct tri-mid tri-low tri-low ()
  rainbowDistinct tri-mid tri-low tri-mid ()
  rainbowDistinct tri-mid tri-low tri-high refl = refl
  rainbowDistinct tri-mid tri-mid tri-low ()
  rainbowDistinct tri-mid tri-mid tri-mid ()
  rainbowDistinct tri-mid tri-mid tri-high ()
  rainbowDistinct tri-mid tri-high tri-low refl = refl
  rainbowDistinct tri-mid tri-high tri-mid ()
  rainbowDistinct tri-mid tri-high tri-high ()
  rainbowDistinct tri-high tri-low tri-low ()
  rainbowDistinct tri-high tri-low tri-mid refl = refl
  rainbowDistinct tri-high tri-low tri-high ()
  rainbowDistinct tri-high tri-mid tri-low refl = refl
  rainbowDistinct tri-high tri-mid tri-mid ()
  rainbowDistinct tri-high tri-mid tri-high ()
  rainbowDistinct tri-high tri-high tri-low ()
  rainbowDistinct tri-high tri-high tri-mid ()
  rainbowDistinct tri-high tri-high tri-high ()

  -- Exact dichotomy on the three two-colour identification charts.
  -- Any relation containing one of these patterns but not allSame
  -- supplies the original graph inequality in both directions.
  firstGadget : (R : Pattern → Set) →
    (R allSame → ⊥) → R firstPair → ∀ x y →
    (same x y ≡ false → R (patternOf x x y)) ×
    (R (patternOf x x y) → same x y ≡ false)
  firstGadget R reject admit x y =
    forward x y , backward x y
    where
    forward : ∀ u v → same u v ≡ false → R (patternOf u u v)
    forward u v h rewrite firstLift u v h = admit
    backward : ∀ u v → R (patternOf u u v) → same u v ≡ false
    backward tri-low tri-low h = ⊥-elim (reject h)
    backward tri-low tri-mid h = refl
    backward tri-low tri-high h = refl
    backward tri-mid tri-low h = refl
    backward tri-mid tri-mid h = ⊥-elim (reject h)
    backward tri-mid tri-high h = refl
    backward tri-high tri-low h = refl
    backward tri-high tri-mid h = refl
    backward tri-high tri-high h = ⊥-elim (reject h)


  outerGadget : (R : Pattern → Set) →
    (R allSame → ⊥) → R outerPair → ∀ x y →
    (same x y ≡ false → R (patternOf x y x)) ×
    (R (patternOf x y x) → same x y ≡ false)
  outerGadget R reject admit x y = forward x y , backward x y
    where
    forward : ∀ u v → same u v ≡ false → R (patternOf u v u)
    forward u v h rewrite outerLift u v h = admit
    backward : ∀ u v → R (patternOf u v u) → same u v ≡ false
    backward tri-low tri-low h = ⊥-elim (reject h)
    backward tri-low tri-mid h = refl
    backward tri-low tri-high h = refl
    backward tri-mid tri-low h = refl
    backward tri-mid tri-mid h = ⊥-elim (reject h)
    backward tri-mid tri-high h = refl
    backward tri-high tri-low h = refl
    backward tri-high tri-mid h = refl
    backward tri-high tri-high h = ⊥-elim (reject h)

  lastGadget : (R : Pattern → Set) →
    (R allSame → ⊥) → R lastPair → ∀ x y →
    (same x y ≡ false → R (patternOf x y y)) ×
    (R (patternOf x y y) → same x y ≡ false)
  lastGadget R reject admit x y = forward x y , backward x y
    where
    forward : ∀ u v → same u v ≡ false → R (patternOf u v v)
    forward u v h rewrite lastLift u v h = admit
    backward : ∀ u v → R (patternOf u v v) → same u v ≡ false
    backward tri-low tri-low h = ⊥-elim (reject h)
    backward tri-low tri-mid h = refl
    backward tri-low tri-high h = refl
    backward tri-mid tri-low h = refl
    backward tri-mid tri-mid h = ⊥-elim (reject h)
    backward tri-mid tri-high h = refl
    backward tri-high tri-low h = refl
    backward tri-high tri-mid h = refl
    backward tri-high tri-high h = ⊥-elim (reject h)

  rainbowGadget : (R : Pattern → Set) →
    (R allSame → ⊥) → (R firstPair → ⊥) →
    (R outerPair → ⊥) → (R lastPair → ⊥) → R rainbow →
    ∀ x y →
    (same x y ≡ false → Σ TriTruth (λ z → R (patternOf x y z))) ×
    (Σ TriTruth (λ z → R (patternOf x y z)) → same x y ≡ false)
  rainbowGadget R ra rf ro rl admit x y = forward , backward
    where
    forward : same x y ≡ false → Σ TriTruth (λ z → R (patternOf x y z))
    forward h with rainbowSection x y h
    ... | z , eq rewrite eq = z , admit

    rejectEqual : ∀ u z → R (patternOf u u z) → ⊥
    rejectEqual tri-low tri-low h = ra h
    rejectEqual tri-low tri-mid h = rf h
    rejectEqual tri-low tri-high h = rf h
    rejectEqual tri-mid tri-low h = rf h
    rejectEqual tri-mid tri-mid h = ra h
    rejectEqual tri-mid tri-high h = rf h
    rejectEqual tri-high tri-low h = rf h
    rejectEqual tri-high tri-mid h = rf h
    rejectEqual tri-high tri-high h = ra h

    backwardXY : ∀ u v → Σ TriTruth (λ z → R (patternOf u v z)) → same u v ≡ false
    backwardXY tri-low tri-low (z , h) = ⊥-elim (rejectEqual tri-low z h)
    backwardXY tri-low tri-mid (z , h) = refl
    backwardXY tri-low tri-high (z , h) = refl
    backwardXY tri-mid tri-low (z , h) = refl
    backwardXY tri-mid tri-mid (z , h) = ⊥-elim (rejectEqual tri-mid z h)
    backwardXY tri-mid tri-high (z , h) = refl
    backwardXY tri-high tri-low (z , h) = refl
    backwardXY tri-high tri-mid (z , h) = refl
    backwardXY tri-high tri-high (z , h) = ⊥-elim (rejectEqual tri-high z h)
    backward : Σ TriTruth (λ z → R (patternOf x y z)) → same x y ≡ false
    backward = backwardXY x y


-- §141: the affine compatible boundary is a translate of the entire
-- collective intersection. Reuse exchangeV and differenceMember;
-- no additional abstract separator carrier or rank postulate.
module AffineBoundary {n : Nat}
  (U W : L.F3Subspace (syndromeSpace n))
  (target base : V n)
  (baseOK : S.Boundary U W target base) where

  open import Data.Product using (_×_; _,_; proj₁; proj₂)

  Intersection : V n → Set
  Intersection d = L.Member U d × L.Member W d

  offset : (s : V n) → S.Boundary U W target s →
    Intersection (minusV s base)
  offset s ok =
    differenceMember U (proj₁ ok) (proj₁ baseOK) ,
    transport (sym exchange)
      (differenceMember W (proj₂ baseOK) (proj₂ ok))
    where
      exchange : minusV s base ≡
        minusV (minusV target base) (minusV target s)
      exchange = exchangeV s (minusV target s) base (minusV target base)
        (trans (restoreV s target) (sym (restoreV base target)))

      transport : ∀ {a b} → a ≡ b → L.Member W a → L.Member W b
      transport refl h = h

  shiftPair : ∀ {m : Nat} (a b d : V m) →
    addV (addV a d) (minusV b d) ≡ addV a b
  shiftPair [] [] [] = refl
  shiftPair (a ∷ as) (b ∷ bs) (d ∷ ds) =
    cong₂ _∷_ (trans (sym (F.triAdd-assoc a d
      (F.triAdd (F.triNeg d) b)))
      (cong (F.triAdd a) (S.restoreTrit d b)))
      (shiftPair as bs ds)

  shift : (d : V n) → Intersection d →
    S.Boundary U W target (addV base d)
  shift d ok =
    L.addMember U (proj₁ baseOK) (proj₁ ok) ,
    transport eq (differenceMember W (proj₂ baseOK) (proj₂ ok))
    where
      eq : minusV (minusV target base) d ≡ minusV target (addV base d)
      eq = S.uniqueRight
        (trans (shiftPair base (minusV target base) d) (restoreV base target))

      transport : ∀ {a b} → a ≡ b → L.Member W a → L.Member W b
      transport refl h = h

  reopenLabel : ∀ s → addV base (minusV s base) ≡ s
  reopenLabel s = restoreV base s

  recoverDirection : ∀ d → minusV (addV base d) base ≡ d
  recoverDirection d = S.cancelV base d


-- §142: retain the collective intersection across different targets.
-- Only the affine origin changes. This transports FIELD labels, not
-- Boolean lift evidence; each original section must still be acquired.
module ReopenAcrossTargets {n : Nat}
  (U W : L.F3Subspace (syndromeSpace n))
  (t t′ base base′ : V n)
  (ok : S.Boundary U W t base)
  (ok′ : S.Boundary U W t′ base′) where

  module Old = AffineBoundary U W t base ok
  module New = AffineBoundary U W t′ base′ ok′

  reopen : V n → V n
  reopen s = addV base′ (minusV s base)

  recover : V n → V n
  recover s = addV base (minusV s base′)

  reopenCompatible : ∀ s → S.Boundary U W t s →
    S.Boundary U W t′ (reopen s)
  reopenCompatible s hs = New.shift (minusV s base) (Old.offset s hs)

  recoverCompatible : ∀ s → S.Boundary U W t′ s →
    S.Boundary U W t (recover s)
  recoverCompatible s hs = Old.shift (minusV s base′) (New.offset s hs)

  recoverReopen : ∀ s → recover (reopen s) ≡ s
  recoverReopen s =
    trans (cong (addV base) (New.recoverDirection (minusV s base)))
      (Old.reopenLabel s)

  reopenRecover : ∀ s → reopen (recover s) ≡ s
  reopenRecover s =
    trans (cong (addV base′) (Old.recoverDirection (minusV s base′)))
      (New.reopenLabel s)

-- §143: projected global kernel = the entire cut intersection.
-- Both directions retain original field preimages; no rank/cardinality
-- postulate or Boolean-lift assertion. Compose the existing affine
-- boundary equivalence with this projection of the split source kernel.
module ProjectedKernelCut {n : Nat} {A B : L.F3Space}
  (f : L.F3LinearMap A (syndromeSpace n))
  (g : L.F3LinearMap B (syndromeSpace n)) where

  open import Data.Product using (Σ; _×_; _,_)

  U W : L.F3Subspace (syndromeSpace n)
  U = L.imageSubspace f
  W = L.imageSubspace g

  Projection : V n → Set
  Projection d = Σ (L.Carrier A) (λ x →
    Σ (L.Carrier B) (λ y →
      (addV (L.apply f x) (L.apply g y) ≡ S.zeroV n) ×
      (L.apply f x ≡ d)))

  Intersection : V n → Set
  Intersection d = L.Member U d × L.Member W d

  toIntersection : ∀ d → Projection d → Intersection d
  toIntersection d (x , y , eq , lx) =
    L.imageMember x lx ,
    transport (S.GlobalComplement.doubleMinusZero d)
      (differenceMember W (L.zeroMember W) (L.imageMember y ry))
    where
      ry : L.apply g y ≡ minusV (S.zeroV n) d
      ry = trans (S.uniqueRight eq) (cong (minusV (S.zeroV n)) lx)

      transport : ∀ {u v} → u ≡ v → L.Member W u → L.Member W v
      transport refl h = h

  fromIntersection : ∀ d → Intersection d → Projection d
  fromIntersection d (L.imageMember x lx , hw)
    with differenceMember W (L.zeroMember W) hw
  ... | L.imageMember y ry =
    x , y , trans (cong₂ addV lx ry) (restoreV d (S.zeroV n)) , lx

  module AtTarget (t base : V n) (baseOK : S.Boundary U W t base) where
    module Chart = AffineBoundary U W t base baseOK

    ProjectedLabel : V n → Set
    ProjectedLabel s = Projection (minusV s base)

    project : ∀ s → S.Boundary U W t s → ProjectedLabel s
    project s h = fromIntersection (minusV s base) (Chart.offset s h)

    reopen : ∀ s → ProjectedLabel s → S.Boundary U W t s
    reopen s h = transport (Chart.reopenLabel s)
      (Chart.shift (minusV s base) (toIntersection (minusV s base) h))
      where
        transport : ∀ {u v} → u ≡ v →
          S.Boundary U W t u → S.Boundary U W t v
        transport refl p = p


-- §144: a checked coordinate-separation witness has zero intersection.
-- Standardization must preserve the original image; this module does
-- not postulate a rank oracle or certify the numerical producer.
data CoordinateSeparated144 : ∀ {n} → V n → V n → Set where
  sepNil144 : CoordinateSeparated144 [] []
  sepLeft144 : ∀ {n} {xs ys : V n} {y : TriTruth} →
    CoordinateSeparated144 xs ys →
    CoordinateSeparated144 (F.triZero ∷ xs) (y ∷ ys)
  sepRight144 : ∀ {n} {xs ys : V n} {x : TriTruth} →
    CoordinateSeparated144 xs ys →
    CoordinateSeparated144 (x ∷ xs) (F.triZero ∷ ys)

equalSeparated144 : ∀ {n} {v : V n} →
  CoordinateSeparated144 v v → v ≡ S.zeroV n
equalSeparated144 sepNil144 = refl
equalSeparated144 (sepLeft144 h) =
  cong (F.triZero ∷_) (equalSeparated144 h)
equalSeparated144 (sepRight144 h) =
  cong (F.triZero ∷_) (equalSeparated144 h)

componentAddZeroRight144 : ∀ {n} (v : V n) →
  addV v (S.zeroV n) ≡ v
componentAddZeroRight144 [] = refl
componentAddZeroRight144 (x ∷ xs) =
  cong₂ _∷_ (F.triAdd-identityʳ x) (componentAddZeroRight144 xs)

module ZeroWidthChart144 {n : Nat}
  (U W : L.F3Subspace (syndromeSpace n))
  (separated : ∀ u v → L.Member U u → L.Member W v →
    CoordinateSeparated144 u v)
  (target base : V n) (baseOK : S.Boundary U W target base) where

  open import Data.Product using (proj₁; proj₂)
  module Chart = AffineBoundary U W target base baseOK

  zeroIntersection : ∀ d → L.Member U d → L.Member W d →
    d ≡ S.zeroV n
  zeroIntersection d hu hw = equalSeparated144 (separated d d hu hw)

  uniqueLabel : ∀ s → S.Boundary U W target s → s ≡ base
  uniqueLabel s ok =
    trans (sym (Chart.reopenLabel s))
      (trans (cong (addV base)
        (zeroIntersection (minusV s base)
          (proj₁ (Chart.offset s ok)) (proj₂ (Chart.offset s ok))))
        (componentAddZeroRight144 base))

-- Deleting original columns restricts each of the two images. The
-- restricted intersection embeds into the old one; dimension/rank
-- reification and the conditioned integer lift remain separate.
module RestrictedIntersection144 {n : Nat}
  (U W U′ W′ : L.F3Subspace (syndromeSpace n))
  (leftIn : ∀ d → L.Member U′ d → L.Member U d)
  (rightIn : ∀ d → L.Member W′ d → L.Member W d) where

  open import Data.Product using (_×_; _,_; proj₁; proj₂)

  embed : ∀ d → L.Member U′ d × L.Member W′ d →
    L.Member U d × L.Member W d
  embed d h = leftIn d (proj₁ h) , rightIn d (proj₂ h)
