module DASHI.Crypto.ModularHyperfabricWireAdmissionExact where

-- Native trits are primary; the binary support/sign chart is existing
-- BalancedTritBitFibre. Scope checking is on the literal Graph carrier.
-- Prefix discipline: PNotEqualsNPCookFormulaPrefixCodecExact.
-- Consumer version authority: HistoryTimeIndexedConsumerFibreExact.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fzero; suc to fsuc)
import DASHI.Algebra.Trit as T
import DASHI.Codec.BalancedTritBitFibre as Bit
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularHyperfabricMemoizedConsumerExact as M
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import Data.Vec.Base as V

-- Decode only canonical nonnegative balanced words; a nonempty word
-- must end in pos. Zero is the empty word.
parseP : List T.Trit → Maybe B.Positive
parseP [] = nothing
parseP (T.pos ∷ []) = just B.one
parseP (T.neg ∷ xs) with parseP xs
... | nothing = nothing
... | just p = just (B.minusDigit p)
parseP (T.zer ∷ xs) with parseP xs
... | nothing = nothing
... | just p = just (B.zeroDigit p)
parseP (T.pos ∷ t ∷ xs) with parseP (t ∷ xs)
... | nothing = nothing
... | just p = just (B.plusDigit p)

digitsNonempty : (p : B.Positive) → Σ T.Trit (λ t → Σ (List T.Trit) (λ ts → B.digitsP p ≡ t ∷ ts))
digitsNonempty B.one = T.pos , [] , refl
digitsNonempty (B.minusDigit p) = T.neg , B.digitsP p , refl
digitsNonempty (B.zeroDigit p) = T.zer , B.digitsP p , refl
digitsNonempty (B.plusDigit p) = T.pos , B.digitsP p , refl

parsePExact : ∀ p → parseP (B.digitsP p) ≡ just p
parsePExact B.one = refl
parsePExact (B.minusDigit p) rewrite parsePExact p = refl
parsePExact (B.zeroDigit p) rewrite parsePExact p = refl
parsePExact (B.plusDigit p) with digitsNonempty p | parsePExact p
... | t , ts , eq | ok rewrite eq | ok = refl

parseCounter : List T.Trit → Maybe B.Counter
parseCounter [] = just B.empty
parseCounter (t ∷ ts) with parseP (t ∷ ts)
... | nothing = nothing
... | just p = just (B.positive p)

counterExact : ∀ c → parseCounter (B.digits c) ≡ just c
counterExact B.empty = refl
counterExact (B.positive p) with digitsNonempty p | parsePExact p
... | t , ts , eq | ok rewrite eq | ok = refl

-- Fin scope check: external index must refer to a strictly earlier cell.
scope : (n k : Nat) → Maybe (Fin n)
scope zero k = nothing
scope (suc n) zero = just fzero
scope (suc n) (suc k) with scope n k
... | nothing = nothing
... | just i = just (fsuc i)

scopeExact : ∀ {n} (i : Fin n) → scope n (toℕ i) ≡ just i
scopeExact fzero = refl
scopeExact (fsuc i) rewrite scopeExact i = refl

readRef : (n : Nat) → List T.Trit → Maybe (Fin n)
readRef n word with parseCounter word
... | nothing = nothing
... | just c = scope n (B.decode c)

writeRef : ∀ {n} → Fin n → List T.Trit
writeRef i = B.digits (B.encode (toℕ i))

refRoundtrip : ∀ {n} (i : Fin n) → readRef n (writeRef i) ≡ just i
refRoundtrip i rewrite counterExact (B.encode (toℕ i))
  | B.decodeEncode (toℕ i) = scopeExact i

-- Raw records are already framed, not yet a flat wire parser. The wire
-- runtime below supplies framing and limits; this layer checks references.
data RawCell : Set where
  rawAtom : Lab.Z5 → RawCell
  rawFork : List T.Trit → List T.Trit → RawCell

writeCell : ∀ {n} → G.Cell n → RawCell
writeCell (G.atom a) = rawAtom a
writeCell (G.fork a b) = rawFork (writeRef a) (writeRef b)

readCell : (n : Nat) → RawCell → Maybe (G.Cell n)
readCell n (rawAtom a) = just (G.atom a)
readCell n (rawFork a b) with readRef n a | readRef n b
... | just i | just j = just (G.fork i j)
... | _ | _ = nothing

cellExact : ∀ {n} (c : G.Cell n) → readCell n (writeCell c) ≡ just c
cellExact (G.atom a) = refl
cellExact (G.fork a b) rewrite refRoundtrip a | refRoundtrip b = refl

data RawGraph : Set where
  rawEmpty : RawGraph
  rawExtend : RawGraph → RawCell → RawGraph

writeGraph : ∀ {n} → G.Graph n → RawGraph
writeGraph G.empty = rawEmpty
writeGraph (G.extend g c) = rawExtend (writeGraph g) (writeCell c)

readGraph : RawGraph → Maybe (Σ Nat G.Graph)
readGraph rawEmpty = just (zero , G.empty)
readGraph (rawExtend g c) with readGraph g
... | nothing = nothing
... | just (n , prev) with readCell n c
...   | nothing = nothing
...   | just cell = just (suc n , G.extend prev cell)

graphExact : ∀ {n} (g : G.Graph n) → readGraph (writeGraph g) ≡ just (n , g)
graphExact G.empty = refl
graphExact (G.extend g c) rewrite graphExact g | cellExact c = refl

-- Bind cache to the exact graph, version, and declared consumer fold.
-- Numeric version alone is not authority; A/atom/merge are fixed parameters.
module Cache (A : Set) (atom : Lab.Z5 → A) (merge : A → A → A) where
  module F = M.Fold A atom merge

  record Checked (n : Nat) (g : G.Graph n) (version : B.Counter) : Set where
    constructor checked
    field
      values : V.Vec A n
      exactValues : values ≡ F.table g

  build : ∀ {n} (g : G.Graph n) (version : B.Counter) → Checked n g version
  build g v = checked (F.table g) refl

  read : ∀ {n g v} → Checked n g v → Fin n → A
  read cache i = V.lookup (Checked.values cache) i

  readExact : ∀ {n g v} (cache : Checked n g v) i →
    read cache i ≡ F.treeFold (G.eval g i)
  readExact {g = g} cache i =
    trans (cong (λ tab → V.lookup tab i) (Checked.exactValues cache)) (F.exact g i)

  transportVersion : ∀ {n g v w} → v ≡ w → Checked n g v → Checked n g w
  transportVersion refl cache = cache

  -- Rebuild on a different declared version, not an unchecked relabel.
  rebuild : ∀ {n} (g : G.Graph n) (w : B.Counter) → Checked n g w
  rebuild = build

zeroRef : readRef 1 [] ≡ just fzero
zeroRef = refl

outOfScope : readRef 1 (T.pos ∷ []) ≡ nothing
outOfScope = refl

nonCanonical : parseCounter (T.zer ∷ []) ≡ nothing
nonCanonical = refl
