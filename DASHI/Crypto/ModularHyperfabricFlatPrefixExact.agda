module DASHI.Crypto.ModularHyperfabricFlatPrefixExact where

-- Flat trit and bit prefix components of the existing schema. The actual
-- scope-checked graph owner is imported, not redefined.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.List using (_++_)
import DASHI.Algebra.Trit as T
import DASHI.Codec.BalancedTritBitFibre as Bit
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.Crypto.ModularHyperfabricWireAdmissionExact as W
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G

data Result (A S : Set) : Set where
  bad : Result A S
  ok : A → List S → Result A S

len : ∀ {A : Set} → List A → Nat
len [] = zero
len (_ ∷ xs) = suc (len xs)

prefixLength : Nat → List T.Trit → List T.Trit
prefixLength zero xs = T.zer ∷ xs
prefixLength (suc n) xs = T.pos ∷ prefixLength n xs

parseLength : List T.Trit → Result Nat T.Trit
parseLength [] = bad
parseLength (T.neg ∷ xs) = bad
parseLength (T.zer ∷ xs) = ok zero xs
parseLength (T.pos ∷ xs) with parseLength xs
... | bad = bad
... | ok n rest = ok (suc n) rest

lengthExact : ∀ n xs → parseLength (prefixLength n xs) ≡ ok n xs
lengthExact zero xs = refl
lengthExact (suc n) xs rewrite lengthExact n xs = refl

takeWord : Nat → List T.Trit → Result (List T.Trit) T.Trit
takeWord zero xs = ok [] xs
takeWord (suc n) [] = bad
takeWord (suc n) (x ∷ xs) with takeWord n xs
... | bad = bad
... | ok w rest = ok (x ∷ w) rest

takeExact : ∀ w rest → takeWord (len w) (w ++ rest) ≡ ok w rest
takeExact [] rest = refl
takeExact (x ∷ xs) rest rewrite takeExact xs rest = refl

writeWordInto : List T.Trit → List T.Trit → List T.Trit
writeWordInto w rest = prefixLength (len w) (w ++ rest)

readWord : List T.Trit → Result (List T.Trit) T.Trit
readWord xs with parseLength xs
... | bad = bad
... | ok n rest = takeWord n rest

wordExact : ∀ w rest → readWord (writeWordInto w rest) ≡ ok w rest
wordExact w rest rewrite lengthExact (len w) (w ++ rest) = takeExact w rest

readCounter : List T.Trit → Result B.Counter T.Trit
readCounter xs with readWord xs
... | bad = bad
... | ok w rest with W.parseCounter w
...   | nothing = bad
...   | just c = ok c rest

counterPrefixExact : ∀ c rest →
  readCounter (writeWordInto (B.digits c) rest) ≡ ok c rest
counterPrefixExact c rest rewrite wordExact (B.digits c) rest
  | W.counterExact c = refl

writeCellInto : W.RawCell → List T.Trit → List T.Trit
writeCellInto (W.rawAtom Lab.z0) rest = T.neg ∷ T.zer ∷ T.zer ∷ rest
writeCellInto (W.rawAtom Lab.z1) rest = T.neg ∷ T.pos ∷ T.zer ∷ rest
writeCellInto (W.rawAtom Lab.z2) rest = T.neg ∷ T.neg ∷ T.pos ∷ rest
writeCellInto (W.rawAtom Lab.z3) rest = T.neg ∷ T.pos ∷ T.neg ∷ rest
writeCellInto (W.rawAtom Lab.z4) rest = T.neg ∷ T.neg ∷ T.zer ∷ rest
writeCellInto (W.rawFork a b) rest =
  T.pos ∷ writeWordInto a (writeWordInto b rest)

readCell : List T.Trit → Result W.RawCell T.Trit
readCell (T.neg ∷ T.zer ∷ T.zer ∷ rest) = ok (W.rawAtom Lab.z0) rest
readCell (T.neg ∷ T.pos ∷ T.zer ∷ rest) = ok (W.rawAtom Lab.z1) rest
readCell (T.neg ∷ T.neg ∷ T.pos ∷ rest) = ok (W.rawAtom Lab.z2) rest
readCell (T.neg ∷ T.pos ∷ T.neg ∷ rest) = ok (W.rawAtom Lab.z3) rest
readCell (T.neg ∷ T.neg ∷ T.zer ∷ rest) = ok (W.rawAtom Lab.z4) rest
readCell (T.pos ∷ xs) with readWord xs
... | bad = bad
... | ok a rest with readWord rest
...   | bad = bad
...   | ok b tail = ok (W.rawFork a b) tail
readCell _ = bad

cellPrefixExact : ∀ c rest → readCell (writeCellInto c rest) ≡ ok c rest
cellPrefixExact (W.rawAtom Lab.z0) rest = refl
cellPrefixExact (W.rawAtom Lab.z1) rest = refl
cellPrefixExact (W.rawAtom Lab.z2) rest = refl
cellPrefixExact (W.rawAtom Lab.z3) rest = refl
cellPrefixExact (W.rawAtom Lab.z4) rest = refl
cellPrefixExact (W.rawFork a b) rest
  rewrite wordExact a (writeWordInto b rest) | wordExact b rest = refl

-- Parse oldest-first graph cells with explicit count as structural fuel.
writeCellsInto : List W.RawCell → List T.Trit → List T.Trit
writeCellsInto [] rest = rest
writeCellsInto (c ∷ cs) rest = writeCellInto c (writeCellsInto cs rest)

readCells : Nat → List T.Trit → Result (List W.RawCell) T.Trit
readCells zero xs = ok [] xs
readCells (suc n) xs with readCell xs
... | bad = bad
... | ok c rest with readCells n rest
...   | bad = bad
...   | ok cs tail = ok (c ∷ cs) tail

cellsExact : ∀ cs rest →
  readCells (len cs) (writeCellsInto cs rest) ≡ ok cs rest
cellsExact [] rest = refl
cellsExact (c ∷ cs) rest rewrite cellPrefixExact c (writeCellsInto cs rest)
  | cellsExact cs rest = refl

-- Existing scoped admission consumes the parsed records. This decoder is
-- independent of the physical byte-header/padding policy.
admitCells : W.RawGraph → List W.RawCell → Maybe (Σ Nat G.Graph)
admitCells prev [] = W.readGraph prev
admitCells prev (c ∷ cs) = admitCells (W.rawExtend prev c) cs

-- Literal support/sign projection. The existing Bit cost owner is used.
bitsInto : List T.Trit → List Bool → List Bool
bitsInto [] rest = rest
bitsInto (T.zer ∷ xs) rest = false ∷ bitsInto xs rest
bitsInto (T.pos ∷ xs) rest = true ∷ false ∷ bitsInto xs rest
bitsInto (T.neg ∷ xs) rest = true ∷ true ∷ bitsInto xs rest

readBits : List Bool → Maybe (List T.Trit)
readBits [] = just []
readBits (false ∷ xs) with readBits xs
... | nothing = nothing
... | just ts = just (T.zer ∷ ts)
readBits (true ∷ []) = nothing
readBits (true ∷ false ∷ xs) with readBits xs
... | nothing = nothing
... | just ts = just (T.pos ∷ ts)
readBits (true ∷ true ∷ xs) with readBits xs
... | nothing = nothing
... | just ts = just (T.neg ∷ ts)

bitsExact : ∀ ts → readBits (bitsInto ts []) ≡ just ts
bitsExact [] = refl
bitsExact (T.zer ∷ ts) rewrite bitsExact ts = refl
bitsExact (T.pos ∷ ts) rewrite bitsExact ts = refl
bitsExact (T.neg ∷ ts) rewrite bitsExact ts = refl

bitCostExact : ∀ ts → len (bitsInto ts []) ≡ Bit.wordBitCost ts
bitCostExact [] = refl
bitCostExact (T.zer ∷ ts) rewrite bitCostExact ts = refl
bitCostExact (T.pos ∷ ts) rewrite bitCostExact ts = refl
bitCostExact (T.neg ∷ ts) rewrite bitCostExact ts = refl

-- Whole logical frame, same schema as the native runtime. RawGraph is
-- flattened oldest-first; the accumulator lemma is the reverse weld.
flattenInto : W.RawGraph → List W.RawCell → List W.RawCell
flattenInto W.rawEmpty rest = rest
flattenInto (W.rawExtend g c) rest = flattenInto g (c ∷ rest)

admitFlatten : ∀ g rest →
  admitCells W.rawEmpty (flattenInto g rest) ≡ admitCells g rest
admitFlatten W.rawEmpty rest = refl
admitFlatten (W.rawExtend g c) rest = admitFlatten g (c ∷ rest)

record Context : Set where
  constructor context
  field source law consumer : B.Counter

writeNatInto : Nat → List T.Trit → List T.Trit
writeNatInto n rest = writeWordInto (B.digits (B.encode n)) rest

writeFrame : Context → W.RawGraph → List T.Trit
writeFrame (context s l c) g =
  T.pos ∷ T.zer ∷
  writeWordInto (B.digits s)
    (writeWordInto (B.digits l)
      (writeWordInto (B.digits c)
        (writeNatInto (len (flattenInto g []))
          (writeCellsInto (flattenInto g []) []))))

Payload : Set
Payload = Context × Σ Nat G.Graph

finish : Context → B.Counter → List T.Trit → Maybe Payload
finish ctx count rest with readCells (B.decode count) rest
... | bad = nothing
... | ok cs [] with admitCells W.rawEmpty cs
...   | nothing = nothing
...   | just g = just (ctx , g)
finish ctx count rest | ok cs (_ ∷ _) = nothing

readConsumer : B.Counter → B.Counter → List T.Trit → Maybe Payload
readConsumer s l xs with readCounter xs
... | bad = nothing
... | ok c rest with readCounter rest
...   | bad = nothing
...   | ok count tail = finish (context s l c) count tail

readLaw : B.Counter → List T.Trit → Maybe Payload
readLaw s xs with readCounter xs
... | bad = nothing
... | ok l rest = readConsumer s l rest

readFrame : List T.Trit → Maybe Payload
readFrame (T.pos ∷ T.zer ∷ xs) with readCounter xs
... | bad = nothing
... | ok s rest = readLaw s rest
readFrame _ = nothing

attach : Context → Maybe (Σ Nat G.Graph) → Maybe Payload
attach ctx nothing = nothing
attach ctx (just g) = just (ctx , g)

finishExact : ∀ ctx g →
  finish ctx (B.encode (len (flattenInto g [])))
    (writeCellsInto (flattenInto g []) []) ≡ attach ctx (W.readGraph g)
finishExact ctx g rewrite B.decodeEncode (len (flattenInto g []))
  | cellsExact (flattenInto g []) []
  | admitFlatten g [] with W.readGraph g
... | nothing = refl
... | just x = refl

frameExact : ∀ ctx g → readFrame (writeFrame ctx g) ≡ attach ctx (W.readGraph g)
frameExact (context s l c) g
  rewrite counterPrefixExact s
    (writeWordInto (B.digits l) (writeWordInto (B.digits c)
      (writeNatInto (len (flattenInto g [])) (writeCellsInto (flattenInto g []) []))))
  | counterPrefixExact l (writeWordInto (B.digits c)
      (writeNatInto (len (flattenInto g [])) (writeCellsInto (flattenInto g []) [])))
  | counterPrefixExact c
      (writeNatInto (len (flattenInto g [])) (writeCellsInto (flattenInto g []) []))
  | counterPrefixExact (B.encode (len (flattenInto g [])))
      (writeCellsInto (flattenInto g []) []) =
  finishExact (context s l c) g

graphFrameExact : ∀ {n} ctx (g : G.Graph n) →
  readFrame (writeFrame ctx (W.writeGraph g)) ≡ just (ctx , (n , g))
graphFrameExact ctx g rewrite frameExact ctx (W.writeGraph g) | W.graphExact g = refl

readBitFrame : List Bool → Maybe Payload
readBitFrame bs with readBits bs
... | nothing = nothing
... | just ts = readFrame ts

graphBitFrameExact : ∀ {n} ctx (g : G.Graph n) →
  readBitFrame (bitsInto (writeFrame ctx (W.writeGraph g)) []) ≡ just (ctx , (n , g))
graphBitFrameExact ctx g rewrite bitsExact (writeFrame ctx (W.writeGraph g)) =
  graphFrameExact ctx g
