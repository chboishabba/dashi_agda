module DASHI.ComputerScience.HyperfabricContinuationTapeCodecExact where

-- Compact structural continuation chart, not unary radix valuation.
-- A call-site identity recovers the static return edge and result slot
-- from the SAME program; saved register words retain the dynamic frame.
-- Classical prefix/tree codecs and stack machines are prior art.
-- JMD/SFM executable-vector direction; DASHI/FRACDASH integration.
-- This proves the codec, not its compilation to finite literal tape rules.

open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Algebra.Trit as T
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B

record SiteFrame : Set where
  constructor frame
  field site : B.Counter
        saved : List B.Counter

data Tag : Set where
  one minus zeroDigit plus emptyWord nilWords consWords nilFrames consFrame : Tag

data Value : Set where
  word : B.Counter → Value
  words : List B.Counter → Value
  frames : List SiteFrame → Value

-- A right fold of the prefix word is a typed stack machine.
-- No numeric interpretation of the whole continuation is required.
push : Tag → List Value → Maybe (List Value)
push one s = just (word (B.positive B.one) ∷ s)
push minus (word (B.positive p) ∷ s) = just (word (B.positive (B.minusDigit p)) ∷ s)
push zeroDigit (word (B.positive p) ∷ s) = just (word (B.positive (B.zeroDigit p)) ∷ s)
push plus (word (B.positive p) ∷ s) = just (word (B.positive (B.plusDigit p)) ∷ s)
push emptyWord s = just (word B.empty ∷ s)
push nilWords s = just (words [] ∷ s)
push consWords (word w ∷ words ws ∷ s) = just (words (w ∷ ws) ∷ s)
push nilFrames s = just (frames [] ∷ s)
push consFrame (word q ∷ words ws ∷ frames fs ∷ s) =
  just (frames (frame q ws ∷ fs) ∷ s)
push _ _ = nothing

step : Tag → Maybe (List Value) → Maybe (List Value)
step t nothing = nothing
step t (just s) = push t s

parse : List Tag → Maybe (List Value)
parse [] = just []
parse (t ∷ ts) = step t (parse ts)

emitPositive : B.Positive → List Tag → List Tag
emitPositive B.one ts = one ∷ ts
emitPositive (B.minusDigit p) ts = minus ∷ emitPositive p ts
emitPositive (B.zeroDigit p) ts = zeroDigit ∷ emitPositive p ts
emitPositive (B.plusDigit p) ts = plus ∷ emitPositive p ts

emitWord : B.Counter → List Tag → List Tag
emitWord B.empty ts = emptyWord ∷ ts
emitWord (B.positive p) ts = emitPositive p ts

emitWords : List B.Counter → List Tag → List Tag
emitWords [] ts = nilWords ∷ ts
emitWords (w ∷ ws) ts = consWords ∷ emitWord w (emitWords ws ts)

emitFrames : List SiteFrame → List Tag → List Tag
emitFrames [] ts = nilFrames ∷ ts
emitFrames (frame q ws ∷ fs) ts =
  consFrame ∷ emitWord q (emitWords ws (emitFrames fs ts))

positiveSuffix : (p : B.Positive) (ts : List Tag) (s : List Value) →
  parse ts ≡ just s →
  parse (emitPositive p ts) ≡ just (word (B.positive p) ∷ s)
positiveSuffix B.one ts s eq rewrite eq = refl
positiveSuffix (B.minusDigit p) ts s eq rewrite positiveSuffix p ts s eq = refl
positiveSuffix (B.zeroDigit p) ts s eq rewrite positiveSuffix p ts s eq = refl
positiveSuffix (B.plusDigit p) ts s eq rewrite positiveSuffix p ts s eq = refl

wordSuffix : (w : B.Counter) (ts : List Tag) (s : List Value) →
  parse ts ≡ just s → parse (emitWord w ts) ≡ just (word w ∷ s)
wordSuffix B.empty ts s eq rewrite eq = refl
wordSuffix (B.positive p) ts s eq = positiveSuffix p ts s eq

wordsSuffix : (ws : List B.Counter) (ts : List Tag) (s : List Value) →
  parse ts ≡ just s → parse (emitWords ws ts) ≡ just (words ws ∷ s)
wordsSuffix [] ts s eq rewrite eq = refl
wordsSuffix (w ∷ ws) ts s eq
  rewrite wordSuffix w (emitWords ws ts) (words ws ∷ s)
    (wordsSuffix ws ts s eq) = refl

framesSuffix : (fs : List SiteFrame) (ts : List Tag) (s : List Value) →
  parse ts ≡ just s → parse (emitFrames fs ts) ≡ just (frames fs ∷ s)
framesSuffix [] ts s eq rewrite eq = refl
framesSuffix (frame q ws ∷ fs) ts s eq
  rewrite wordSuffix q (emitWords ws (emitFrames fs ts)) (words ws ∷ frames fs ∷ s)
    (wordsSuffix ws (emitFrames fs ts) (frames fs ∷ s) (framesSuffix fs ts s eq)) = refl

-- Exactly nine constructors in a pair of ternary cells.
pack : List Tag → List T.Trit
pack [] = []
pack (one ∷ ts) = T.neg ∷ T.neg ∷ pack ts
pack (minus ∷ ts) = T.neg ∷ T.zer ∷ pack ts
pack (zeroDigit ∷ ts) = T.neg ∷ T.pos ∷ pack ts
pack (plus ∷ ts) = T.zer ∷ T.neg ∷ pack ts
pack (emptyWord ∷ ts) = T.zer ∷ T.zer ∷ pack ts
pack (nilWords ∷ ts) = T.zer ∷ T.pos ∷ pack ts
pack (consWords ∷ ts) = T.pos ∷ T.neg ∷ pack ts
pack (nilFrames ∷ ts) = T.pos ∷ T.zer ∷ pack ts
pack (consFrame ∷ ts) = T.pos ∷ T.pos ∷ pack ts

pairTag : T.Trit → T.Trit → Tag
pairTag T.neg T.neg = one
pairTag T.neg T.zer = minus
pairTag T.neg T.pos = zeroDigit
pairTag T.zer T.neg = plus
pairTag T.zer T.zer = emptyWord
pairTag T.zer T.pos = nilWords
pairTag T.pos T.neg = consWords
pairTag T.pos T.zer = nilFrames
pairTag T.pos T.pos = consFrame

prepend : Tag → Maybe (List Tag) → Maybe (List Tag)
prepend t nothing = nothing
prepend t (just ts) = just (t ∷ ts)

unpack : List T.Trit → Maybe (List Tag)
unpack [] = just []
unpack (a ∷ []) = nothing
unpack (a ∷ b ∷ xs) = prepend (pairTag a b) (unpack xs)

unpackPack : (ts : List Tag) → unpack (pack ts) ≡ just ts
unpackPack [] = refl
unpackPack (one ∷ ts) rewrite unpackPack ts = refl
unpackPack (minus ∷ ts) rewrite unpackPack ts = refl
unpackPack (zeroDigit ∷ ts) rewrite unpackPack ts = refl
unpackPack (plus ∷ ts) rewrite unpackPack ts = refl
unpackPack (emptyWord ∷ ts) rewrite unpackPack ts = refl
unpackPack (nilWords ∷ ts) rewrite unpackPack ts = refl
unpackPack (consWords ∷ ts) rewrite unpackPack ts = refl
unpackPack (nilFrames ∷ ts) rewrite unpackPack ts = refl
unpackPack (consFrame ∷ ts) rewrite unpackPack ts = refl

encode : List SiteFrame → List T.Trit
encode fs = pack (emitFrames fs [])

finish : Maybe (List Value) → Maybe (List SiteFrame)
finish (just (frames fs ∷ [])) = just fs
finish _ = nothing

decode : List T.Trit → Maybe (List SiteFrame)
decode ts with unpack ts
... | nothing = nothing
... | just tags = finish (parse tags)

decodeEncode : (fs : List SiteFrame) → decode (encode fs) ≡ just fs
decodeEncode fs rewrite unpackPack (emitFrames fs []) | framesSuffix fs [] [] refl = refl

encodeInjective : (fs gs : List SiteFrame) → encode fs ≡ encode gs → fs ≡ gs
encodeInjective fs gs eq = inject (trans (sym (decodeEncode fs))
  (trans (cong decode eq) (decodeEncode gs)))
  where
  inject : ∀ {x y : List SiteFrame} → just x ≡ just y → x ≡ y
  inject refl = refl

-- A consumer must recover the resume edge and result destination from a
-- valid call site in the fixed source program; never from an unbound PC.
module Restore (Registers Edge : Set)
  (resume : B.Counter → Maybe Edge)
  (writeResult : B.Counter → List B.Counter → Registers → Maybe Registers) where
  -- Registers here is the consumer's exact result/restore operation.
  restore : B.Counter → Registers → List SiteFrame →
    Maybe (Edge × Registers × List SiteFrame)
  restore result live [] = nothing
  restore result live (frame q saved ∷ fs) with resume q | writeResult result saved live
  ... | just edge | just rs = just (edge , (rs , fs))
  ... | _ | _ = nothing

  underflow : (result : B.Counter) (live : Registers) → restore result live [] ≡ nothing
  underflow result live = refl

  popExact : (result q : B.Counter) (live : Registers) (saved : List B.Counter)
    (fs : List SiteFrame) (edge : Edge) (rs : Registers) →
    resume q ≡ just edge → writeResult result saved live ≡ just rs →
    restore result live (frame q saved ∷ fs) ≡ just (edge , (rs , fs))
  popExact result q live saved fs edge rs e w rewrite e | w = refl

-- Prefix-local pop: the source register arity bounds only the NEW frame,
-- never the number of older frames. Unlike parse, this reader does not
-- inspect the continuation suffix. A finite program owns the arity.
liftDigit : (B.Positive → B.Positive) →
  Maybe (B.Counter × List Tag) → Maybe (B.Counter × List Tag)
liftDigit f (just (B.positive p , ts)) = just (B.positive (f p) , ts)
liftDigit f _ = nothing

readWord : List Tag → Maybe (B.Counter × List Tag)
readWord [] = nothing
readWord (one ∷ ts) = just (B.positive B.one , ts)
readWord (emptyWord ∷ ts) = just (B.empty , ts)
readWord (minus ∷ ts) = liftDigit B.minusDigit (readWord ts)
readWord (zeroDigit ∷ ts) = liftDigit B.zeroDigit (readWord ts)
readWord (plus ∷ ts) = liftDigit B.plusDigit (readWord ts)
readWord (_ ∷ _) = nothing

readPositiveExact : (p : B.Positive) (ts : List Tag) →
  readWord (emitPositive p ts) ≡ just (B.positive p , ts)
readPositiveExact B.one ts = refl
readPositiveExact (B.minusDigit p) ts rewrite readPositiveExact p ts = refl
readPositiveExact (B.zeroDigit p) ts rewrite readPositiveExact p ts = refl
readPositiveExact (B.plusDigit p) ts rewrite readPositiveExact p ts = refl

readWordExact : (w : B.Counter) (ts : List Tag) →
  readWord (emitWord w ts) ≡ just (w , ts)
readWordExact B.empty ts = refl
readWordExact (B.positive p) ts = readPositiveExact p ts

size : ∀ {A : Set} → List A → Nat
size [] = zero
size (x ∷ xs) = suc (size xs)

readRegs : Nat → List Tag → Maybe (List B.Counter × List Tag)
readRegs zero (nilWords ∷ ts) = just ([] , ts)
readRegs (suc n) (consWords ∷ ts) with readWord ts
... | nothing = nothing
... | just (w , tail) with readRegs n tail
...   | nothing = nothing
...   | just (ws , rest) = just (w ∷ ws , rest)
readRegs _ _ = nothing

readRegsExact : (ws : List B.Counter) (ts : List Tag) →
  readRegs (size ws) (emitWords ws ts) ≡ just (ws , ts)
readRegsExact [] ts = refl
readRegsExact (w ∷ ws) ts rewrite readWordExact w (emitWords ws ts)
  | readRegsExact ws ts = refl

pop : Nat → List Tag → Maybe (SiteFrame × List Tag)
pop n (consFrame ∷ ts) with readWord ts
... | nothing = nothing
... | just (q , tail) with readRegs n tail
...   | nothing = nothing
...   | just (ws , rest) = just (frame q ws , rest)
pop n _ = nothing

popPush : (q : B.Counter) (ws : List B.Counter) (tail : List Tag) →
  pop (size ws) (consFrame ∷ emitWord q (emitWords ws tail))
  ≡ just (frame q ws , tail)
popPush q ws tail rewrite readWordExact q (emitWords ws tail)
  | readRegsExact ws tail = refl

popStack : (q : B.Counter) (ws : List B.Counter) (fs : List SiteFrame) →
  pop (size ws) (emitFrames (frame q ws ∷ fs) [])
  ≡ just (frame q ws , emitFrames fs [])
popStack q ws fs = popPush q ws (emitFrames fs [])

popEmpty : (n : Nat) → pop n (emitFrames [] []) ≡ nothing
popEmpty n = refl

-- Difference-list composition: a new frame is a compact prefix, and
-- the old immutable continuation remains byte-for-byte unchanged.
append : ∀ {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

positiveAppend : (p : B.Positive) (xs ys : List Tag) →
  emitPositive p (append xs ys) ≡ append (emitPositive p xs) ys
positiveAppend B.one xs ys = refl
positiveAppend (B.minusDigit p) xs ys rewrite positiveAppend p xs ys = refl
positiveAppend (B.zeroDigit p) xs ys rewrite positiveAppend p xs ys = refl
positiveAppend (B.plusDigit p) xs ys rewrite positiveAppend p xs ys = refl

wordAppend : (w : B.Counter) (xs ys : List Tag) →
  emitWord w (append xs ys) ≡ append (emitWord w xs) ys
wordAppend B.empty xs ys = refl
wordAppend (B.positive p) xs ys = positiveAppend p xs ys

wordsAppend : (ws : List B.Counter) (xs ys : List Tag) →
  emitWords ws (append xs ys) ≡ append (emitWords ws xs) ys
wordsAppend [] xs ys = refl
wordsAppend (w ∷ ws) xs ys rewrite wordsAppend ws xs ys
  | wordAppend w (emitWords ws xs) ys = refl

prefix : SiteFrame → List Tag
prefix (frame q ws) = consFrame ∷ emitWord q (emitWords ws [])

pushPrefix : (q : B.Counter) (ws : List B.Counter) (fs : List SiteFrame) →
  emitFrames (frame q ws ∷ fs) [] ≡ append (prefix (frame q ws)) (emitFrames fs [])
pushPrefix q ws fs rewrite wordsAppend ws [] (emitFrames fs [])
  | wordAppend q (emitWords ws []) (emitFrames fs []) = refl

packAppend : (xs ys : List Tag) → pack (append xs ys) ≡ append (pack xs) (pack ys)
packAppend [] ys = refl
packAppend (one ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (minus ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (zeroDigit ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (plus ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (emptyWord ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (nilWords ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (consWords ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (nilFrames ∷ xs) ys rewrite packAppend xs ys = refl
packAppend (consFrame ∷ xs) ys rewrite packAppend xs ys = refl

pushTape : (q : B.Counter) (ws : List B.Counter) (fs : List SiteFrame) →
  encode (frame q ws ∷ fs) ≡ append (pack (prefix (frame q ws))) (encode fs)
pushTape q ws fs rewrite pushPrefix q ws fs = packAppend (prefix (frame q ws)) (emitFrames fs [])
