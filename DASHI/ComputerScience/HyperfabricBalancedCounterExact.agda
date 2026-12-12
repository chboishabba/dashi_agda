module DASHI.ComputerScience.HyperfabricBalancedCounterExact where

-- DASHI native counter application: reuse Algebra.Trit and the existing
-- JPlusOne369 / CarryMemorySubvoxel carry interpretation. The latter is a
-- receipt, not a runtime codec proof. Balanced ternary arithmetic is
-- classical prior art; Johl Brown discussion direction 2026-12-01;
-- agent-assisted proof bodies, not kernel acceptance.
open import DASHI.Core.Prelude
import DASHI.Algebra.Trit as T
import DASHI.Codec.BalancedTritBitFibre as Bit

-- Canonical nonnegative words, least significant digit outermost.
-- A positive word has leading +1; zero is the empty word.
-- minusDigit p = 3*p-1, zeroDigit p = 3*p, plusDigit p = 3*p+1.
data Positive : Set where
  one : Positive
  minusDigit zeroDigit plusDigit : Positive → Positive

data Counter : Set where
  empty : Counter
  positive : Positive → Counter

digitsP : Positive → List T.Trit
digitsP one = T.pos ∷ []
digitsP (minusDigit p) = T.neg ∷ digitsP p
digitsP (zeroDigit p) = T.zer ∷ digitsP p
digitsP (plusDigit p) = T.pos ∷ digitsP p

digits : Counter → List T.Trit
digits empty = []
digits (positive p) = digitsP p

-- Native local carry, not conversion to Nat and back.
incP : Positive → Positive
incP one = minusDigit one
incP (minusDigit p) = zeroDigit p
incP (zeroDigit p) = plusDigit p
incP (plusDigit p) = minusDigit (incP p)

incAsPositive : Counter → Positive
incAsPositive empty = one
incAsPositive (positive p) = incP p

inc : Counter → Counter
inc c = positive (incAsPositive c)

-- Native local borrow. Removing the leading zero is canonicalization,
-- not loss of the original source history.
appendPlus : Counter → Positive
appendPlus empty = one
appendPlus (positive p) = plusDigit p

predP : Positive → Counter
predP one = empty
predP (minusDigit p) = positive (appendPlus (predP p))
predP (zeroDigit p) = positive (minusDigit p)
predP (plusDigit p) = positive (zeroDigit p)

borrow : Counter → Counter
borrow empty = empty
borrow (positive p) = predP p

incAppendPlus : (c : Counter) →
  incP (appendPlus c) ≡ minusDigit (incAsPositive c)
incAppendPlus empty = refl
incAppendPlus (positive p) = refl

incPredP : (p : Positive) → incAsPositive (predP p) ≡ p
incPredP one = refl
incPredP (minusDigit p) =
  trans (incAppendPlus (predP p)) (cong minusDigit (incPredP p))
incPredP (zeroDigit p) = refl
incPredP (plusDigit p) = refl

triple : Nat → Nat
triple zero = zero
triple (suc n) = suc (suc (suc (triple n)))

-- rankP is value minus one, avoiding truncated subtraction in proofs.
rankP : Positive → Nat
rankP one = zero
rankP (minusDigit p) = suc (triple (rankP p))
rankP (zeroDigit p) = suc (suc (triple (rankP p)))
rankP (plusDigit p) = suc (suc (suc (triple (rankP p))))

decode : Counter → Nat
decode empty = zero
decode (positive p) = suc (rankP p)

rankIncP : (p : Positive) → rankP (incP p) ≡ suc (rankP p)
rankIncP one = refl
rankIncP (minusDigit p) = refl
rankIncP (zeroDigit p) = refl
rankIncP (plusDigit p) rewrite rankIncP p = refl

decodeInc : (c : Counter) → decode (inc c) ≡ suc (decode c)
decodeInc empty = refl
decodeInc (positive p) = cong suc (rankIncP p)

decodePredP : (p : Positive) → decode (predP p) ≡ rankP p
decodePredP p = sym (suc-injective
  (trans (sym (cong (λ q → decode (positive q)) (incPredP p)))
         (decodeInc (predP p))))

encode : Nat → Counter
encode zero = empty
encode (suc n) = inc (encode n)

decodeEncode : (n : Nat) → decode (encode n) ≡ n
decodeEncode zero = refl
decodeEncode (suc n) = trans (decodeInc (encode n)) (cong suc (decodeEncode n))

-- No unreachable exotic words: prove the other round trip by structural
-- induction on the decoded value, using native borrow and carry.
encodeAt : (n : Nat) (c : Counter) → decode c ≡ n → encode n ≡ c
encodeAt zero empty eq = refl
encodeAt zero (positive p) ()
encodeAt (suc n) empty ()
encodeAt (suc n) (positive p) eq =
  trans (cong inc (encodeAt n (predP p)
    (trans (decodePredP p) (suc-injective eq))))
    (cong positive (incPredP p))

encodeDecode : (c : Counter) → encode (decode c) ≡ c
encodeDecode c = encodeAt (decode c) c refl

decodeInjective : (a b : Counter) → decode a ≡ decode b → a ≡ b
decodeInjective a b eq =
  trans (sym (encodeDecode a)) (trans (cong encode eq) (encodeDecode b))

predInc : (c : Counter) → predP (incAsPositive c) ≡ c
predInc c = decodeInjective _ c
  (trans (decodePredP (incAsPositive c)) (suc-injective (decodeInc c)))

isEmpty : Counter → Bool
isEmpty empty = true
isEmpty (positive p) = false

zeroSound : (c : Counter) → isEmpty c ≡ true → decode c ≡ zero
zeroSound empty eq = refl
zeroSound (positive p) ()

zeroComplete : (c : Counter) → decode c ≡ zero → isEmpty c ≡ true
zeroComplete empty eq = refl
zeroComplete (positive p) ()

-- Native low-digit/next-depth carry and borrow fixtures.
twoDigits : digits (encode 2) ≡ T.neg ∷ T.pos ∷ []
twoDigits = refl

threeDigits : digits (encode 3) ≡ T.zer ∷ T.pos ∷ []
threeDigits = refl

fourDigits : digits (encode 4) ≡ T.pos ∷ T.pos ∷ []
fourDigits = refl

fiveDigits : digits (encode 5) ≡ T.neg ∷ T.neg ∷ T.pos ∷ []
fiveDigits = refl

borrowFive : borrow (encode 5) ≡ encode 4
borrowFive = refl

-- Exact positional valuation of the actual signed digit constructors.
minusValue : (p : Positive) →
  suc (decode (positive (minusDigit p))) ≡ triple (decode (positive p))
minusValue p = refl

zeroValue : (p : Positive) →
  decode (positive (zeroDigit p)) ≡ triple (decode (positive p))
zeroValue p = refl

plusValue : (p : Positive) →
  decode (positive (plusDigit p)) ≡ suc (triple (decode (positive p)))
plusValue p = refl

-- Reuse existing binary observation chart without making binary primitive.
encodeBits : List T.Trit → List Bit.TritFibre
encodeBits [] = []
encodeBits (t ∷ ts) = Bit.encodeFibre t ∷ encodeBits ts

decodeBits : List Bit.TritFibre → List T.Trit
decodeBits [] = []
decodeBits (t ∷ ts) = Bit.decodeFibre t ∷ decodeBits ts

bitsRoundTrip : (ts : List T.Trit) → decodeBits (encodeBits ts) ≡ ts
bitsRoundTrip [] = refl
bitsRoundTrip (t ∷ ts) rewrite Bit.decode-encode t | bitsRoundTrip ts = refl

counterBitObservationExact : (c : Counter) →
  decodeBits (encodeBits (digits c)) ≡ digits c
counterBitObservationExact c = bitsRoundTrip (digits c)
