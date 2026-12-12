{-# OPTIONS --safe #-}

module DASHI.Mathematics.Complexity.Karp21CookStrictTripleBitBoundaryExact where

------------------------------------------------------------------------
-- K00 REAL STRICT BINARY-FORMULA TOKEN BOUNDARY.
--
-- Reuse the ACTUAL Cook (1971) SAT formula prefix-code syntax owner:
--   PNotEqualsNPCookFormulaPrefixCodecExact
-- and its eight already defined three-bit tokens:
--   PNotEqualsNPCookFormulaBinaryCodecExact.
--
-- The old decodeTokenStream *silently discards* one or two dangling
-- input bits. This strict decoder rejects those invalid byte tails and
-- proves exact encode/decode for ALL token sequences, including the
-- concrete Cook-Levin formula code from Karp21CookLevinConcreteBitWord.
--
-- Remaining: reject complete 3-bit token strings that do not form a
-- valid Cook formula AST. The existing Prefix.decodeCookFormula falls
-- back on malformed tokens; strict syntactic parse remains a separate
-- K00 requirement. Polynomial tape cost also remains unpaid.
--
-- Source: Cook 1971; original DASHI Cook binary/prefix code authors.
------------------------------------------------------------------------

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; nothing; just)
open import Relation.Binary.PropositionalEquality using (cong; trans)
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaPrefixCodecExact as Prefix
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaBinaryCodecExact as Binary
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook

strictDecodeThreeTokens : List Bool → Maybe (List Prefix.CookSyntaxToken)
strictDecodeThreeTokens [] = just []
strictDecodeThreeTokens (first ∷ []) = nothing
strictDecodeThreeTokens (first ∷ second ∷ []) = nothing
strictDecodeThreeTokens (first ∷ second ∷ third ∷ rest)
  with strictDecodeThreeTokens rest
... | nothing = nothing
... | just tokens =
  just (Binary.decodeTokenBits first second third ∷ tokens)

-- All eight original source-owned token-bit encodings have length 3.
-- No guessed ninth token or separate Karp token list is introduced.
strictDecodeThreeTokensAfterEncode :
  (tokens : List Prefix.CookSyntaxToken) →
  strictDecodeThreeTokens (Binary.encodeTokenStream tokens)
  ≡ just tokens
strictDecodeThreeTokensAfterEncode [] = refl
strictDecodeThreeTokensAfterEncode (token ∷ tokens)
  with token
... | Prefix.natZeroToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.natSuccToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.formulaVariableToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.formulaFalseToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.formulaTrueToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.formulaNegateToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.formulaAndToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl
... | Prefix.formulaOrToken
  rewrite strictDecodeThreeTokensAfterEncode tokens = refl

strictCookFormulaTokenRoundTrip :
  (formula : Cook.BooleanFormula) →
  strictDecodeThreeTokens (Binary.encodeFormulaBits formula)
  ≡ just (Prefix.encodeCookFormula formula)
strictCookFormulaTokenRoundTrip formula =
  strictDecodeThreeTokensAfterEncode
    (Prefix.encodeCookFormula formula)

-- Malformed terminal bit-length cannot be silently ignored.
strictRejectOneExtraBit :
  (tokens : List Prefix.CookSyntaxToken)
  (extra : Bool) →
  strictDecodeThreeTokens
    (Binary.append (Binary.encodeTokenStream tokens) (extra ∷ []))
  ≡ nothing
strictRejectOneExtraBit [] extra = refl
strictRejectOneExtraBit (token ∷ tokens) extra
  with token
... | Prefix.natZeroToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.natSuccToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.formulaVariableToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.formulaFalseToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.formulaTrueToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.formulaNegateToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.formulaAndToken
  rewrite strictRejectOneExtraBit tokens extra = refl
... | Prefix.formulaOrToken
  rewrite strictRejectOneExtraBit tokens extra = refl

strictRejectTwoExtraBits :
  (tokens : List Prefix.CookSyntaxToken)
  (first second : Bool) →
  strictDecodeThreeTokens
    (Binary.append (Binary.encodeTokenStream tokens)
      (first ∷ second ∷ []))
  ≡ nothing
strictRejectTwoExtraBits [] first second = refl
strictRejectTwoExtraBits (token ∷ tokens) first second
  with token
... | Prefix.natZeroToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.natSuccToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.formulaVariableToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.formulaFalseToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.formulaTrueToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.formulaNegateToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.formulaAndToken
  rewrite strictRejectTwoExtraBits tokens first second = refl
... | Prefix.formulaOrToken
  rewrite strictRejectTwoExtraBits tokens first second = refl


------------------------------------------------------------------------
-- Genuine AST-level STRICT parser using the repository's already
-- source-written suffix-preserving Cook prefix grammar.
--
-- Before this pass, decoding could silently discard dangling bits and
-- the older decodeCookFormula also selected a default formula when
-- parsing failed. The strict boundary instead returns nothing for:
--   * incomplete 3-bit tokens,
--   * token streams that are not a formula,
--   * a complete formula followed by ANY unconsumed token(s).
------------------------------------------------------------------------

strictDecodeCookFormulaBits :
  List Bool → Maybe Cook.BooleanFormula
strictDecodeCookFormulaBits word
  with strictDecodeThreeTokens word
... | nothing = nothing
... | just tokens with Prefix.parseCookFormula tokens
...   | Prefix.parseFailure = nothing
...   | Prefix.parsed formula [] = just formula
...   | Prefix.parsed formula (_ ∷ _) = nothing

strictCookFormulaRoundTrip :
  (formula : Cook.BooleanFormula) →
  strictDecodeCookFormulaBits (Binary.encodeFormulaBits formula)
  ≡ just formula
strictCookFormulaRoundTrip formula
  rewrite strictCookFormulaTokenRoundTrip formula
        | Prefix.parseEncodedCookFormula formula = refl

-- Even three COMPLETE extra bits forming a valid additional formula
-- token are rejected, rather than ignored by a prefix decoder.
strictRejectTrailingCompleteFormulaToken :
  (formula : Cook.BooleanFormula) →
  strictDecodeCookFormulaBits
    (Binary.encodeTokenStream
      (Prefix.encodeCookFormulaInto formula
        (Prefix.formulaFalseToken ∷ [])))
  ≡ nothing
strictRejectTrailingCompleteFormulaToken formula
  rewrite strictDecodeThreeTokensAfterEncode
    (Prefix.encodeCookFormulaInto formula
      (Prefix.formulaFalseToken ∷ []))
        | Prefix.parseCookFormulaEncodeInto formula
            (Prefix.formulaFalseToken ∷ []) = refl

-- A standalone token used only for integer encoding is never a
-- complete top-level Boolean formula.
strictRejectStandaloneNatZero :
  strictDecodeCookFormulaBits
    (Binary.tokenBits Prefix.natZeroToken) ≡ nothing
strictRejectStandaloneNatZero = refl


------------------------------------------------------------------------
-- §159: pending child slots, the actual literal parser invariant.
-- Original token constructors and original prefix encoder; no new
-- syntax. Soundness constructs a forest of exactly the pending arity.
-- Numeric tape-counter refinement remains a separate machine proof.
------------------------------------------------------------------------

module PendingSlots159 where
  open import Agda.Builtin.Nat using (Nat; zero; suc)
  open import Data.Product using (Σ; _,_)
  open Prefix using
    (CookSyntaxToken; natZeroToken; natSuccToken; formulaVariableToken;
     formulaFalseToken; formulaTrueToken; formulaNegateToken;
     formulaAndToken; formulaOrToken)

  scan : Bool → Nat → List CookSyntaxToken → Bool
  scan true p [] = false
  scan true p (natZeroToken ∷ ts) = scan false p ts
  scan true p (natSuccToken ∷ ts) = scan true p ts
  scan true p (_ ∷ ts) = false
  scan false zero [] = true
  scan false zero (_ ∷ ts) = false
  scan false (suc p) [] = false
  scan false (suc p) (natZeroToken ∷ ts) = false
  scan false (suc p) (natSuccToken ∷ ts) = false
  scan false (suc p) (formulaVariableToken ∷ ts) = scan true p ts
  scan false (suc p) (formulaFalseToken ∷ ts) = scan false p ts
  scan false (suc p) (formulaTrueToken ∷ ts) = scan false p ts
  scan false (suc p) (formulaNegateToken ∷ ts) = scan false (suc p) ts
  scan false (suc p) (formulaAndToken ∷ ts) = scan false (suc (suc p)) ts
  scan false (suc p) (formulaOrToken ∷ ts) = scan false (suc (suc p)) ts

  natConsume : ∀ p n ts →
    scan true p (Prefix.encodeNatInto n ts) ≡ scan false p ts
  natConsume p zero ts = refl
  natConsume p (suc n) ts = natConsume p n ts

  formulaConsume : ∀ p f ts →
    scan false (suc p) (Prefix.encodeCookFormulaInto f ts) ≡ scan false p ts
  formulaConsume p (Cook.formulaVar i) ts = natConsume p i ts
  formulaConsume p (Cook.constant false) ts = refl
  formulaConsume p (Cook.constant true) ts = refl
  formulaConsume p (Cook.negate f) ts = formulaConsume p f ts
  formulaConsume p (Cook.conjunction f g) ts
    rewrite formulaConsume (suc p) f (Prefix.encodeCookFormulaInto g ts)
          | formulaConsume p g ts = refl
  formulaConsume p (Cook.disjunction f g) ts
    rewrite formulaConsume (suc p) f (Prefix.encodeCookFormulaInto g ts)
          | formulaConsume p g ts = refl

  acceptsEncoded : ∀ f → scan false (suc zero) (Prefix.encodeCookFormula f) ≡ true
  acceptsEncoded f = formulaConsume zero f []

  data Forest : Nat → List CookSyntaxToken → Set where
    empty : Forest zero []
    cons : ∀ {p ts} (f : Cook.BooleanFormula) → Forest p ts →
      Forest (suc p) (Prefix.encodeCookFormulaInto f ts)

  data NatForest (p : Nat) : List CookSyntaxToken → Set where
    natForest : ∀ {ts} (n : Nat) → Forest p ts →
      NatForest p (Prefix.encodeNatInto n ts)

  mutual
    sound : ∀ p ts → scan false p ts ≡ true → Forest p ts
    sound zero [] h = empty
    sound zero (_ ∷ ts) ()
    sound (suc p) [] ()
    sound (suc p) (natZeroToken ∷ ts) ()
    sound (suc p) (natSuccToken ∷ ts) ()
    sound (suc p) (formulaVariableToken ∷ ts) h with natSound p ts h
    ... | natForest n fs = cons (Cook.formulaVar n) fs
    sound (suc p) (formulaFalseToken ∷ ts) h =
      cons (Cook.constant false) (sound p ts h)
    sound (suc p) (formulaTrueToken ∷ ts) h =
      cons (Cook.constant true) (sound p ts h)
    sound (suc p) (formulaNegateToken ∷ ts) h with sound (suc p) ts h
    ... | cons f fs = cons (Cook.negate f) fs
    sound (suc p) (formulaAndToken ∷ ts) h with sound (suc (suc p)) ts h
    ... | cons f (cons g fs) = cons (Cook.conjunction f g) fs
    sound (suc p) (formulaOrToken ∷ ts) h with sound (suc (suc p)) ts h
    ... | cons f (cons g fs) = cons (Cook.disjunction f g) fs

    natSound : ∀ p ts → scan true p ts ≡ true → NatForest p ts
    natSound p [] ()
    natSound p (natZeroToken ∷ ts) h = natForest zero (sound p ts h)
    natSound p (natSuccToken ∷ ts) h with natSound p ts h
    ... | natForest n fs = natForest (suc n) fs
    natSound p (formulaVariableToken ∷ ts) ()
    natSound p (formulaFalseToken ∷ ts) ()
    natSound p (formulaTrueToken ∷ ts) ()
    natSound p (formulaNegateToken ∷ ts) ()
    natSound p (formulaAndToken ∷ ts) ()
    natSound p (formulaOrToken ∷ ts) ()

  acceptedCanonical : ∀ ts → scan false (suc zero) ts ≡ true →
    Σ Cook.BooleanFormula (λ f → ts ≡ Prefix.encodeCookFormula f)
  acceptedCanonical ts h with sound (suc zero) ts h
  ... | cons f empty = f , refl
