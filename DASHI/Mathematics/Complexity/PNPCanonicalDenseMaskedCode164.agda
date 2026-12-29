module DASHI.Mathematics.Complexity.PNPCanonicalDenseMaskedCode164 where

-- Actual terminal ABI instantiation of the masked-complement, early-abort reverse §164 table.
-- No polynomial clock witness or universal recovery assertion.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Data.List.Base using (_++_)
open import Data.Maybe.Base using (Maybe; just)
import Data.Fin.Base as Fin
import DASHI.Mathematics.Complexity.PNPCanonicalDenseMasked164 as Dense
import DASHI.Mathematics.Complexity.PNPTerminalCodedRecoveryExact as Terminal
import DASHI.Mathematics.Complexity.CodedFiniteStandardMachineExact as Code
import DASHI.Mathematics.Complexity.CodedStandardPolynomialDeciderExact as Input
import DASHI.Mathematics.Complexity.PNotEqualsNPCookFormulaBinaryCodecExact as Binary
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook
import DASHI.Mathematics.Complexity.StandardSingleTapeMachineExact as TM

-- Generated alphabet index 0 is blank; 1 and 2 are actual raw/output bits.
searchCode : Terminal.SearchCode
searchCode = record
  { program = Dense.code
  ; zeroBit = Fin.suc Fin.zero
  ; oneBit = Fin.suc (Fin.suc Fin.zero)
  ; distinctBits = λ ()
  ; zeroNotBlank = λ ()
  ; oneNotBlank = λ ()
  }

-- The repository decoder is used, not a new output interpreter.
bitSymbol : Bool → Dense.Symbol
bitSymbol false = Terminal.zeroBit searchCode
bitSymbol true = Terminal.oneBit searchCode

inputLength : ∀ f →
  Binary.listLength (Input.formulaInput Dense.code
    (Terminal.zeroBit searchCode) (Terminal.oneBit searchCode) f) ≡
      Binary.formulaBitCodeLength f
inputLength = Input.formulaInputLengthExact Dense.code
  (Terminal.zeroBit searchCode) (Terminal.oneBit searchCode)

transitionExact : ∀ q a →
  TM.transition (Terminal.machine searchCode) q a ≡ Dense.transition q a
transitionExact = Dense.transitionPreserved

-- Query scratch after the first blank has no authority over the result.
decodeContiguous : ∀ (bs : List Bool) (tail : List Dense.Symbol) →
  Terminal.decode searchCode
    (Input.mapFormulaBits (Terminal.zeroBit searchCode)
      (Terminal.oneBit searchCode) bs ++ (Code.blank Dense.code ∷ tail))
    ≡ just bs
decodeContiguous [] tail = refl
decodeContiguous (false ∷ bs) tail rewrite decodeContiguous bs tail = refl
decodeContiguous (true ∷ bs) tail rewrite decodeContiguous bs tail = refl

readEmpty : ∀ (left tail : List Dense.Symbol) →
  Terminal.readOutput searchCode
    (TM.standard-configuration left (Code.acceptingState Dense.code)
      (Code.blank Dense.code) tail) ≡ just []
readEmpty left tail rewrite Code.finEqualRefl (Code.acceptingState Dense.code) = refl

readContiguous : ∀ (left : List Dense.Symbol) (b : Bool)
    (bs : List Bool) (tail : List Dense.Symbol) →
  Terminal.readOutput searchCode
    (TM.standard-configuration left (Code.acceptingState Dense.code)
      (bitSymbol b)
      (Input.mapFormulaBits (Terminal.zeroBit searchCode)
        (Terminal.oneBit searchCode) bs ++ (Code.blank Dense.code ∷ tail)))
    ≡ just (b ∷ bs)
readContiguous left false bs tail
  rewrite Code.finEqualRefl (Code.acceptingState Dense.code) =
    decodeContiguous (false ∷ bs) tail
readContiguous left true bs tail
  rewrite Code.finEqualRefl (Code.acceptingState Dense.code) =
    decodeContiguous (true ∷ bs) tail

-- Remaining: exact run correspondence of the generator's canonical
-- initial tape through each stage, total recovery for all inhabited
-- sources, and a fixed polynomial clock. The above is only the actual
-- typed program and ABI, not Terminal.C.
