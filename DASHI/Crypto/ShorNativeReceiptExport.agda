module DASHI.Crypto.ShorNativeReceiptExport where

-- Public finite acceptance inputs only. Mathematical data is produced by
-- the actual native admitted prefix; the IO boundary merely prints it.
open import DASHI.Core.Prelude
open import Agda.Builtin.String using (primStringAppend; primShowNat)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.IO using (IO)
open import Agda.Builtin.Unit renaming (⊤ to Unit; tt to unit)
import IO.Primitive.Finite as IOF
import Data.Fin.Base as Fin
import DASHI.Foundations.Base369Nat as B
import DASHI.Algebra.Quantum.ShorNativeReciprocalSubstitutionExact as R
import DASHI.Algebra.Quantum.ShorFiniteVectorAmplitudeRegisterExact as V

infixr 5 _++s_
_++s_ : String → String → String
_++s_ = primStringAppend

intText : Int → String
intText (pos n) = primShowNat n
intText (negsuc n) = "-" ++s primShowNat (suc n)

items : ∀ {A : Set} → (A → String) → List A → String
items f [] = ""
items f (x ∷ []) = f x
items f (x ∷ y ∷ xs) = f x ++s "," ++s items f (y ∷ xs)

array : ∀ {A : Set} → (A → String) → List A → String
array f xs = "[" ++s items f xs ++s "]"

rationalText : Σ Int (λ _ → Nat) → String
rationalText (i , d) = "[" ++s intText i ++s "," ++s primShowNat d ++s "]"

module Fixture (n t e base : Nat) (binary : suc n ≡ R.twoPower e) where
  module D = R.AtDimension n
  input : V.AmplitudeTable D.C.Reduced (suc n) (suc t)
  input = V.basisTable D.D.authority Fin.zero Fin.zero
  module W = D.WholeReceipt (D.fromPowerTwo e binary)
    B.nonZero B.nonZero base input

  text : String
  text = "{\"schema\":\"dashi-shor-native-v1\",\"base\":" ++s
    primShowNat base ++s ",\"dimensions\":" ++s array primShowNat W.wireDimensions ++s
    ",\"scalars\":" ++s array (array rationalText) W.wireScalars ++s
    ",\"tables\":" ++s array (array (array (array rationalText))) W.wireTables ++s
    ",\"oracle\":" ++s array (array primShowNat) W.wireOracle ++s "}"

module F2 = Fixture 1 2 1 2 refl
module F4 = Fixture 3 4 2 2 refl
module F8 = Fixture 7 4 3 2 refl

main : IO Unit
main = IOF.putStrLn ("[" ++s F2.text ++s "," ++s F4.text ++s "," ++s F8.text ++s "]")
