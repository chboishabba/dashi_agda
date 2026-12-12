module DASHI.Visual.CMYKADeviceResidualTransportExact where

-- Original CMYKA / RGBA carriers. Selected ideal subtractive model,
-- channel denominator M > 0 supplied by device; no colour appearance,
-- ICC profile or original spectral-contact inverse is asserted.
open import Agda.Builtin.Nat using (Nat; _*_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat.Base using (_∸_)
open import Data.Product using (_×_; _,_)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (cong)
import DASHI.Visual.ColourPerceptionDASHI as V
import DASHI.Core.ConsumerDescentMinimalObserverExact as C
import DASHI.Core.ObserverFactorizedRefinementExact as F

-- RGB channels here are integer numerators with denominator M²;
-- source channels use denominator M. Alpha is unchanged.
idealNumerators : Nat → V.CMYKA → V.RGBA
idealNumerators M x = record
  { rgbaRed = (M ∸ V.CMYKA.cmykaCyan x) * (M ∸ V.CMYKA.cmykaKey x)
  ; rgbaGreen = (M ∸ V.CMYKA.cmykaMagenta x) * (M ∸ V.CMYKA.cmykaKey x)
  ; rgbaBlue = (M ∸ V.CMYKA.cmykaYellow x) * (M ∸ V.CMYKA.cmykaKey x)
  ; rgbaAlpha = V.CMYKA.cmykaAlpha x }

blackA blackB : V.CMYKA
blackA = record { cmykaCyan = 0 ; cmykaMagenta = 0 ; cmykaYellow = 0 ; cmykaKey = 1 ; cmykaAlpha = 1 }
blackB = record { cmykaCyan = 1 ; cmykaMagenta = 0 ; cmykaYellow = 0 ; cmykaKey = 1 ; cmykaAlpha = 1 }

sameRGB : idealNumerators 1 blackA ≡ idealNumerators 1 blackB
sameRGB = refl

differentCyan : V.CMYKA.cmykaCyan blackA ≡ V.CMYKA.cmykaCyan blackB → ⊥
differentCyan ()

rgbCannotRecoverCyan : C.FactorsThrough (idealNumerators 1) V.CMYKA.cmykaCyan → ⊥
rgbCannotRecoverCyan =
  C.nonDescentWitnessBlocksFactorization
    (C.consumerNonDescentWitness blackA blackB sameRGB differentCyan)

record DeviceTrace (M : Nat) : Set where
  constructor deviceTrace
  field
    original : V.CMYKA
    rgb : V.RGBA
    rgbIsProjection : idealNumerators M original ≡ rgb
open DeviceTrace

trace : (M : Nat) → V.CMYKA → DeviceTrace M
trace M x = deviceTrace x (idealNumerators M x) refl

reopen : ∀ {M} → DeviceTrace M → V.CMYKA
reopen = original

reopenTrace : (M : Nat) (x : V.CMYKA) → reopen (trace M x) ≡ x
reopenTrace M x = refl

deviceAlpha : (M : Nat) (x : V.CMYKA) →
  V.RGBA.rgbaAlpha (idealNumerators M x) ≡ V.CMYKA.cmykaAlpha x
deviceAlpha M x = refl
