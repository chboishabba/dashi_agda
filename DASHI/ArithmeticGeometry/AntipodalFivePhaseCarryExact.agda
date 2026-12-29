module DASHI.ArithmeticGeometry.AntipodalFivePhaseCarryExact where

-- Actual SSP quotient, not a new five-state proxy. The chosen signed labels
-- intertwine a quarter-turn, NOT the antipode which already acts trivially
-- on the quotient. No ring identification between ternary and 5-adic data.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (zero; suc)
open import Agda.Builtin.Int using (Int; pos; negsuc)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.Foundations.SSPTritCarrier as S
import DASHI.Foundations.BalancedTernaryAntipodalOrbitExact as O

label : O.AntipodalClass9 → Int
label O.centre9 = pos 0
label O.firstAxis9 = pos 1
label O.secondAxis9 = negsuc 0
label O.sameSignDiagonal9 = pos 2
label O.oppositeSignDiagonal9 = negsuc 1

decode : Int → Maybe O.AntipodalClass9
decode (pos zero) = just O.centre9
decode (pos (suc zero)) = just O.firstAxis9
decode (pos (suc (suc zero))) = just O.sameSignDiagonal9
decode (pos (suc (suc (suc n)))) = nothing
decode (negsuc zero) = just O.secondAxis9
decode (negsuc (suc zero)) = just O.oppositeSignDiagonal9
decode (negsuc (suc (suc n))) = nothing

decode-label : (q : O.AntipodalClass9) → decode (label q) ≡ just q
decode-label O.centre9 = refl
decode-label O.firstAxis9 = refl
decode-label O.secondAxis9 = refl
decode-label O.sameSignDiagonal9 = refl
decode-label O.oppositeSignDiagonal9 = refl

neg : Int → Int
neg (pos zero) = pos zero
neg (pos (suc n)) = negsuc n
neg (negsuc n) = pos (suc n)

quarterTurnDigit : (x y : S.SSPTrit) →
  label (O.classifyAntipodal9 (O.strictAntipode y) x) ≡
  neg (label (O.classifyAntipodal9 x y))
quarterTurnDigit S.sspNegOne S.sspNegOne = refl
quarterTurnDigit S.sspNegOne S.sspZero = refl
quarterTurnDigit S.sspNegOne S.sspPosOne = refl
quarterTurnDigit S.sspZero S.sspNegOne = refl
quarterTurnDigit S.sspZero S.sspZero = refl
quarterTurnDigit S.sspZero S.sspPosOne = refl
quarterTurnDigit S.sspPosOne S.sspNegOne = refl
quarterTurnDigit S.sspPosOne S.sspZero = refl
quarterTurnDigit S.sspPosOne S.sspPosOne = refl
