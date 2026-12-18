module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayRootShell20Exact where

-- Generated from literal existing window receipts. Johl Brown / DASHI,
-- ChatGPT-assisted; Elser--Sloane, Bishop and Farkas retain attribution.
-- Kernel acceptance and normalization costs are not yet qualified.
open import Agda.Builtin.List using ([]; _∷_)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Unnormalised using (_/_)
import Data.Vec.Base as V
import Data.Fin.Base as Fin
import Data.Nat.Properties as NP
open import Relation.Nullary.Decidable.Core using (toWitness)
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopQuadraticGuardReadExact as Q
import DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowCheckExact as C

-- RootShell 960
case960 : C.Case
case960 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 42 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case960Verified : C.Verified case960
case960Verified = C.extract {m = C.checkCase case960} C.found
