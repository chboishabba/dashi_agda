module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayRootShell19Exact where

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

-- RootShell 912
case912 : C.Case
case912 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 46 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 66 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 73 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case912Verified : C.Verified case912
case912Verified = C.extract {m = C.checkCase case912} C.found

-- RootShell 913
case913 : C.Case
case913 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 34 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case913Verified : C.Verified case913
case913Verified = C.extract {m = C.checkCase case913} C.found

-- RootShell 914
case914 : C.Case
case914 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case914Verified : C.Verified case914
case914Verified = C.extract {m = C.checkCase case914} C.found

-- RootShell 915
case915 : C.Case
case915 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case915Verified : C.Verified case915
case915Verified = C.extract {m = C.checkCase case915} C.found

-- RootShell 916
case916 : C.Case
case916 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case916Verified : C.Verified case916
case916Verified = C.extract {m = C.checkCase case916} C.found

-- RootShell 917
case917 : C.Case
case917 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 46 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 66 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 73 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case917Verified : C.Verified case917
case917Verified = C.extract {m = C.checkCase case917} C.found

-- RootShell 918
case918 : C.Case
case918 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case918Verified : C.Verified case918
case918Verified = C.extract {m = C.checkCase case918} C.found

-- RootShell 919
case919 : C.Case
case919 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case919Verified : C.Verified case919
case919Verified = C.extract {m = C.checkCase case919} C.found

-- RootShell 920
case920 : C.Case
case920 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case920Verified : C.Verified case920
case920Verified = C.extract {m = C.checkCase case920} C.found

-- RootShell 921
case921 : C.Case
case921 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case921Verified : C.Verified case921
case921Verified = C.extract {m = C.checkCase case921} C.found

-- RootShell 922
case922 : C.Case
case922 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case922Verified : C.Verified case922
case922Verified = C.extract {m = C.checkCase case922} C.found

-- RootShell 923
case923 : C.Case
case923 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case923Verified : C.Verified case923
case923Verified = C.extract {m = C.checkCase case923} C.found

-- RootShell 924
case924 : C.Case
case924 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case924Verified : C.Verified case924
case924Verified = C.extract {m = C.checkCase case924} C.found

-- RootShell 925
case925 : C.Case
case925 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 2 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 100 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case925Verified : C.Verified case925
case925Verified = C.extract {m = C.checkCase case925} C.found

-- RootShell 926
case926 : C.Case
case926 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case926Verified : C.Verified case926
case926Verified = C.extract {m = C.checkCase case926} C.found

-- RootShell 927
case927 : C.Case
case927 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case927Verified : C.Verified case927
case927Verified = C.extract {m = C.checkCase case927} C.found

-- RootShell 928
case928 : C.Case
case928 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case928Verified : C.Verified case928
case928Verified = C.extract {m = C.checkCase case928} C.found

-- RootShell 929
case929 : C.Case
case929 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case929Verified : C.Verified case929
case929Verified = C.extract {m = C.checkCase case929} C.found

-- RootShell 930
case930 : C.Case
case930 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case930Verified : C.Verified case930
case930Verified = C.extract {m = C.checkCase case930} C.found

-- RootShell 931
case931 : C.Case
case931 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case931Verified : C.Verified case931
case931Verified = C.extract {m = C.checkCase case931} C.found

-- RootShell 932
case932 : C.Case
case932 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case932Verified : C.Verified case932
case932Verified = C.extract {m = C.checkCase case932} C.found

-- RootShell 933
case933 : C.Case
case933 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 1 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 4 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case933Verified : C.Verified case933
case933Verified = C.extract {m = C.checkCase case933} C.found

-- RootShell 934
case934 : C.Case
case934 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case934Verified : C.Verified case934
case934Verified = C.extract {m = C.checkCase case934} C.found

-- RootShell 935
case935 : C.Case
case935 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case935Verified : C.Verified case935
case935Verified = C.extract {m = C.checkCase case935} C.found

-- RootShell 936
case936 : C.Case
case936 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 2 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 35 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 90 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case936Verified : C.Verified case936
case936Verified = C.extract {m = C.checkCase case936} C.found

-- RootShell 937
case937 : C.Case
case937 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 2 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 35 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 90 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case937Verified : C.Verified case937
case937Verified = C.extract {m = C.checkCase case937} C.found

-- RootShell 938
case938 : C.Case
case938 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case938Verified : C.Verified case938
case938Verified = C.extract {m = C.checkCase case938} C.found

-- RootShell 939
case939 : C.Case
case939 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 2 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 94 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case939Verified : C.Verified case939
case939Verified = C.extract {m = C.checkCase case939} C.found

-- RootShell 940
case940 : C.Case
case940 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case940Verified : C.Verified case940
case940Verified = C.extract {m = C.checkCase case940} C.found

-- RootShell 941
case941 : C.Case
case941 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case941Verified : C.Verified case941
case941Verified = C.extract {m = C.checkCase case941} C.found

-- RootShell 942
case942 : C.Case
case942 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case942Verified : C.Verified case942
case942Verified = C.extract {m = C.checkCase case942} C.found

-- RootShell 943
case943 : C.Case
case943 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case943Verified : C.Verified case943
case943Verified = C.extract {m = C.checkCase case943} C.found

-- RootShell 944
case944 : C.Case
case944 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case944Verified : C.Verified case944
case944Verified = C.extract {m = C.checkCase case944} C.found

-- RootShell 945
case945 : C.Case
case945 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case945Verified : C.Verified case945
case945Verified = C.extract {m = C.checkCase case945} C.found

-- RootShell 946
case946 : C.Case
case946 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 75 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 4) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ V.[]) i))

case946Verified : C.Verified case946
case946Verified = C.extract {m = C.checkCase case946} C.found

-- RootShell 947
case947 : C.Case
case947 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case947Verified : C.Verified case947
case947Verified = C.extract {m = C.checkCase case947} C.found

-- RootShell 948
case948 : C.Case
case948 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 59 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case948Verified : C.Verified case948
case948Verified = C.extract {m = C.checkCase case948} C.found

-- RootShell 949
case949 : C.Case
case949 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 42 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case949Verified : C.Verified case949
case949Verified = C.extract {m = C.checkCase case949} C.found

-- RootShell 950
case950 : C.Case
case950 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 35 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case950Verified : C.Verified case950
case950Verified = C.extract {m = C.checkCase case950} C.found

-- RootShell 951
case951 : C.Case
case951 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case951Verified : C.Verified case951
case951Verified = C.extract {m = C.checkCase case951} C.found

-- RootShell 952
case952 : C.Case
case952 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case952Verified : C.Verified case952
case952Verified = C.extract {m = C.checkCase case952} C.found

-- RootShell 953
case953 : C.Case
case953 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case953Verified : C.Verified case953
case953Verified = C.extract {m = C.checkCase case953} C.found

-- RootShell 954
case954 : C.Case
case954 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case954Verified : C.Verified case954
case954Verified = C.extract {m = C.checkCase case954} C.found

-- RootShell 955
case955 : C.Case
case955 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case955Verified : C.Verified case955
case955Verified = C.extract {m = C.checkCase case955} C.found

-- RootShell 956
case956 : C.Case
case956 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 4) ((+ 1) / 4)) V.∷ (Q.quad ((+ 1) / 4) ((+ 1) / 4)) V.∷ (Q.quad ((+ 3) / 4) ((+ 1) / 4)) V.∷ (Q.quad ((-[1+ 0 ]) / 4) ((+ 1) / 4)) V.∷ V.[]) i))

case956Verified : C.Verified case956
case956Verified = C.extract {m = C.checkCase case956} C.found

-- RootShell 957
case957 : C.Case
case957 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 38 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case957Verified : C.Verified case957
case957Verified = C.extract {m = C.checkCase case957} C.found

-- RootShell 958
case958 : C.Case
case958 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 38 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case958Verified : C.Verified case958
case958Verified = C.extract {m = C.checkCase case958} C.found

-- RootShell 959
case959 : C.Case
case959 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 38 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case959Verified : C.Verified case959
case959Verified = C.extract {m = C.checkCase case959} C.found
