module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayRootShell00Exact where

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

-- RootShell 0
case0 : C.Case
case0 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case0Verified : C.Verified case0
case0Verified = C.extract {m = C.checkCase case0} C.found

-- RootShell 1
case1 : C.Case
case1 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case1Verified : C.Verified case1
case1Verified = C.extract {m = C.checkCase case1} C.found

-- RootShell 2
case2 : C.Case
case2 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case2Verified : C.Verified case2
case2Verified = C.extract {m = C.checkCase case2} C.found

-- RootShell 3
case3 : C.Case
case3 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case3Verified : C.Verified case3
case3Verified = C.extract {m = C.checkCase case3} C.found

-- RootShell 4
case4 : C.Case
case4 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case4Verified : C.Verified case4
case4Verified = C.extract {m = C.checkCase case4} C.found

-- RootShell 5
case5 : C.Case
case5 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case5Verified : C.Verified case5
case5Verified = C.extract {m = C.checkCase case5} C.found

-- RootShell 6
case6 : C.Case
case6 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case6Verified : C.Verified case6
case6Verified = C.extract {m = C.checkCase case6} C.found

-- RootShell 7
case7 : C.Case
case7 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case7Verified : C.Verified case7
case7Verified = C.extract {m = C.checkCase case7} C.found

-- RootShell 8
case8 : C.Case
case8 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case8Verified : C.Verified case8
case8Verified = C.extract {m = C.checkCase case8} C.found

-- RootShell 9
case9 : C.Case
case9 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case9Verified : C.Verified case9
case9Verified = C.extract {m = C.checkCase case9} C.found

-- RootShell 10
case10 : C.Case
case10 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case10Verified : C.Verified case10
case10Verified = C.extract {m = C.checkCase case10} C.found

-- RootShell 11
case11 : C.Case
case11 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case11Verified : C.Verified case11
case11Verified = C.extract {m = C.checkCase case11} C.found

-- RootShell 12
case12 : C.Case
case12 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case12Verified : C.Verified case12
case12Verified = C.extract {m = C.checkCase case12} C.found

-- RootShell 13
case13 : C.Case
case13 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case13Verified : C.Verified case13
case13Verified = C.extract {m = C.checkCase case13} C.found

-- RootShell 14
case14 : C.Case
case14 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case14Verified : C.Verified case14
case14Verified = C.extract {m = C.checkCase case14} C.found

-- RootShell 15
case15 : C.Case
case15 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 27 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case15Verified : C.Verified case15
case15Verified = C.extract {m = C.checkCase case15} C.found

-- RootShell 16
case16 : C.Case
case16 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case16Verified : C.Verified case16
case16Verified = C.extract {m = C.checkCase case16} C.found

-- RootShell 17
case17 : C.Case
case17 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case17Verified : C.Verified case17
case17Verified = C.extract {m = C.checkCase case17} C.found

-- RootShell 18
case18 : C.Case
case18 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case18Verified : C.Verified case18
case18Verified = C.extract {m = C.checkCase case18} C.found

-- RootShell 19
case19 : C.Case
case19 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case19Verified : C.Verified case19
case19Verified = C.extract {m = C.checkCase case19} C.found

-- RootShell 20
case20 : C.Case
case20 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case20Verified : C.Verified case20
case20Verified = C.extract {m = C.checkCase case20} C.found

-- RootShell 21
case21 : C.Case
case21 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case21Verified : C.Verified case21
case21Verified = C.extract {m = C.checkCase case21} C.found

-- RootShell 22
case22 : C.Case
case22 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case22Verified : C.Verified case22
case22Verified = C.extract {m = C.checkCase case22} C.found

-- RootShell 23
case23 : C.Case
case23 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case23Verified : C.Verified case23
case23Verified = C.extract {m = C.checkCase case23} C.found

-- RootShell 24
case24 : C.Case
case24 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case24Verified : C.Verified case24
case24Verified = C.extract {m = C.checkCase case24} C.found

-- RootShell 25
case25 : C.Case
case25 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case25Verified : C.Verified case25
case25Verified = C.extract {m = C.checkCase case25} C.found

-- RootShell 26
case26 : C.Case
case26 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 27 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 34 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case26Verified : C.Verified case26
case26Verified = C.extract {m = C.checkCase case26} C.found

-- RootShell 27
case27 : C.Case
case27 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case27Verified : C.Verified case27
case27Verified = C.extract {m = C.checkCase case27} C.found

-- RootShell 28
case28 : C.Case
case28 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 34 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case28Verified : C.Verified case28
case28Verified = C.extract {m = C.checkCase case28} C.found

-- RootShell 29
case29 : C.Case
case29 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case29Verified : C.Verified case29
case29Verified = C.extract {m = C.checkCase case29} C.found

-- RootShell 30
case30 : C.Case
case30 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case30Verified : C.Verified case30
case30Verified = C.extract {m = C.checkCase case30} C.found

-- RootShell 31
case31 : C.Case
case31 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case31Verified : C.Verified case31
case31Verified = C.extract {m = C.checkCase case31} C.found

-- RootShell 32
case32 : C.Case
case32 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case32Verified : C.Verified case32
case32Verified = C.extract {m = C.checkCase case32} C.found

-- RootShell 33
case33 : C.Case
case33 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case33Verified : C.Verified case33
case33Verified = C.extract {m = C.checkCase case33} C.found

-- RootShell 34
case34 : C.Case
case34 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 34 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case34Verified : C.Verified case34
case34Verified = C.extract {m = C.checkCase case34} C.found

-- RootShell 35
case35 : C.Case
case35 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case35Verified : C.Verified case35
case35Verified = C.extract {m = C.checkCase case35} C.found

-- RootShell 36
case36 : C.Case
case36 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case36Verified : C.Verified case36
case36Verified = C.extract {m = C.checkCase case36} C.found

-- RootShell 37
case37 : C.Case
case37 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 56 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case37Verified : C.Verified case37
case37Verified = C.extract {m = C.checkCase case37} C.found

-- RootShell 38
case38 : C.Case
case38 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 72 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case38Verified : C.Verified case38
case38Verified = C.extract {m = C.checkCase case38} C.found

-- RootShell 39
case39 : C.Case
case39 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case39Verified : C.Verified case39
case39Verified = C.extract {m = C.checkCase case39} C.found

-- RootShell 40
case40 : C.Case
case40 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case40Verified : C.Verified case40
case40Verified = C.extract {m = C.checkCase case40} C.found

-- RootShell 41
case41 : C.Case
case41 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 57 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 6) / 1) ((+ 3) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case41Verified : C.Verified case41
case41Verified = C.extract {m = C.checkCase case41} C.found

-- RootShell 42
case42 : C.Case
case42 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case42Verified : C.Verified case42
case42Verified = C.extract {m = C.checkCase case42} C.found

-- RootShell 43
case43 : C.Case
case43 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case43Verified : C.Verified case43
case43Verified = C.extract {m = C.checkCase case43} C.found

-- RootShell 44
case44 : C.Case
case44 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 71) / 32) ((+ 72) / 32)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 27 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 51 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 57 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 73 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((-[1+ 2 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case44Verified : C.Verified case44
case44Verified = C.extract {m = C.checkCase case44} C.found

-- RootShell 45
case45 : C.Case
case45 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 71) / 32) ((+ 72) / 32)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 45 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 61 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 79 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((-[1+ 2 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case45Verified : C.Verified case45
case45Verified = C.extract {m = C.checkCase case45} C.found

-- RootShell 46
case46 : C.Case
case46 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 73 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case46Verified : C.Verified case46
case46Verified = C.extract {m = C.checkCase case46} C.found

-- RootShell 47
case47 : C.Case
case47 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 71) / 32) ((+ 72) / 32)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 37 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 63 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 73 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((-[1+ 2 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case47Verified : C.Verified case47
case47Verified = C.extract {m = C.checkCase case47} C.found
