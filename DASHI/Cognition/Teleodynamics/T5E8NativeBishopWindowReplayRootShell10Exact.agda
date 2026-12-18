module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayRootShell10Exact where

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

-- RootShell 480
case480 : C.Case
case480 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case480Verified : C.Verified case480
case480Verified = C.extract {m = C.checkCase case480} C.found

-- RootShell 481
case481 : C.Case
case481 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case481Verified : C.Verified case481
case481Verified = C.extract {m = C.checkCase case481} C.found

-- RootShell 482
case482 : C.Case
case482 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case482Verified : C.Verified case482
case482Verified = C.extract {m = C.checkCase case482} C.found

-- RootShell 483
case483 : C.Case
case483 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case483Verified : C.Verified case483
case483Verified = C.extract {m = C.checkCase case483} C.found

-- RootShell 484
case484 : C.Case
case484 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case484Verified : C.Verified case484
case484Verified = C.extract {m = C.checkCase case484} C.found

-- RootShell 485
case485 : C.Case
case485 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case485Verified : C.Verified case485
case485Verified = C.extract {m = C.checkCase case485} C.found

-- RootShell 486
case486 : C.Case
case486 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case486Verified : C.Verified case486
case486Verified = C.extract {m = C.checkCase case486} C.found

-- RootShell 487
case487 : C.Case
case487 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 1 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case487Verified : C.Verified case487
case487Verified = C.extract {m = C.checkCase case487} C.found

-- RootShell 488
case488 : C.Case
case488 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case488Verified : C.Verified case488
case488Verified = C.extract {m = C.checkCase case488} C.found

-- RootShell 489
case489 : C.Case
case489 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case489Verified : C.Verified case489
case489Verified = C.extract {m = C.checkCase case489} C.found

-- RootShell 490
case490 : C.Case
case490 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case490Verified : C.Verified case490
case490Verified = C.extract {m = C.checkCase case490} C.found

-- RootShell 491
case491 : C.Case
case491 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case491Verified : C.Verified case491
case491Verified = C.extract {m = C.checkCase case491} C.found

-- RootShell 492
case492 : C.Case
case492 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case492Verified : C.Verified case492
case492Verified = C.extract {m = C.checkCase case492} C.found

-- RootShell 493
case493 : C.Case
case493 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case493Verified : C.Verified case493
case493Verified = C.extract {m = C.checkCase case493} C.found

-- RootShell 494
case494 : C.Case
case494 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case494Verified : C.Verified case494
case494Verified = C.extract {m = C.checkCase case494} C.found

-- RootShell 495
case495 : C.Case
case495 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case495Verified : C.Verified case495
case495Verified = C.extract {m = C.checkCase case495} C.found

-- RootShell 496
case496 : C.Case
case496 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case496Verified : C.Verified case496
case496Verified = C.extract {m = C.checkCase case496} C.found

-- RootShell 497
case497 : C.Case
case497 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case497Verified : C.Verified case497
case497Verified = C.extract {m = C.checkCase case497} C.found

-- RootShell 498
case498 : C.Case
case498 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case498Verified : C.Verified case498
case498Verified = C.extract {m = C.checkCase case498} C.found

-- RootShell 499
case499 : C.Case
case499 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 1 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 4 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case499Verified : C.Verified case499
case499Verified = C.extract {m = C.checkCase case499} C.found

-- RootShell 500
case500 : C.Case
case500 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 1 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case500Verified : C.Verified case500
case500Verified = C.extract {m = C.checkCase case500} C.found

-- RootShell 501
case501 : C.Case
case501 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case501Verified : C.Verified case501
case501Verified = C.extract {m = C.checkCase case501} C.found

-- RootShell 502
case502 : C.Case
case502 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case502Verified : C.Verified case502
case502Verified = C.extract {m = C.checkCase case502} C.found

-- RootShell 503
case503 : C.Case
case503 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case503Verified : C.Verified case503
case503Verified = C.extract {m = C.checkCase case503} C.found

-- RootShell 504
case504 : C.Case
case504 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case504Verified : C.Verified case504
case504Verified = C.extract {m = C.checkCase case504} C.found

-- RootShell 505
case505 : C.Case
case505 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case505Verified : C.Verified case505
case505Verified = C.extract {m = C.checkCase case505} C.found

-- RootShell 506
case506 : C.Case
case506 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case506Verified : C.Verified case506
case506Verified = C.extract {m = C.checkCase case506} C.found

-- RootShell 507
case507 : C.Case
case507 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case507Verified : C.Verified case507
case507Verified = C.extract {m = C.checkCase case507} C.found

-- RootShell 508
case508 : C.Case
case508 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case508Verified : C.Verified case508
case508Verified = C.extract {m = C.checkCase case508} C.found

-- RootShell 509
case509 : C.Case
case509 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case509Verified : C.Verified case509
case509Verified = C.extract {m = C.checkCase case509} C.found

-- RootShell 510
case510 : C.Case
case510 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case510Verified : C.Verified case510
case510Verified = C.extract {m = C.checkCase case510} C.found

-- RootShell 511
case511 : C.Case
case511 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 1 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 4 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case511Verified : C.Verified case511
case511Verified = C.extract {m = C.checkCase case511} C.found

-- RootShell 512
case512 : C.Case
case512 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 1 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 22 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case512Verified : C.Verified case512
case512Verified = C.extract {m = C.checkCase case512} C.found

-- RootShell 513
case513 : C.Case
case513 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case513Verified : C.Verified case513
case513Verified = C.extract {m = C.checkCase case513} C.found

-- RootShell 514
case514 : C.Case
case514 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 37 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case514Verified : C.Verified case514
case514Verified = C.extract {m = C.checkCase case514} C.found

-- RootShell 515
case515 : C.Case
case515 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 37 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case515Verified : C.Verified case515
case515Verified = C.extract {m = C.checkCase case515} C.found

-- RootShell 516
case516 : C.Case
case516 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 37 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case516Verified : C.Verified case516
case516Verified = C.extract {m = C.checkCase case516} C.found

-- RootShell 517
case517 : C.Case
case517 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case517Verified : C.Verified case517
case517Verified = C.extract {m = C.checkCase case517} C.found

-- RootShell 518
case518 : C.Case
case518 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case518Verified : C.Verified case518
case518Verified = C.extract {m = C.checkCase case518} C.found

-- RootShell 519
case519 : C.Case
case519 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case519Verified : C.Verified case519
case519Verified = C.extract {m = C.checkCase case519} C.found

-- RootShell 520
case520 : C.Case
case520 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 39 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case520Verified : C.Verified case520
case520Verified = C.extract {m = C.checkCase case520} C.found

-- RootShell 521
case521 : C.Case
case521 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case521Verified : C.Verified case521
case521Verified = C.extract {m = C.checkCase case521} C.found

-- RootShell 522
case522 : C.Case
case522 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case522Verified : C.Verified case522
case522Verified = C.extract {m = C.checkCase case522} C.found

-- RootShell 523
case523 : C.Case
case523 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case523Verified : C.Verified case523
case523Verified = C.extract {m = C.checkCase case523} C.found

-- RootShell 524
case524 : C.Case
case524 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case524Verified : C.Verified case524
case524Verified = C.extract {m = C.checkCase case524} C.found

-- RootShell 525
case525 : C.Case
case525 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 56 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case525Verified : C.Verified case525
case525Verified = C.extract {m = C.checkCase case525} C.found

-- RootShell 526
case526 : C.Case
case526 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 45 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case526Verified : C.Verified case526
case526Verified = C.extract {m = C.checkCase case526} C.found

-- RootShell 527
case527 : C.Case
case527 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 72 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case527Verified : C.Verified case527
case527Verified = C.extract {m = C.checkCase case527} C.found
