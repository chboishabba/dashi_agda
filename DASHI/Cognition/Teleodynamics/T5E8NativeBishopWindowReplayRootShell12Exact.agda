module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayRootShell12Exact where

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

-- RootShell 576
case576 : C.Case
case576 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 286) / 128) ((+ 287) / 128)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 37 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 3 ]) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 7) / 2) ((-[1+ 2 ]) / 2)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case576Verified : C.Verified case576
case576Verified = C.extract {m = C.checkCase case576} C.found

-- RootShell 577
case577 : C.Case
case577 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case577Verified : C.Verified case577
case577Verified = C.extract {m = C.checkCase case577} C.found

-- RootShell 578
case578 : C.Case
case578 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i))

case578Verified : C.Verified case578
case578Verified = C.extract {m = C.checkCase case578} C.found

-- RootShell 579
case579 : C.Case
case579 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case579Verified : C.Verified case579
case579Verified = C.extract {m = C.checkCase case579} C.found

-- RootShell 580
case580 : C.Case
case580 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case580Verified : C.Verified case580
case580Verified = C.extract {m = C.checkCase case580} C.found

-- RootShell 581
case581 : C.Case
case581 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case581Verified : C.Verified case581
case581Verified = C.extract {m = C.checkCase case581} C.found

-- RootShell 582
case582 : C.Case
case582 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case582Verified : C.Verified case582
case582Verified = C.extract {m = C.checkCase case582} C.found

-- RootShell 583
case583 : C.Case
case583 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 2 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 102 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case583Verified : C.Verified case583
case583Verified = C.extract {m = C.checkCase case583} C.found

-- RootShell 584
case584 : C.Case
case584 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 34 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case584Verified : C.Verified case584
case584Verified = C.extract {m = C.checkCase case584} C.found

-- RootShell 585
case585 : C.Case
case585 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case585Verified : C.Verified case585
case585Verified = C.extract {m = C.checkCase case585} C.found

-- RootShell 586
case586 : C.Case
case586 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 143) / 64) ((+ 144) / 64)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 125 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ V.[]) i))

case586Verified : C.Verified case586
case586Verified = C.extract {m = C.checkCase case586} C.found

-- RootShell 587
case587 : C.Case
case587 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case587Verified : C.Verified case587
case587Verified = C.extract {m = C.checkCase case587} C.found

-- RootShell 588
case588 : C.Case
case588 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 4) / 1) ((+ 2) / 1)) V.∷ V.[]) i))

case588Verified : C.Verified case588
case588Verified = C.extract {m = C.checkCase case588} C.found

-- RootShell 589
case589 : C.Case
case589 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 4) / 1) ((+ 2) / 1)) V.∷ V.[]) i))

case589Verified : C.Verified case589
case589Verified = C.extract {m = C.checkCase case589} C.found

-- RootShell 590
case590 : C.Case
case590 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case590Verified : C.Verified case590
case590Verified = C.extract {m = C.checkCase case590} C.found

-- RootShell 591
case591 : C.Case
case591 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case591Verified : C.Verified case591
case591Verified = C.extract {m = C.checkCase case591} C.found

-- RootShell 592
case592 : C.Case
case592 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case592Verified : C.Verified case592
case592Verified = C.extract {m = C.checkCase case592} C.found

-- RootShell 593
case593 : C.Case
case593 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i))

case593Verified : C.Verified case593
case593Verified = C.extract {m = C.checkCase case593} C.found

-- RootShell 594
case594 : C.Case
case594 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 2 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 102 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case594Verified : C.Verified case594
case594Verified = C.extract {m = C.checkCase case594} C.found

-- RootShell 595
case595 : C.Case
case595 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 143) / 64) ((+ 144) / 64)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 181 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ V.[]) i))

case595Verified : C.Verified case595
case595Verified = C.extract {m = C.checkCase case595} C.found

-- RootShell 596
case596 : C.Case
case596 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 34 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case596Verified : C.Verified case596
case596Verified = C.extract {m = C.checkCase case596} C.found

-- RootShell 597
case597 : C.Case
case597 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case597Verified : C.Verified case597
case597Verified = C.extract {m = C.checkCase case597} C.found

-- RootShell 598
case598 : C.Case
case598 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 4) / 1) ((+ 2) / 1)) V.∷ V.[]) i))

case598Verified : C.Verified case598
case598Verified = C.extract {m = C.checkCase case598} C.found

-- RootShell 599
case599 : C.Case
case599 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 7) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 4) / 1) ((+ 2) / 1)) V.∷ V.[]) i))

case599Verified : C.Verified case599
case599Verified = C.extract {m = C.checkCase case599} C.found

-- RootShell 600
case600 : C.Case
case600 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case600Verified : C.Verified case600
case600Verified = C.extract {m = C.checkCase case600} C.found

-- RootShell 601
case601 : C.Case
case601 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 15) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case601Verified : C.Verified case601
case601Verified = C.extract {m = C.checkCase case601} C.found

-- RootShell 602
case602 : C.Case
case602 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case602Verified : C.Verified case602
case602Verified = C.extract {m = C.checkCase case602} C.found

-- RootShell 603
case603 : C.Case
case603 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case603Verified : C.Verified case603
case603Verified = C.extract {m = C.checkCase case603} C.found

-- RootShell 604
case604 : C.Case
case604 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case604Verified : C.Verified case604
case604Verified = C.extract {m = C.checkCase case604} C.found

-- RootShell 605
case605 : C.Case
case605 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case605Verified : C.Verified case605
case605Verified = C.extract {m = C.checkCase case605} C.found

-- RootShell 606
case606 : C.Case
case606 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case606Verified : C.Verified case606
case606Verified = C.extract {m = C.checkCase case606} C.found

-- RootShell 607
case607 : C.Case
case607 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case607Verified : C.Verified case607
case607Verified = C.extract {m = C.checkCase case607} C.found

-- RootShell 608
case608 : C.Case
case608 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 48 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 70 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 86 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 103 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 121 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 3) / 10)) V.∷ V.[]) i))

case608Verified : C.Verified case608
case608Verified = C.extract {m = C.checkCase case608} C.found

-- RootShell 609
case609 : C.Case
case609 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case609Verified : C.Verified case609
case609Verified = C.extract {m = C.checkCase case609} C.found

-- RootShell 610
case610 : C.Case
case610 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case610Verified : C.Verified case610
case610Verified = C.extract {m = C.checkCase case610} C.found

-- RootShell 611
case611 : C.Case
case611 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case611Verified : C.Verified case611
case611Verified = C.extract {m = C.checkCase case611} C.found

-- RootShell 612
case612 : C.Case
case612 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case612Verified : C.Verified case612
case612Verified = C.extract {m = C.checkCase case612} C.found

-- RootShell 613
case613 : C.Case
case613 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case613Verified : C.Verified case613
case613Verified = C.extract {m = C.checkCase case613} C.found

-- RootShell 614
case614 : C.Case
case614 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 62 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 86 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 90 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 95 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case614Verified : C.Verified case614
case614Verified = C.extract {m = C.checkCase case614} C.found

-- RootShell 615
case615 : C.Case
case615 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case615Verified : C.Verified case615
case615Verified = C.extract {m = C.checkCase case615} C.found

-- RootShell 616
case616 : C.Case
case616 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 70 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 79 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 91 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 94 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case616Verified : C.Verified case616
case616Verified = C.extract {m = C.checkCase case616} C.found

-- RootShell 617
case617 : C.Case
case617 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case617Verified : C.Verified case617
case617Verified = C.extract {m = C.checkCase case617} C.found

-- RootShell 618
case618 : C.Case
case618 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 91 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 113 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case618Verified : C.Verified case618
case618Verified = C.extract {m = C.checkCase case618} C.found

-- RootShell 619
case619 : C.Case
case619 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case619Verified : C.Verified case619
case619Verified = C.extract {m = C.checkCase case619} C.found

-- RootShell 620
case620 : C.Case
case620 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case620Verified : C.Verified case620
case620Verified = C.extract {m = C.checkCase case620} C.found

-- RootShell 621
case621 : C.Case
case621 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case621Verified : C.Verified case621
case621Verified = C.extract {m = C.checkCase case621} C.found

-- RootShell 622
case622 : C.Case
case622 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case622Verified : C.Verified case622
case622Verified = C.extract {m = C.checkCase case622} C.found

-- RootShell 623
case623 : C.Case
case623 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case623Verified : C.Verified case623
case623Verified = C.extract {m = C.checkCase case623} C.found
