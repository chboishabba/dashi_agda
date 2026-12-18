module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayUnit02Exact where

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

-- Unit 96
case96 : C.Case
case96 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 35) / 16) ((+ 36) / 16)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case96Verified : C.Verified case96
case96Verified = C.extract {m = C.checkCase case96} C.found

-- Unit 97
case97 : C.Case
case97 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case97Verified : C.Verified case97
case97Verified = C.extract {m = C.checkCase case97} C.found

-- Unit 98
case98 : C.Case
case98 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case98Verified : C.Verified case98
case98Verified = C.extract {m = C.checkCase case98} C.found

-- Unit 99
case99 : C.Case
case99 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case99Verified : C.Verified case99
case99Verified = C.extract {m = C.checkCase case99} C.found

-- Unit 100
case100 : C.Case
case100 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 35) / 16) ((+ 36) / 16)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case100Verified : C.Verified case100
case100Verified = C.extract {m = C.checkCase case100} C.found

-- Unit 101
case101 : C.Case
case101 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case101Verified : C.Verified case101
case101Verified = C.extract {m = C.checkCase case101} C.found

-- Unit 102
case102 : C.Case
case102 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case102Verified : C.Verified case102
case102Verified = C.extract {m = C.checkCase case102} C.found

-- Unit 103
case103 : C.Case
case103 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case103Verified : C.Verified case103
case103Verified = C.extract {m = C.checkCase case103} C.found

-- Unit 104
case104 : C.Case
case104 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case104Verified : C.Verified case104
case104Verified = C.extract {m = C.checkCase case104} C.found

-- Unit 105
case105 : C.Case
case105 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case105Verified : C.Verified case105
case105Verified = C.extract {m = C.checkCase case105} C.found

-- Unit 106
case106 : C.Case
case106 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case106Verified : C.Verified case106
case106Verified = C.extract {m = C.checkCase case106} C.found

-- Unit 107
case107 : C.Case
case107 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case107Verified : C.Verified case107
case107Verified = C.extract {m = C.checkCase case107} C.found

-- Unit 108
case108 : C.Case
case108 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 30 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case108Verified : C.Verified case108
case108Verified = C.extract {m = C.checkCase case108} C.found

-- Unit 109
case109 : C.Case
case109 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case109Verified : C.Verified case109
case109Verified = C.extract {m = C.checkCase case109} C.found

-- Unit 110
case110 : C.Case
case110 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case110Verified : C.Verified case110
case110Verified = C.extract {m = C.checkCase case110} C.found

-- Unit 111
case111 : C.Case
case111 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case111Verified : C.Verified case111
case111Verified = C.extract {m = C.checkCase case111} C.found

-- Unit 112
case112 : C.Case
case112 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case112Verified : C.Verified case112
case112Verified = C.extract {m = C.checkCase case112} C.found

-- Unit 113
case113 : C.Case
case113 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case113Verified : C.Verified case113
case113Verified = C.extract {m = C.checkCase case113} C.found

-- Unit 114
case114 : C.Case
case114 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case114Verified : C.Verified case114
case114Verified = C.extract {m = C.checkCase case114} C.found

-- Unit 115
case115 : C.Case
case115 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case115Verified : C.Verified case115
case115Verified = C.extract {m = C.checkCase case115} C.found

-- Unit 116
case116 : C.Case
case116 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 1) / 10)) V.∷ (Q.quad ((-[1+ 14 ]) / 10) ((-[1+ 6 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 0 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 7 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case116Verified : C.Verified case116
case116Verified = C.extract {m = C.checkCase case116} C.found

-- Unit 117
case117 : C.Case
case117 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case117Verified : C.Verified case117
case117Verified = C.extract {m = C.checkCase case117} C.found

-- Unit 118
case118 : C.Case
case118 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case118Verified : C.Verified case118
case118Verified = C.extract {m = C.checkCase case118} C.found

-- Unit 119
case119 : C.Case
case119 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 2 ]) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 18 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case119Verified : C.Verified case119
case119Verified = C.extract {m = C.checkCase case119} C.found

-- Unit 120
case120 : C.Case
case120 = C.receipt (Q.quad ((+ 7) / 4) ((-[1+ 2 ]) / 4)) (λ i → V.lookup ((Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 5) / 10) ((+ 3) / 10)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ (Q.quad ((-[1+ 4 ]) / 10) ((-[1+ 2 ]) / 10)) V.∷ V.[]) i) (C.bracket ((+ 35) / 16) ((+ 36) / 16)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 13 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 15 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 31 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case120Verified : C.Verified case120
case120Verified = C.extract {m = C.checkCase case120} C.found
