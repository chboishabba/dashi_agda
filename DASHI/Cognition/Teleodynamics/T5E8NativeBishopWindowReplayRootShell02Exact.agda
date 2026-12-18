module DASHI.Cognition.Teleodynamics.T5E8NativeBishopWindowReplayRootShell02Exact where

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

-- RootShell 96
case96 : C.Case
case96 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 3 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 0 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 4 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case96Verified : C.Verified case96
case96Verified = C.extract {m = C.checkCase case96} C.found

-- RootShell 97
case97 : C.Case
case97 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 16 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case97Verified : C.Verified case97
case97Verified = C.extract {m = C.checkCase case97} C.found

-- RootShell 98
case98 : C.Case
case98 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case98Verified : C.Verified case98
case98Verified = C.extract {m = C.checkCase case98} C.found

-- RootShell 99
case99 : C.Case
case99 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case99Verified : C.Verified case99
case99Verified = C.extract {m = C.checkCase case99} C.found

-- RootShell 100
case100 : C.Case
case100 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case100Verified : C.Verified case100
case100Verified = C.extract {m = C.checkCase case100} C.found

-- RootShell 101
case101 : C.Case
case101 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case101Verified : C.Verified case101
case101Verified = C.extract {m = C.checkCase case101} C.found

-- RootShell 102
case102 : C.Case
case102 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((-[1+ 1 ]) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case102Verified : C.Verified case102
case102Verified = C.extract {m = C.checkCase case102} C.found

-- RootShell 103
case103 : C.Case
case103 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case103Verified : C.Verified case103
case103Verified = C.extract {m = C.checkCase case103} C.found

-- RootShell 104
case104 : C.Case
case104 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((-[1+ 1 ]) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case104Verified : C.Verified case104
case104Verified = C.extract {m = C.checkCase case104} C.found

-- RootShell 105
case105 : C.Case
case105 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case105Verified : C.Verified case105
case105Verified = C.extract {m = C.checkCase case105} C.found

-- RootShell 106
case106 : C.Case
case106 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((+ 2) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case106Verified : C.Verified case106
case106Verified = C.extract {m = C.checkCase case106} C.found

-- RootShell 107
case107 : C.Case
case107 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 4) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 6 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 11 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case107Verified : C.Verified case107
case107Verified = C.extract {m = C.checkCase case107} C.found

-- RootShell 108
case108 : C.Case
case108 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 10 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case108Verified : C.Verified case108
case108Verified = C.extract {m = C.checkCase case108} C.found

-- RootShell 109
case109 : C.Case
case109 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case109Verified : C.Verified case109
case109Verified = C.extract {m = C.checkCase case109} C.found

-- RootShell 110
case110 : C.Case
case110 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case110Verified : C.Verified case110
case110Verified = C.extract {m = C.checkCase case110} C.found

-- RootShell 111
case111 : C.Case
case111 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case111Verified : C.Verified case111
case111Verified = C.extract {m = C.checkCase case111} C.found

-- RootShell 112
case112 : C.Case
case112 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 8 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case112Verified : C.Verified case112
case112Verified = C.extract {m = C.checkCase case112} C.found

-- RootShell 113
case113 : C.Case
case113 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case113Verified : C.Verified case113
case113Verified = C.extract {m = C.checkCase case113} C.found

-- RootShell 114
case114 : C.Case
case114 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 20 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case114Verified : C.Verified case114
case114Verified = C.extract {m = C.checkCase case114} C.found

-- RootShell 115
case115 : C.Case
case115 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((-[1+ 1 ]) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case115Verified : C.Verified case115
case115Verified = C.extract {m = C.checkCase case115} C.found

-- RootShell 116
case116 : C.Case
case116 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 25 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 54 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case116Verified : C.Verified case116
case116Verified = C.extract {m = C.checkCase case116} C.found

-- RootShell 117
case117 : C.Case
case117 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 29 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 32 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 2) ((+ 3) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((-[1+ 0 ]) / 2)) V.∷ V.[]) i))

case117Verified : C.Verified case117
case117Verified = C.extract {m = C.checkCase case117} C.found

-- RootShell 118
case118 : C.Case
case118 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case118Verified : C.Verified case118
case118Verified = C.extract {m = C.checkCase case118} C.found

-- RootShell 119
case119 : C.Case
case119 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case119Verified : C.Verified case119
case119Verified = C.extract {m = C.checkCase case119} C.found

-- RootShell 120
case120 : C.Case
case120 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case120Verified : C.Verified case120
case120Verified = C.extract {m = C.checkCase case120} C.found

-- RootShell 121
case121 : C.Case
case121 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case121Verified : C.Verified case121
case121Verified = C.extract {m = C.checkCase case121} C.found

-- RootShell 122
case122 : C.Case
case122 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case122Verified : C.Verified case122
case122Verified = C.extract {m = C.checkCase case122} C.found

-- RootShell 123
case123 : C.Case
case123 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case123Verified : C.Verified case123
case123Verified = C.extract {m = C.checkCase case123} C.found

-- RootShell 124
case124 : C.Case
case124 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case124Verified : C.Verified case124
case124Verified = C.extract {m = C.checkCase case124} C.found

-- RootShell 125
case125 : C.Case
case125 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case125Verified : C.Verified case125
case125Verified = C.extract {m = C.checkCase case125} C.found

-- RootShell 126
case126 : C.Case
case126 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 12 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 52 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case126Verified : C.Verified case126
case126Verified = C.extract {m = C.checkCase case126} C.found

-- RootShell 127
case127 : C.Case
case127 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 4 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case127Verified : C.Verified case127
case127Verified = C.extract {m = C.checkCase case127} C.found

-- RootShell 128
case128 : C.Case
case128 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case128Verified : C.Verified case128
case128Verified = C.extract {m = C.checkCase case128} C.found

-- RootShell 129
case129 : C.Case
case129 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 45 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case129Verified : C.Verified case129
case129Verified = C.extract {m = C.checkCase case129} C.found

-- RootShell 130
case130 : C.Case
case130 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case130Verified : C.Verified case130
case130Verified = C.extract {m = C.checkCase case130} C.found

-- RootShell 131
case131 : C.Case
case131 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 48 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case131Verified : C.Verified case131
case131Verified = C.extract {m = C.checkCase case131} C.found

-- RootShell 132
case132 : C.Case
case132 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case132Verified : C.Verified case132
case132Verified = C.extract {m = C.checkCase case132} C.found

-- RootShell 133
case133 : C.Case
case133 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 45 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 65 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 74 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i))

case133Verified : C.Verified case133
case133Verified = C.extract {m = C.checkCase case133} C.found

-- RootShell 134
case134 : C.Case
case134 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case134Verified : C.Verified case134
case134Verified = C.extract {m = C.checkCase case134} C.found

-- RootShell 135
case135 : C.Case
case135 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 17 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 58 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 77 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case135Verified : C.Verified case135
case135Verified = C.extract {m = C.checkCase case135} C.found

-- RootShell 136
case136 : C.Case
case136 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 36 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case136Verified : C.Verified case136
case136Verified = C.extract {m = C.checkCase case136} C.found

-- RootShell 137
case137 : C.Case
case137 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 3 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case137Verified : C.Verified case137
case137Verified = C.extract {m = C.checkCase case137} C.found

-- RootShell 138
case138 : C.Case
case138 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 8) / 4) ((+ 9) / 4)) (C.rawPrimal (λ i → V.lookup (((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((-[1+ 4 ]) / 5) ((+ 2) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 5) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((+ 1) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((+ 1) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 10) ((-[1+ 0 ]) / 10)) ∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) ∷ []) V.∷ V.[]) i))

case138Verified : C.Verified case138
case138Verified = C.extract {m = C.checkCase case138} C.found

-- RootShell 139
case139 : C.Case
case139 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 45 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case139Verified : C.Verified case139
case139Verified = C.extract {m = C.checkCase case139} C.found

-- RootShell 140
case140 : C.Case
case140 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 5 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 26 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 41 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 55 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((-[1+ 0 ]) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case140Verified : C.Verified case140
case140Verified = C.extract {m = C.checkCase case140} C.found

-- RootShell 141
case141 : C.Case
case141 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((-[1+ 2 ]) / 5)) V.∷ (Q.quad ((-[1+ 0 ]) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((+ 1) / 5)) V.∷ (Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 0 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 4 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 9 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 19 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 37 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 3) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 2) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case141Verified : C.Verified case141
case141Verified = C.extract {m = C.checkCase case141} C.found

-- RootShell 142
case142 : C.Case
case142 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 0) / 5) ((+ 2) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 2 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 4) / 2) ((+ 5) / 2)) (C.rawDual 3 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 2 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 14 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 24 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ (Q.quad ((+ 1) / 2) ((+ 1) / 2)) V.∷ V.[]) i))

case142Verified : C.Verified case142
case142Verified = C.extract {m = C.checkCase case142} C.found

-- RootShell 143
case143 : C.Case
case143 = C.receipt (Q.quad ((+ 14) / 142) ((-[1+ 4 ]) / 142)) (λ i → V.lookup ((Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ (Q.quad ((+ 5) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((-[1+ 4 ]) / 5) ((-[1+ 0 ]) / 5)) V.∷ (Q.quad ((+ 0) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 5) ((+ 3) / 5)) V.∷ (Q.quad ((+ 0) / 5) ((-[1+ 1 ]) / 5)) V.∷ V.[]) i) (C.bracket ((+ 17) / 8) ((+ 18) / 8)) (C.rawDual 5 (λ i → V.lookup ((Fin.fromℕ< (toWitness {a? = NP._<?_ 21 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 23 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 28 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 33 240} _)) V.∷ (Fin.fromℕ< (toWitness {a? = NP._<?_ 53 240} _)) V.∷ V.[]) i) (λ i → V.lookup ((Q.quad ((+ 1) / 1) ((+ 0) / 1)) V.∷ (Q.quad ((+ 5) / 1) ((-[1+ 1 ]) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ (Q.quad ((-[1+ 1 ]) / 1) ((+ 1) / 1)) V.∷ V.[]) i))

case143Verified : C.Verified case143
case143Verified = C.extract {m = C.checkCase case143} C.found
