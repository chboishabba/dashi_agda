module DASHI.Cognition.Teleodynamics.E8HigherRootPleccativeBlocksExact where

-- JMD/DASHI. Original E8 opposed scalar decoder, arranged in the
-- actual prime-power basis: zeta^j (a_j + b_j omega), zeta^h=omega.
-- A single root shift is a cyclic block carry. No independent DFT.
-- Source-written, kernel acceptance pending.

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Vec using (Vec; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; trans)
import DASHI.Biology.Physical.C3CubeCyclotomicFourierExact as C
import DASHI.Cognition.Teleodynamics.E8AmbientPleccativeReadbackExact as P

Blocks : Nat → Set
Blocks n = Vec C.Cyclotomic3 n

Code : Nat → Set
Code n = Vec P.Probes n

encode : ∀ {n} → Blocks n → Code n
encode [] = []
encode (x ∷ xs) = P.encode x ∷ encode xs

decode : ∀ {n} → Code n → Blocks n
decode [] = []
decode (x ∷ xs) = P.decode x ∷ decode xs

readback : ∀ {n} (x : Blocks n) → decode (encode x) ≡ x
readback [] = refl
readback (x ∷ xs) = cong₂ _∷_ (P.decodeExact x) (readback xs)

-- Split the shifted tail and final coefficient without a global rank
-- conversion. For a length h nonempty vector, carry its last entry.
push : ∀ {A : Set} {n} → A → Vec A n → Vec A n × A
push x [] = [] , x
push x (y ∷ ys) = (x ∷ proj₁ (push y ys)) , proj₂ (push y ys)

decodePush : ∀ {n} (x : P.Probes) (xs : Code n) →
  (decode (proj₁ (push x xs)) , P.decode (proj₂ (push x xs))) ≡
  push (P.decode x) (decode xs)
decodePush x [] = refl
decodePush x (y ∷ ys) =
  cong (λ p → (P.decode x ∷ proj₁ p) , proj₂ p) (decodePush y ys)

shift : ∀ {n} → Blocks (suc n) → Blocks (suc n)
shift (x ∷ xs) = (C.omega C.*C proj₂ (push x xs)) ∷ proj₁ (push x xs)

shiftCode : ∀ {n} → Code (suc n) → Code (suc n)
shiftCode (x ∷ xs) =
  P.encode (C.omega C.*C P.decode (proj₂ (push x xs))) ∷ proj₁ (push x xs)

shiftPaid : ∀ {n} (p : Code (suc n)) → decode (shiftCode p) ≡ shift (decode p)
shiftPaid (x ∷ xs) =
  trans (cong (λ z → z ∷ decode (proj₁ (push x xs)))
    (P.decodeExact (C.omega C.*C P.decode (proj₂ (push x xs)))))
    (cong (λ p → (C.omega C.*C proj₂ p) ∷ proj₁ p) (decodePush x xs))

shiftN : ∀ {n} → Nat → Blocks (suc n) → Blocks (suc n)
shiftN zero x = x
shiftN (suc k) x = shift (shiftN k x)

shiftCodeN : ∀ {n} → Nat → Code (suc n) → Code (suc n)
shiftCodeN zero p = p
shiftCodeN (suc k) p = shiftCode (shiftCodeN k p)

shiftNPaid : ∀ {n} k (p : Code (suc n)) →
  decode (shiftCodeN k p) ≡ shiftN k (decode p)
shiftNPaid zero p = refl
shiftNPaid (suc k) p =
  trans (shiftPaid (shiftCodeN k p)) (cong shift (shiftNPaid k p))

acquiredShift : ∀ {n} k (x : Blocks (suc n)) →
  decode (shiftCodeN k (encode x)) ≡ shiftN k x
acquiredShift k x =
  trans (shiftNPaid k (encode x)) (cong (shiftN k) (readback x))

-- This is a coefficient-vector proof for the actual power-basis
-- carry, not an analytic identification of the selected Bishop
-- root or a proof that arbitrary h defines a cyclotomic field.
