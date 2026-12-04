module DASHI.Crypto.ModularHyperfabricOperationReceiptExact where

-- Same-object centered integer accounting on actual operation-labelled links.
-- Represent signed integer x as (positive,negative), interpreted p-n.
-- No truncated subtraction and no assumption that product carry is a trit.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
import DASHI.Crypto.FiniteMLWEVectorLabExact as Lab
import DASHI.Crypto.ModularHyperfabricOperationIncidenceExact as O
import DASHI.Crypto.ModularHyperfabricBranchingDAGExact as G
import DASHI.Crypto.ModularHyperfabricFlatPrefixExact as F
import DASHI.Crypto.ModularHyperfabricWireAdmissionExact as W
import DASHI.Algebra.Trit as T

Signed : Set
Signed = Nat × Nat

add : Signed → Signed → Signed
add (p , n) (r , s) = p + r , n + s

neg : Signed → Signed
neg (p , n) = n , p

mul : Signed → Signed → Signed
mul (p , n) (r , s) = p * r + n * s , p * s + n * r

center : Lab.Z5 → Signed
center Lab.z0 = 0 , 0
center Lab.z1 = 1 , 0
center Lab.z2 = 2 , 0
center Lab.z3 = 0 , 2
center Lab.z4 = 0 , 1

raw : O.Operation → Lab.Z5 → Lab.Z5 → Signed
raw O.plus a b = add (center a) (center b)
raw O.times a b = mul (center a) (center b)
raw O.reflectedTimes a b = neg (mul (center a) (center b))

-- Cross-added identity: raw = center(result) + 5*(credit-debit).
-- Credit/debit are local coefficients, not globally telescoping through
-- multiplication. Both are explicit even for negative products.
record Lift (op : O.Operation) (a b : Lab.Z5) : Set where
  constructor lifted
  field
    credit debit : Nat
    balance : proj₁ (raw op a b) +
      (proj₂ (center (O.combine5 op a b)) + 5 * debit) ≡
      proj₂ (raw op a b) +
      (proj₁ (center (O.combine5 op a b)) + 5 * credit)

lift : ∀ op a b → Lift op a b
lift O.plus Lab.z0 Lab.z0 = lifted 0 0 refl
lift O.plus Lab.z0 Lab.z1 = lifted 0 0 refl
lift O.plus Lab.z0 Lab.z2 = lifted 0 0 refl
lift O.plus Lab.z0 Lab.z3 = lifted 0 0 refl
lift O.plus Lab.z0 Lab.z4 = lifted 0 0 refl
lift O.plus Lab.z1 Lab.z0 = lifted 0 0 refl
lift O.plus Lab.z1 Lab.z1 = lifted 0 0 refl
lift O.plus Lab.z1 Lab.z2 = lifted 1 0 refl
lift O.plus Lab.z1 Lab.z3 = lifted 0 0 refl
lift O.plus Lab.z1 Lab.z4 = lifted 0 0 refl
lift O.plus Lab.z2 Lab.z0 = lifted 0 0 refl
lift O.plus Lab.z2 Lab.z1 = lifted 1 0 refl
lift O.plus Lab.z2 Lab.z2 = lifted 1 0 refl
lift O.plus Lab.z2 Lab.z3 = lifted 0 0 refl
lift O.plus Lab.z2 Lab.z4 = lifted 0 0 refl
lift O.plus Lab.z3 Lab.z0 = lifted 0 0 refl
lift O.plus Lab.z3 Lab.z1 = lifted 0 0 refl
lift O.plus Lab.z3 Lab.z2 = lifted 0 0 refl
lift O.plus Lab.z3 Lab.z3 = lifted 0 1 refl
lift O.plus Lab.z3 Lab.z4 = lifted 0 1 refl
lift O.plus Lab.z4 Lab.z0 = lifted 0 0 refl
lift O.plus Lab.z4 Lab.z1 = lifted 0 0 refl
lift O.plus Lab.z4 Lab.z2 = lifted 0 0 refl
lift O.plus Lab.z4 Lab.z3 = lifted 0 1 refl
lift O.plus Lab.z4 Lab.z4 = lifted 0 0 refl
lift O.times Lab.z0 Lab.z0 = lifted 0 0 refl
lift O.times Lab.z0 Lab.z1 = lifted 0 0 refl
lift O.times Lab.z0 Lab.z2 = lifted 0 0 refl
lift O.times Lab.z0 Lab.z3 = lifted 0 0 refl
lift O.times Lab.z0 Lab.z4 = lifted 0 0 refl
lift O.times Lab.z1 Lab.z0 = lifted 0 0 refl
lift O.times Lab.z1 Lab.z1 = lifted 0 0 refl
lift O.times Lab.z1 Lab.z2 = lifted 0 0 refl
lift O.times Lab.z1 Lab.z3 = lifted 0 0 refl
lift O.times Lab.z1 Lab.z4 = lifted 0 0 refl
lift O.times Lab.z2 Lab.z0 = lifted 0 0 refl
lift O.times Lab.z2 Lab.z1 = lifted 0 0 refl
lift O.times Lab.z2 Lab.z2 = lifted 1 0 refl
lift O.times Lab.z2 Lab.z3 = lifted 0 1 refl
lift O.times Lab.z2 Lab.z4 = lifted 0 0 refl
lift O.times Lab.z3 Lab.z0 = lifted 0 0 refl
lift O.times Lab.z3 Lab.z1 = lifted 0 0 refl
lift O.times Lab.z3 Lab.z2 = lifted 0 1 refl
lift O.times Lab.z3 Lab.z3 = lifted 1 0 refl
lift O.times Lab.z3 Lab.z4 = lifted 0 0 refl
lift O.times Lab.z4 Lab.z0 = lifted 0 0 refl
lift O.times Lab.z4 Lab.z1 = lifted 0 0 refl
lift O.times Lab.z4 Lab.z2 = lifted 0 0 refl
lift O.times Lab.z4 Lab.z3 = lifted 0 0 refl
lift O.times Lab.z4 Lab.z4 = lifted 0 0 refl
lift O.reflectedTimes Lab.z0 Lab.z0 = lifted 0 0 refl
lift O.reflectedTimes Lab.z0 Lab.z1 = lifted 0 0 refl
lift O.reflectedTimes Lab.z0 Lab.z2 = lifted 0 0 refl
lift O.reflectedTimes Lab.z0 Lab.z3 = lifted 0 0 refl
lift O.reflectedTimes Lab.z0 Lab.z4 = lifted 0 0 refl
lift O.reflectedTimes Lab.z1 Lab.z0 = lifted 0 0 refl
lift O.reflectedTimes Lab.z1 Lab.z1 = lifted 0 0 refl
lift O.reflectedTimes Lab.z1 Lab.z2 = lifted 0 0 refl
lift O.reflectedTimes Lab.z1 Lab.z3 = lifted 0 0 refl
lift O.reflectedTimes Lab.z1 Lab.z4 = lifted 0 0 refl
lift O.reflectedTimes Lab.z2 Lab.z0 = lifted 0 0 refl
lift O.reflectedTimes Lab.z2 Lab.z1 = lifted 0 0 refl
lift O.reflectedTimes Lab.z2 Lab.z2 = lifted 0 1 refl
lift O.reflectedTimes Lab.z2 Lab.z3 = lifted 1 0 refl
lift O.reflectedTimes Lab.z2 Lab.z4 = lifted 0 0 refl
lift O.reflectedTimes Lab.z3 Lab.z0 = lifted 0 0 refl
lift O.reflectedTimes Lab.z3 Lab.z1 = lifted 0 0 refl
lift O.reflectedTimes Lab.z3 Lab.z2 = lifted 1 0 refl
lift O.reflectedTimes Lab.z3 Lab.z3 = lifted 0 1 refl
lift O.reflectedTimes Lab.z3 Lab.z4 = lifted 0 0 refl
lift O.reflectedTimes Lab.z4 Lab.z0 = lifted 0 0 refl
lift O.reflectedTimes Lab.z4 Lab.z1 = lifted 0 0 refl
lift O.reflectedTimes Lab.z4 Lab.z2 = lifted 0 0 refl
lift O.reflectedTimes Lab.z4 Lab.z3 = lifted 0 0 refl
lift O.reflectedTimes Lab.z4 Lab.z4 = lifted 0 0 refl

linkLift : ∀ {n} {g : G.Graph n} (ts : O.Labels g) (e : G.Link g) →
  Lift (O.tagAt ts e) (O.Z5.read ts (G.childL e)) (O.Z5.read ts (G.childR e))
linkLift ts e = lift (O.tagAt ts e)
  (O.Z5.read ts (G.childL e)) (O.Z5.read ts (G.childR e))

-- Explicit bridge from the raw operation to the ACTUAL parent readout.
linkBalance : ∀ {n} {g : G.Graph n} (ts : O.Labels g) (e : G.Link g) →
  let op = O.tagAt ts e
      a = O.Z5.read ts (G.childL e)
      b = O.Z5.read ts (G.childR e)
      r = O.Z5.read ts (G.parent e)
      w = linkLift ts e
  in proj₁ (raw op a b) + (proj₂ (center r) + 5 * Lift.debit w) ≡
     proj₂ (raw op a b) + (proj₁ (center r) + 5 * Lift.credit w)
linkBalance ts e rewrite O.Z5.linkExact ts e = Lift.balance (linkLift ts e)

-- Exact whole logical operation frame. Distinct outer schema [+1,+1]
-- prevents old additive-only frames from being silently treated as this
-- format. Length-delimited inner v1 graph and newest-first label words.
Payload : Set
Payload = Σ F.Context (λ _ → Σ Nat (λ n → Σ (G.Graph n) O.Labels))

write : ∀ {n} {g : G.Graph n} → F.Context → O.Labels g → List T.Trit
write {g = g} ctx ts =
  T.pos ∷ T.pos ∷
  F.writeWordInto (F.writeFrame ctx (W.writeGraph g))
    (F.writeWordInto (O.writeLabels ts) [])

admit : List T.Trit → List T.Trit → Maybe Payload
admit graphWord labelWord with F.readFrame graphWord
... | nothing = nothing
... | just (ctx , (n , g)) with O.readLabels g labelWord
...   | nothing = nothing
...   | just ts = just (ctx , (n , (g , ts)))

readLabelWord : List T.Trit → List T.Trit → Maybe Payload
readLabelWord graphWord rest with F.readWord rest
... | F.bad = nothing
... | F.ok labels [] = admit graphWord labels
... | F.ok labels (_ ∷ _) = nothing

read : List T.Trit → Maybe Payload
read (T.pos ∷ T.pos ∷ xs) with F.readWord xs
... | F.bad = nothing
... | F.ok graphWord rest = readLabelWord graphWord rest
read _ = nothing

wireExact : ∀ {n} {g : G.Graph n} ctx (ts : O.Labels g) →
  read (write ctx ts) ≡ just (ctx , (n , (g , ts)))
wireExact {g = g} ctx ts
  rewrite F.wordExact (F.writeFrame ctx (W.writeGraph g))
    (F.writeWordInto (O.writeLabels ts) [])
  | F.wordExact (O.writeLabels ts) []
  | F.graphFrameExact ctx g
  | O.labelsExact ts = refl

readBits : List Bool → Maybe Payload
readBits bs with F.readBits bs
... | nothing = nothing
... | just ts = read ts

bitWireExact : ∀ {n} {g : G.Graph n} ctx (ts : O.Labels g) →
  readBits (F.bitsInto (write ctx ts) []) ≡ just (ctx , (n , (g , ts)))
bitWireExact ctx ts rewrite F.bitsExact (write ctx ts) = wireExact ctx ts

-- The old additive-only frame has the wrong outer schema.
oldSchemaRefused : ∀ ctx g → read (F.writeFrame ctx g) ≡ nothing
oldSchemaRefused (F.context s l c) g = refl
