module DASHI.ComputerScience.HyperfabricGraphCopyWrapExact where

-- Signed local macro arithmetic for the graph/FRACTRAN application.
-- Classical transfer/copy counter programs and Conway FRACTRAN prior art.
-- JMD/SFM cross-representation direction; DASHI native carry/borrow weld.
-- This module proves the local macro laws, not the full graph compiler.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B

-- Iteration count is a boundary witness; value updates use native trits.
grow : Nat → B.Counter → B.Counter
grow zero c = c
grow (suc n) c = grow n (B.inc c)

growDecode : (n : Nat) (c : B.Counter) →
  B.decode (grow n c) ≡ n + B.decode c
growDecode zero c = refl
growDecode (suc n) c =
  trans (growDecode n (B.inc c))
    (trans (cong (n +_) (B.decodeInc c)) (+-suc n (B.decode c)))

growEmpty : (n : Nat) → grow n B.empty ≡ B.encode n
growEmpty n = B.decodeInjective _ _
  (trans (growDecode n B.empty)
    (trans (+-identityʳ n) (sym (B.decodeEncode n))))

record Triple : Set where
  constructor triple
  field
    source scratch destination : B.Counter
open Triple public

-- Positive branch: one unit from source to scratch AND destination.
-- Zero branch: no transport. Native decrement is guarded.
drain : Nat → Triple → Triple
drain zero t = t
drain (suc n) (triple B.empty tmp dst) = triple B.empty tmp dst
drain (suc n) (triple (B.positive p) tmp dst) =
  drain n (triple (B.predP p) (B.inc tmp) (B.inc dst))

drainExact : (n : Nat) (tmp dst : B.Counter) →
  drain n (triple (B.encode n) tmp dst) ≡
  triple B.empty (grow n tmp) (grow n dst)
drainExact zero tmp dst = refl
drainExact (suc n) tmp dst rewrite B.predInc (B.encode n) =
  drainExact n (B.inc tmp) (B.inc dst)

-- Restore the operand without modifying the copied destination.
restore : Nat → Triple → Triple
restore zero t = t
restore (suc n) (triple src B.empty dst) = triple src B.empty dst
restore (suc n) (triple src (B.positive p) dst) =
  restore n (triple (B.inc src) (B.predP p) dst)

restoreExact : (n : Nat) (src dst : B.Counter) →
  restore n (triple src (B.encode n) dst) ≡
  triple (grow n src) B.empty dst
restoreExact zero src dst = refl
restoreExact (suc n) src dst rewrite B.predInc (B.encode n) =
  restoreExact n (B.inc src) dst

copy : B.Counter → B.Counter → Triple
copy src dst =
  let n = B.decode src in
  restore n (drain n (triple src B.empty dst))

copyEncoded : (n : Nat) (dst : B.Counter) →
  copy (B.encode n) dst ≡ triple (B.encode n) B.empty (grow n dst)
copyEncoded n dst rewrite B.decodeEncode n | drainExact n B.empty dst
  | growEmpty n | restoreExact n B.empty (grow n dst) | growEmpty n = refl

copyExact : (src dst : B.Counter) →
  copy src dst ≡ triple src B.empty (grow (B.decode src) dst)
copyExact src dst =
  trans (cong (λ c → copy c dst) (sym (B.encodeDecode src)))
    (trans (copyEncoded (B.decode src) dst)
      (cong (λ c → triple c B.empty (grow (B.decode src) dst))
        (B.encodeDecode src)))

-- Same source read twice remains two mathematical contributions.
copyDestination : (src dst : B.Counter) →
  B.decode (destination (copy src dst)) ≡ B.decode src + B.decode dst
copyDestination src dst =
  trans (cong (λ t → B.decode (destination t)) (copyExact src dst))
        (growDecode (B.decode src) dst)

copyTwice : (src dst : B.Counter) →
  B.decode (destination (copy src (destination (copy src dst)))) ≡
  B.decode src + (B.decode src + B.decode dst)
copyTwice src dst =
  trans (copyDestination src (destination (copy src dst)))
    (cong (B.decode src +_) (copyDestination src dst))

-- Literal valuation guard subtracts a fixed positive exponent. No modular
-- arithmetic is used to decide whether the source has enough trits.
take : Nat → B.Counter → Maybe B.Counter
take zero c = just c
take (suc n) B.empty = nothing
take (suc n) (B.positive p) = take n (B.predP p)

takeEnough : (n m : Nat) →
  take n (B.encode (n + m)) ≡ just (B.encode m)
takeEnough zero m = refl
takeEnough (suc n) m rewrite B.predInc (B.encode (n + m)) = takeEnough n m

takeShort : (n k : Nat) →
  take (suc (n + k)) (B.encode n) ≡ nothing
takeShort zero k = refl
takeShort (suc n) k rewrite B.predInc (B.encode n) = takeShort n k

wrap : Nat → B.Counter → B.Counter × B.Counter
wrap modulus c with take modulus c
... | nothing = c , B.empty
... | just r = r , B.encode 1

wrapEnough : (modulus m : Nat) →
  wrap modulus (B.encode (modulus + m)) ≡ (B.encode m , B.encode 1)
wrapEnough modulus m rewrite takeEnough modulus m = refl

wrapShort : (n k : Nat) →
  wrap (suc (n + k)) (B.encode n) ≡ (B.encode n , B.empty)
wrapShort n k rewrite takeShort n k = refl

-- The high branch is a single subtraction, not arbitrary modular reduction.
-- For two u8 inputs their sum is at most 510, so at most one wrap is needed.
-- The full typed-domain/rule compiler proof and general word bound remain
-- separate from these local equations.
