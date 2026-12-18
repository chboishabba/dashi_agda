module DASHI.ComputerScience.HyperfabricGraphCopyWrapExact where

-- Signed local macro arithmetic for the graph/FRACTRAN application.
-- Classical transfer/copy counter programs and Conway FRACTRAN prior art.
-- JMD/SFM cross-representation direction; DASHI native carry/borrow weld.
-- This module proves the local macro laws, not the full graph compiler.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricBalancedCounterExact as B
import DASHI.ComputerScience.HyperfabricWideAffineRadixExact as A
import DASHI.ComputerScience.HyperfabricActivationAddressExact as Address
open import Data.Vec.Base using (Vec)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; con; _:=_)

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


-- Actual emitted copyAdd: drain the source into two distinct outputs,
-- then drain the saved source back. The unrelated destination survives
-- the second drain. The literal clock includes both fallback pairs.
module EmittedCopy (n d : Nat) where
  module Capture = A.UnitDrain 1 1 zero d
  module Restore = A.UnitDrain 1 zero zero (n + d)

  captureExact : A.run (A.double (suc n)) Capture.D.scan
    (Capture.D.state Capture.D.loop n zero d) ≡
    just (Capture.D.state Capture.D.done zero n (n + d))
  captureExact = trans (Capture.exact n)
    (cong₂ (λ x y → just (Capture.D.state Capture.D.done zero x y))
      (trans (+-identityʳ (n * 1)) (*-identityʳ n))
      (cong (_+ d) (*-identityʳ n)))

  restoreExactStage : A.run (A.double (suc n)) Restore.D.scan
    (Restore.D.state Restore.D.loop n zero (n + d)) ≡
    just (Restore.D.state Restore.D.done zero n (n + d))
  restoreExactStage = trans (Restore.exact n)
    (cong₂ (λ x y → just (Restore.D.state Restore.D.done zero x y))
      (trans (+-identityʳ (n * 1)) (*-identityʳ n))
      (cong (_+ (n + d)) (*-zeroʳ n)))

  -- Source semantics uses the same n twice when an add aliases its
  -- operands. The copy preserves n before the second use.
  aliasSum : n + (n + d) ≡ (n + n) + d
  aliasSum = sym (+-assoc n n d)

-- Typed CFG edge() takes every RHS from the original register snapshot.
-- The generated edge() first captures the entire ordered RHS list into
-- private scratch, then writes destinations. This is precisely the
-- source parallel-copy semantics, including cycles and self-copies.
module ParallelPhi (W : Set) (n : Nat) where
  module L = Address.Lens W
  Registers : Set
  Registers = Vec W n
  Copy : Set
  Copy = Fin n × Fin n
  Saved : Set
  Saved = Fin n × W

  capture : Registers → List Copy → List Saved
  capture old [] = []
  capture old ((dst , src) ∷ cs) = (dst , L.get src old) ∷ capture old cs

  install : List Saved → Registers → Registers
  install [] current = current
  install ((dst , value) ∷ cs) current =
    install cs (L.put dst value current)

  sourceWrite : Registers → List Copy → Registers → Registers
  sourceWrite old [] current = current
  sourceWrite old ((dst , src) ∷ cs) current =
    sourceWrite old cs (L.put dst (L.get src old) current)

  parallelExact : (old current : Registers) (cs : List Copy) →
    install (capture old cs) current ≡ sourceWrite old cs current
  parallelExact old current [] = refl
  parallelExact old current ((dst , src) ∷ cs) =
    parallelExact old (L.put dst (L.get src old) current) cs

  data Untouched (i : Fin n) : List Copy → Set where
    empty : Untouched i []
    keep : ∀ {dst src cs} → (dst ≡ i → ⊥) → Untouched i cs →
      Untouched i ((dst , src) ∷ cs)

  untouched : (old current : Registers) (i : Fin n) (cs : List Copy) →
    Untouched i cs → L.get i (install (capture old cs) current) ≡ L.get i current
  untouched old current i [] empty = refl
  untouched old current i ((dst , src) ∷ cs) (keep apart rest) =
    trans (untouched old (L.put dst (L.get src old) current) i cs rest)
      (L.getOther dst i apart (L.get src old) current)


  -- The native edge captures all RHS words before clearing a single
  -- destination. Clock model is independent of the generated replay.
  -- value measures the exact natural valuation of an admitted word.
  module Clock (value : W → Nat) where
    contribution : Registers → Copy → Nat
    contribution old (dst , src) =
      6 * value (L.get src old) + (2 * value (L.get dst old) + 8)

    phiCost : Registers → List Copy → Nat
    phiCost old [] = zero
    phiCost old (p ∷ ps) = contribution old p + phiCost old ps

    -- Cost of the actual capture/clear/move stages, without the final
    -- edge pair. Each RHS is read from the original pre-phi snapshot.
    captures : Registers → List Copy → Nat
    captures old [] = zero
    captures old ((dst , src) ∷ ps) =
      (4 * value (L.get src old) + 4) + captures old ps

    installs : Registers → List Copy → Nat
    installs old [] = zero
    installs old ((dst , src) ∷ ps) =
      (2 * value (L.get dst old) + 2 +
        (2 * value (L.get src old) + 2)) + installs old ps

    -- Distinct destinations imply that the pre-write value of each
    -- next destination is still its snapshot value. Reuse Untouched
    -- rather than assume that arbitrary repeated destinations commute.
    snapshotDestination : (old : Registers) (prefix : List Copy)
      (dst : Fin n) → Untouched dst prefix →
      L.get dst (install (capture old prefix) old) ≡ L.get dst old
    snapshotDestination old prefix dst apart = untouched old old dst prefix apart

    -- The stage clock is a sum, not a physical elapsed-time estimate.
    stageClock : Registers → List Copy → Nat
    stageClock old ps = captures old ps + (installs old ps + 2)


    -- Distinct destinations are an actual compiler admission gate.
    -- The dynamic cost reads each destination when its clear executes.
    data Distinct : List Copy → Set where
      distinctEmpty : Distinct []
      distinctNext : ∀ {dst src cs} → Untouched dst cs → Distinct cs →
        Distinct ((dst , src) ∷ cs)

    data Agree (old current : Registers) : List Copy → Set where
      agreeEmpty : Agree old current []
      agreeNext : ∀ {dst src cs} → L.get dst current ≡ L.get dst old →
        Agree old current cs → Agree old current ((dst , src) ∷ cs)

    agreeSelf : (old : Registers) (cs : List Copy) → Agree old old cs
    agreeSelf old [] = agreeEmpty
    agreeSelf old ((dst , src) ∷ ps) = agreeNext refl (agreeSelf old ps)

    agreePut : (old current : Registers) (i : Fin n) (v : W) (cs : List Copy) →
      Untouched i cs → Agree old current cs → Agree old (L.put i v current) cs
    agreePut old current i v [] empty agreeEmpty = agreeEmpty
    agreePut old current i v ((dst , src) ∷ cs) (keep apart untouched) (agreeNext eq agree) =
      agreeNext (trans (L.getOther i dst (λ e → apart (sym e)) v current) eq)
        (agreePut old current i v cs untouched agree)

    installClock : List Saved → Registers → Nat
    installClock [] current = zero
    installClock ((dst , v) ∷ cs) current =
      (2 * value (L.get dst current) + 2 + (2 * value v + 2)) +
        installClock cs (L.put dst v current)

    dynamicExact : (old current : Registers) (cs : List Copy) →
      Distinct cs → Agree old current cs →
      installClock (capture old cs) current ≡ installs old cs
    dynamicExact old current [] distinctEmpty agreeEmpty = refl
    dynamicExact old current ((dst , src) ∷ cs) (distinctNext untouched distinct) (agreeNext eq agree)
      rewrite eq | dynamicExact old (L.put dst (L.get src old) current) cs distinct
        (agreePut old current dst (L.get src old) cs untouched agree) = refl

    -- Discharge the exact polynomial clock, not merely endpoint equality.
    sumStep : (s d a b : Nat) →
      ((4 * s + 4) + a) + ((2 * d + 2 + (2 * s + 2)) + b) ≡
        (6 * s + (2 * d + 8)) + (a + b)
    sumStep = solve 4 (λ s d a b →
      ((con 4 :* s :+ con 4) :+ a) :+
        (((con 2 :* d :+ con 2) :+ (con 2 :* s :+ con 2)) :+ b)
      := (con 6 :* s :+ (con 2 :* d :+ con 8)) :+ (a :+ b)) refl

    costExact : (old : Registers) (cs : List Copy) →
      captures old cs + installs old cs ≡ phiCost old cs
    costExact old [] = refl
    costExact old ((dst , src) ∷ cs) =
      trans (sumStep (value (L.get src old)) (value (L.get dst old))
        (captures old cs) (installs old cs))
        (cong (contribution old (dst , src) +_) (costExact old cs))

    actualStageClock : (old : Registers) (cs : List Copy) → Nat
    actualStageClock old cs = captures old cs + (installClock (capture old cs) old + 2)

    actualClockExact : (old : Registers) (cs : List Copy) → Distinct cs →
      actualStageClock old cs ≡ phiCost old cs + 2
    actualClockExact old cs distinct
      rewrite dynamicExact old old cs distinct (agreeSelf old cs) =
      trans (sym (+-assoc (captures old cs) (installs old cs) 2))
        (cong (_+ 2) (costExact old cs))
