module DASHI.ComputerScience.HyperfabricWideAffineRadixExact where

-- Local arithmetic and arbitrary-count original-step refinement.
-- Conway ordered FRACTRAN, classical radix/affine loop laws; DASHI weld.
-- The generic fire premise is paid by a concrete priority table proof,
-- not inferred from the native first/last experiments.
open import DASHI.Core.Prelude
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
import DASHI.ComputerScience.HyperfabricIndexedPriorityExact as I
import Data.Nat.DivMod as D
open D using (_/_; _%_)

module Radix (k : Nat) where
  base : Nat
  base = suc k

  push : Nat → Nat → Nat
  push s d = d + s * base

  pop : Nat → Nat × Nat
  pop x = x / base , x % base

  remainderPush : (s d : Nat) → d < base → push s d % base ≡ d
  remainderPush s d bound =
    trans (D.[m+kn]%n≡m%n d s base) (D.m<n⇒m%n≡m bound)

  quotientPush : (s d : Nat) → d < base → push s d / base ≡ s
  quotientPush s d bound =
    trans (D.+-distrib-/ d (s * base) {base} small)
      (trans (cong₂ _+_ (D.m<n⇒m/n≡0 bound) (D.m*n/n≡m s base)) refl)
    where
    small : d % base + (s * base) % base < base
    small = subst (λ x → x < base)
      (sym (trans (cong₂ _+_ (D.m<n⇒m%n≡m bound)
        (D.m*n%n≡0 s base)) (+-identityʳ d))) bound

  popPush : (s d : Nat) → d < base → pop (push s d) ≡ (s , d)
  popPush s d bound rewrite quotientPush s d bound | remainderPush s d bound = refl

  pushPop : (x : Nat) → push (proj₁ (pop x)) (proj₂ (pop x)) ≡ x
  pushPop x = sym (D.m≡m%n+[m/n]*n x base)

  popDigitBound : (x : Nat) → proj₂ (pop x) < base
  popDigitBound x = D.m%n<n x base

-- A finite run of a partial original operation.
run : ∀ {S : Set} → Nat → (S → Maybe S) → S → Maybe S
run zero f s = just s
run (suc n) f s with f s
... | nothing = nothing
... | just t = run n f t

pair : ∀ {S : Set} → (S → Maybe S) → S → Maybe S
pair f s with f s
... | nothing = nothing
... | just t = f t

double : Nat → Nat
double zero = zero
double (suc n) = suc (suc (double n))

pairRun : ∀ {S : Set} (n : Nat) (f : S → Maybe S) (s : S) →
  run (double n) f s ≡ run n (pair f) s
pairRun zero f s = refl
pairRun (suc n) f s with f s
... | nothing = refl
... | just t with f t
...   | nothing = refl
...   | just u = pairRun n f u

-- The embedding includes the actual control tag, unchanged lanes and
-- the two varying valuations; intermediate microstates need not be pairs.
module Transfer (S : Set) (embed : Nat → Nat → S)
  (a b : Nat) (scanPair : S → Maybe S)
  (fire : (s d : Nat) → scanPair (embed (a + s) d) ≡ just (embed s (b + d))) where

  -- The whole repeated word is constructive; no machine-word bound.
  transfer : (n r d : Nat) →
    run n scanPair (embed (n * a + r) d) ≡ just (embed r (n * b + d))
  transfer zero r d = refl
  transfer (suc n) r d rewrite +-assoc a (n * a) r | fire (n * a + r) d
    | transfer n r (b + d) | sym (+-assoc (n * b) b d)
    | +-comm (n * b) b = refl

  -- Exact reopening after any chosen prefix: the unexecuted repetition
  -- count is retained rather than replaced by a rounded endpoint.
  prefix : (n m r d : Nat) →
    run n scanPair (embed ((n + m) * a + r) d) ≡
    just (embed (m * a + r) (n * b + d))
  prefix n m r d rewrite *-distribʳ-+ a n m
    | +-assoc (n * a) (m * a) r = transfer n (m * a + r) d

next : ∀ {S : Set} → (S → Maybe S) → Maybe S → Maybe S
next f nothing = nothing
next f (just s) = f s

runNext : ∀ {S : Set} (n : Nat) (f : S → Maybe S) (s : S) →
  run (suc n) f s ≡ next f (run n f s)
runNext zero f s with f s
... | nothing = refl
... | just t = refl
runNext (suc n) f s with f s
... | nothing = refl
... | just t = runNext n f t

module OriginalPair (S : Set) (embed : Nat → Nat → S)
  (a b : Nat) (scan : S → Maybe S)
  (fire : (s d : Nat) → pair scan (embed (a + s) d) ≡ just (embed s (b + d))) where

  module T = Transfer S embed a b (pair scan) fire

  originalClock : (n r d : Nat) →
    run (double n) scan (embed (n * a + r) d) ≡ just (embed r (n * b + d))
  originalClock n r d = trans (pairRun n scan (embed (n * a + r) d))
    (T.transfer n r d)

  originalPrefix : (n m r d : Nat) →
    run (double n) scan (embed ((n + m) * a + r) d) ≡
    just (embed (m * a + r) (n * b + d))
  originalPrefix n m r d =
    trans (pairRun n scan (embed ((n + m) * a + r) d)) (T.prefix n m r d)

  -- Odd original clocks reopen the actual intermediate control state,
  -- not a fabricated pair-boundary interpolation.
  originalOddPrefix : (n m r d : Nat) →
    run (suc (double n)) scan (embed ((n + m) * a + r) d) ≡
    scan (embed (m * a + r) (n * b + d))
  originalOddPrefix n m r d =
    trans (runNext (double n) scan (embed ((n + m) * a + r) d))
      (cong (next scan) (originalPrefix n m r d))

-- Shared binary multiplication macro: one iteration retains the product
-- residual. The proof is natural arithmetic, so it also projects through
-- any positive fixed-width residue chart. Classical shift/add identity.
shiftAddResidual : (p a e q : Nat) →
  p + a * (e + q * 2) ≡ (p + a * e) + (a * 2) * q
shiftAddResidual p a e q =
  trans (cong (p +_) (*-distribˡ-+ a e (q * 2)))
    (trans (cong (λ x → p + (a * e + x))
      (trans (cong (a *_) (*-comm q 2)) (sym (*-assoc a 2 q))))
      (sym (+-assoc p (a * e) ((a * 2) * q))))

-- Specialize the exact same equation to any positive-width radix.
shiftAddResidue : (k p a e q : Nat) →
  (p + a * (e + q * 2)) % suc k ≡ ((p + a * e) + (a * 2) * q) % suc k
shiftAddResidue k p a e q = cong (λ x → x % suc k) (shiftAddResidual p a e q)


-- Restoring division consumes one source digit at a time. The same
-- quotient/remainder primitive already used by the ranked continuation
-- gives the complete arithmetic residual, independently of word width.
module QuotientResidual (k : Nat) where
  module B = Radix k

  trial : Nat → Nat → Nat
  trial r e = 2 * r + e

  nextQ : Nat → Nat → Nat → Nat
  nextQ q r e = 2 * q + trial r e / suc k

  nextR : Nat → Nat → Nat
  nextR r e = trial r e % suc k

  -- Append digit e to the already processed prefix q*b+r.
  -- This equation is the restoring-division loop invariant.
  appendExact : (q r e : Nat) →
    2 * (q * suc k + r) + e ≡ nextQ q r e * suc k + nextR r e
  appendExact q r e =
    trans (cong (_+ e) (*-distribˡ-+ 2 (q * suc k) r))
      (trans (+-assoc (2 * (q * suc k)) (2 * r) e)
        (trans (cong₂ _+_ (sym (*-assoc 2 q (suc k)))
          (D.m≡m%n+[m/n]*n (trial r e) (suc k)))
          (trans (cong ((2 * q) * suc k +_)
                    (+-comm (nextR r e) ((trial r e / suc k) * suc k)))
            (trans (sym (+-assoc ((2 * q) * suc k)
              ((trial r e / suc k) * suc k) (nextR r e)))
              (cong (_+ nextR r e)
                (sym (*-distribʳ-+ (suc k) (2 * q) (trial r e / suc k))))))))

  nextBound : (r e : Nat) → nextR r e < suc k
  nextBound r e = B.popDigitBound (trial r e)

  -- Borrow arm: trial < b, so keep the residual and append zero.
  keepExact : (t : Nat) → t < suc k → B.pop t ≡ (zero , t)
  keepExact t small rewrite D.m<n⇒m/n≡0 small | D.m<n⇒m%n≡m small = refl

  -- Successful subtraction arm: trial=b+u with u<b. The existing
  -- radix inverse identifies its quotient digit as one and remainder u.
  subtractExact : (u : Nat) → u < suc k →
    B.pop (B.push 1 u) ≡ (1 , u)
  subtractExact u small = B.popPush 1 u small


-- Exact ancestor zipper: an arbitrary skipped suffix is one mixed-radix
-- digit in the product of the skipped frame radices. Keep the extent,
-- as in the PNP split-stack numeric transport; do not infer it from zero
-- digits or the magnitude of the payload.
module RankedAncestor (frameRadixMinusOne suffixRadixMinusOne : Nat) where
  module F = Radix frameRadixMinusOne
  module S = Radix suffixRadixMinusOne

  close : Nat → Nat → Nat → Nat
  close prefix frame suffix = S.push (F.push prefix frame) suffix

  reopen : Nat → Nat × (Nat × Nat)
  reopen rank with S.pop rank
  ... | trunk , suffix with F.pop trunk
  ...   | prefix , frame = prefix , (frame , suffix)

  reopenClose : (prefix frame suffix : Nat) →
    frame < F.base → suffix < S.base →
    reopen (close prefix frame suffix) ≡ (prefix , (frame , suffix))
  reopenClose prefix frame suffix frameBound suffixBound
    rewrite S.popPush (F.push prefix frame) suffix suffixBound
          | F.popPush prefix frame frameBound = refl

  -- A replacement changes only the selected frame digit. Prefix and
  -- skipped suffix are the exact original values, including zero padding.
  replacementExact : (prefix old new suffix : Nat) →
    old < F.base → new < F.base → suffix < S.base →
    reopen (close prefix old suffix) ≡ (prefix , (old , suffix)) ×
    reopen (close prefix new suffix) ≡ (prefix , (new , suffix))
  replacementExact prefix old new suffix oldBound newBound suffixBound =
    reopenClose prefix old suffix oldBound suffixBound ,
    reopenClose prefix new suffix newBound suffixBound


-- Concrete four-rule block emitted by literal_continuation_cfg.hpp
-- Builder::drain (also the unit-consumption typed/graph drain).
-- The fresh stages are the two private intermediate controls validated
-- by graph_fractran.hpp::validateGeneratedPairs. The list retains the
-- actual relative ordinal order [take, return, fallback, leave].
-- Up to two distinct produced lanes cover move, scale, copyAdd and
-- copyArg. Zero gain denotes an omitted destination, not a zero delta.
module GeneratedDrain (k b c u v : Nat) where
  amount : Nat
  amount = suc k

  data Control : Set where
    loop taken leaving done : Control

  data Rule : Set where
    take returnEdge fallback leave : Rule

  record State : Set where
    constructor state
    field
      control : Control
      source outA outB : Nat
  open State public

  controlsEqual : Control → Control → Bool
  controlsEqual loop loop = true
  controlsEqual taken taken = true
  controlsEqual leaving leaving = true
  controlsEqual done done = true
  controlsEqual _ _ = false

  from : Rule → Control
  from take = loop
  from returnEdge = taken
  from fallback = loop
  from leave = leaving

  sameControl : State → Rule → Bool
  sameControl s r = controlsEqual (control s) (from r)

  consume : Nat → Nat → Maybe Nat
  consume zero x = just x
  consume (suc n) zero = nothing
  consume (suc n) (suc x) = consume n x

  consumePlus : (n x : Nat) → consume n (n + x) ≡ just x
  consumePlus zero x = refl
  consumePlus (suc n) x = consumePlus n x

  consumeBelow : (n x : Nat) → x < n → consume n x ≡ nothing
  consumeBelow zero x ()
  consumeBelow (suc n) zero h = refl
  consumeBelow (suc n) (suc x) (s≤s h) = consumeBelow n x h

  effect : Rule → State → Maybe State
  effect take (state q x y z) with consume amount x
  ... | nothing = nothing
  ... | just r = just (state taken r (b + y) (c + z))
  effect returnEdge (state q x y z) = just (state loop x y z)
  effect fallback (state q x y z) = just (state leaving x y z)
  effect leave (state q x y z) = just (state done x y z)

  apply : Rule → State → Maybe State
  apply r s with sameControl s r
  ... | false = nothing
  ... | true = effect r s

  miss : (s : State) (r : Rule) → sameControl s r ≡ false → apply r s ≡ nothing
  miss s r eq rewrite eq = refl

  module Ordered = I.Indexed State Rule apply sameControl miss

  rows : List Rule
  rows = take ∷ returnEdge ∷ fallback ∷ leave ∷ []

  event : State → Maybe (Nat × State)
  event = Ordered.global rows

  scan : State → Maybe State
  scan s with event s
  ... | nothing = nothing
  ... | just (i , t) = just t

  takeOrdinal : (r y z : Nat) →
    event (state loop (amount + r) y z) ≡ just (0 , state taken r (b + y) (c + z))
  takeOrdinal r y z rewrite consumePlus amount r = refl

  returnOrdinal : (r y z : Nat) →
    event (state taken r y z) ≡ just (1 , state loop r y z)
  returnOrdinal r y z = refl

  fallbackOrdinal : (r y z : Nat) → r < amount →
    event (state loop r y z) ≡ just (2 , state leaving r y z)
  fallbackOrdinal r y z small rewrite consumeBelow amount r small = refl

  leaveOrdinal : (r y z : Nat) →
    event (state leaving r y z) ≡ just (3 , state done r y z)
  leaveOrdinal r y z = refl

  -- No local block rule at done. The ambient next block can execute.
  doneNoRule : (r y z : Nat) → event (state done r y z) ≡ nothing
  doneNoRule r y z = refl

  -- The indexed view retains the same original relative ordinal.
  indexedEvent : (s : State) → Ordered.indexed rows s ≡ event s
  indexedEvent = Ordered.priorityExact rows

  embed : Nat → Nat → State
  embed r d = state loop r (d * b + u) (d * c + v)

  -- Discharge the existing OriginalPair fire premise using the
  -- concrete selected original rules, not endpoint experiments.
  fire : (r d : Nat) → pair scan (embed (amount + r) d) ≡ just (embed r (1 + d))
  fire r d rewrite consumePlus amount r
    | +-assoc b (d * b) u | +-assoc c (d * c) v = refl

  module Clock = OriginalPair State embed amount 1 scan fire

  -- Every finite original prefix, including odd intermediate clocks,
  -- is now inherited from Clock.originalPrefix / originalOddPrefix.
  exit : (r d : Nat) → r < amount →
    pair scan (embed r d) ≡ just (state done r (d * b + u) (d * c + v))
  exit r d small rewrite consumeBelow amount r small = refl

  -- Complete maximal drain, including the two fallback fractions.
  -- The residue bound makes the fallback the first applicable rule.
  maximalDrain : (n r d : Nat) → r < amount →
    run (double (suc n)) scan (embed (n * amount + r) d) ≡
    just (state done r ((n * 1 + d) * b + u) ((n * 1 + d) * c + v))
  maximalDrain n r d small =
    trans (pairRun (suc n) scan (embed (n * amount + r) d))
      (trans (runNext n (pair scan) (embed (n * amount + r) d))
        (trans (cong (next (pair scan)) (Clock.T.transfer n r d))
          (exit r (n * 1 + d) small)))


  -- Exact original ordinals when the block starts at any table offset.
  -- The native drain gate checks the global control fibre [i , i+2]
  -- and the unique private stages [i+1] and [i+3].
  eventAt : Nat → State → Maybe (Nat × State)
  eventAt i s = Ordered.scan (Ordered.enumerate i rows) s

  takeAt : (i r y z : Nat) →
    eventAt i (state loop (amount + r) y z) ≡ just (i , state taken r (b + y) (c + z))
  takeAt i r y z rewrite consumePlus amount r = refl

  returnAt : (i r y z : Nat) →
    eventAt i (state taken r y z) ≡ just (suc i , state loop r y z)
  returnAt i r y z = refl

  fallbackAt : (i r y z : Nat) → r < amount →
    eventAt i (state loop r y z) ≡ just (suc (suc i) , state leaving r y z)
  fallbackAt i r y z small rewrite consumeBelow amount r small = refl

  leaveAt : (i r y z : Nat) →
    eventAt i (state leaving r y z) ≡ just (suc (suc (suc i)) , state done r y z)
  leaveAt i r y z = refl

  drainFromSeed : (n r : Nat) → r < amount →
    run (double (suc n)) scan (state loop (n * amount + r) u v) ≡
    just (state done r (n * b + u) (n * c + v))
  drainFromSeed n r small = trans (maximalDrain n r zero small)
    (cong (λ j → just (state done r (j * b + u) (j * c + v)))
      (trans (+-identityʳ (n * 1)) (*-identityʳ n)))

-- Unit drains are the actual clear, copy and move primitives. This
-- specializes the concrete rule proof, not the abstract fire premise.
module UnitDrain (b c u v : Nat) where
  module D = GeneratedDrain 0 b c u v

  exact : (n : Nat) →
    run (double (suc n)) D.scan (D.state D.loop n u v) ≡
    just (D.state D.done zero (n * b + u) (n * c + v))
  exact n = trans
    (cong (λ x → run (double (suc n)) D.scan (D.state D.loop x u v))
      (sym (trans (+-identityʳ (n * 1)) (*-identityʳ n))))
    (D.drainFromSeed n zero (s≤s z≤n))

-- The actual wide Builder::push emits scale-out, scale-back, digit move.
-- These are local stage witnesses; the native table provides the wiring
-- and lane renaming. The existing Radix.popPush owns the arithmetic
-- inverse. No assertion that all ambient source macros are yet proved.
module EmittedPush (k s d : Nat) where
  base : Nat
  base = suc k
  module Out = UnitDrain base zero zero zero
  module Back = UnitDrain 1 zero zero zero
  module Digit = UnitDrain 1 zero (s * base) zero

  scaleOut : run (double (suc s)) Out.D.scan (Out.D.state Out.D.loop s zero zero) ≡
    just (Out.D.state Out.D.done zero (s * base) zero)
  scaleOut = trans (Out.exact s)
    (cong₂ (λ x y → just (Out.D.state Out.D.done zero x y))
      (+-identityʳ (s * base))
      (trans (+-identityʳ (s * zero)) (*-zeroʳ s)))

  scaleBack : run (double (suc (s * base))) Back.D.scan
    (Back.D.state Back.D.loop (s * base) zero zero) ≡
    just (Back.D.state Back.D.done zero (s * base) zero)
  scaleBack = trans (Back.exact (s * base))
    (cong₂ (λ x y → just (Back.D.state Back.D.done zero x y))
      (trans (+-identityʳ ((s * base) * 1)) (*-identityʳ (s * base)))
      (trans (+-identityʳ ((s * base) * zero)) (*-zeroʳ (s * base))))

  module B = Radix k

  digitMove : run (double (suc d)) Digit.D.scan
    (Digit.D.state Digit.D.loop d (s * base) zero) ≡
    just (Digit.D.state Digit.D.done zero (B.push s d) zero)
  digitMove = trans (Digit.exact d)
    (cong₂ (λ x y → just (Digit.D.state Digit.D.done zero x y))
      (cong (_+ (s * base)) (*-identityʳ d))
      (trans (+-identityʳ (d * zero)) (*-zeroʳ d)))

-- Builder::pop emits quotient drain, remainder move and quotient move.
-- Parameter q is the exact quotient, r the exact remainder. No
-- physical execution cost bound is inferred from the literal clock.
module EmittedPop (k q r : Nat) where
  base : Nat
  base = suc k
  module Quot = GeneratedDrain k 1 zero zero zero
  module Rem = UnitDrain 1 zero zero zero
  module Restore = UnitDrain 1 zero zero zero

  quotientDrain : r < base →
    run (double (suc q)) Quot.scan (Quot.state Quot.loop (q * base + r) zero zero) ≡
    just (Quot.state Quot.done r q zero)
  quotientDrain small = trans (Quot.drainFromSeed q r small)
    (cong₂ (λ x y → just (Quot.state Quot.done r x y))
      (trans (+-identityʳ (q * 1)) (*-identityʳ q))
      (trans (+-identityʳ (q * zero)) (*-zeroʳ q)))

  remainderMove : run (double (suc r)) Rem.D.scan (Rem.D.state Rem.D.loop r zero zero) ≡
    just (Rem.D.state Rem.D.done zero r zero)
  remainderMove = trans (Rem.exact r)
    (cong₂ (λ x y → just (Rem.D.state Rem.D.done zero x y))
      (trans (+-identityʳ (r * 1)) (*-identityʳ r))
      (trans (+-identityʳ (r * zero)) (*-zeroʳ r)))

  quotientMove : run (double (suc q)) Restore.D.scan
    (Restore.D.state Restore.D.loop q zero zero) ≡
    just (Restore.D.state Restore.D.done zero q zero)
  quotientMove = trans (Restore.exact q)
    (cong₂ (λ x y → just (Restore.D.state Restore.D.done zero x y))
      (trans (+-identityʳ (q * 1)) (*-identityʳ q))
      (trans (+-identityʳ (q * zero)) (*-zeroʳ q)))


-- Exact site-dependent frame extent. The word list is in POP order
-- (last saved register first, then the owned prefix backwards).
-- The native emitter pushes these words in reverse, and appends the
-- call-site digit last. Site radix one is included (site digit zero).
module RankedWords (k : Nat) where
  module B = Radix k
  Digit : Set
  Digit = Σ Nat (λ d → d < B.base)
  Digits : Set
  Digits = List Digit

  count : Digits → Nat
  count [] = zero
  count (_ ∷ ds) = suc (count ds)

  values : Digits → List Nat
  values [] = []
  values ((d , bound) ∷ ds) = d ∷ values ds

  pack : Nat → Digits → Nat
  pack s [] = s
  pack s ((d , bound) ∷ ds) = B.push (pack s ds) d

  unpack : Nat → Nat → Nat × List Nat
  unpack zero rank = rank , []
  unpack (suc n) rank with B.pop rank
  ... | rest , d with unpack n rest
  ...   | prefix , ds = prefix , (d ∷ ds)

  unpackPack : (s : Nat) (ds : Digits) →
    unpack (count ds) (pack s ds) ≡ (s , values ds)
  unpackPack s [] = refl
  unpackPack s ((d , bound) ∷ ds)
    rewrite B.popPush (pack s ds) d bound | unpackPack s ds = refl

  module Site (j : Nat) where
    module S = Radix j

    packFrame : Nat → Digits → Nat → Nat
    packFrame s ds site = S.push (pack s ds) site

    -- The site is selected first; its immutable source descriptor
    -- supplies the exact number of saved register + owned words.
    unpackFrame : Nat → Nat → Nat × (Nat × List Nat)
    unpackFrame n rank with S.pop rank
    ... | rest , site with unpack n rest
    ...   | prefix , ds = site , (prefix , ds)

    frameExact : (s : Nat) (ds : Digits) (site : Nat) → site < S.base →
      unpackFrame (count ds) (packFrame s ds site) ≡
        (site , (s , values ds))
    frameExact s ds site bound
      rewrite S.popPush (pack s ds) site bound | unpackPack s ds = refl


    -- Site-dependent decoding takes the extent from the immutable site
    -- descriptor, not from a caller-selected width or the numeric rank.
    unpackBySite : (Nat → Nat) → Nat → Nat × (Nat × List Nat)
    unpackBySite extent rank with S.pop rank
    ... | rest , site with unpack (extent site) rest
    ...   | prefix , ds = site , (prefix , ds)

    frameBySiteExact : (extent : Nat → Nat) (s : Nat) (ds : Digits) (site : Nat) →
      site < S.base → extent site ≡ count ds →
      unpackBySite extent (packFrame s ds site) ≡ (site , (s , values ds))
    frameBySiteExact extent s ds site bound width
      rewrite S.popPush (pack s ds) site bound | width | unpackPack s ds = refl


    -- Site identity is retained even when the decoded frame descriptor
    -- and words happen to agree. No inverse of the public projection.
    siteInjective : (s t : Nat) (ds es : Digits) (i j : Nat) →
      i < S.base → j < S.base →
      packFrame s ds i ≡ packFrame t es j → i ≡ j
    siteInjective s t ds es i j ib jb eq =
      trans (sym (S.remainderPush (pack s ds) i ib))
        (trans (cong (λ x → x % S.base) eq)
          (S.remainderPush (pack t es) j jb))

    -- Dispatch the site, then decode the immutable site-dependent
    -- extent. Retain the preceding rank rather than just saved words.
    siteAndPrefixExact : (extent : Nat → Nat) (s : Nat) (ds : Digits)
      (i : Nat) → i < S.base → extent i ≡ count ds →
      proj₁ (unpackBySite extent (packFrame s ds i)) ≡ i ×
      proj₁ (proj₂ (unpackBySite extent (packFrame s ds i))) ≡ s
    siteAndPrefixExact extent s ds i bound width
      rewrite frameBySiteExact extent s ds i bound width = refl , refl

    -- Whole variable-width stack reconstruction, not just one frame.
    -- Stack order is newest first; every frame carries the immutable
    -- site-selected width and admitted bounded word digits.
    module Stack (extent : Nat → Nat) where
      record Frame : Set where
        constructor frame
        field
          site : Nat
          siteBound : site < S.base
          words : Digits
          width : extent site ≡ count words
      open Frame public

      encode : List Frame → Nat
      encode [] = 1
      encode (f ∷ fs) = packFrame (encode fs) (words f) (site f)

      views : List Frame → List (Nat × List Nat)
      views [] = []
      views (f ∷ fs) = (site f , values (words f)) ∷ views fs

      depth : List Frame → Nat
      depth [] = zero
      depth (_ ∷ fs) = suc (depth fs)

      decode : Nat → Nat → Nat × List (Nat × List Nat)
      decode zero rank = rank , []
      decode (suc d) rank with unpackBySite extent rank
      ... | j , (prefix , ws) with decode d prefix
      ...   | root , rest = root , ((j , ws) ∷ rest)

      decodeEncode : (fs : List Frame) →
        decode (depth fs) (encode fs) ≡ (1 , views fs)
      decodeEncode [] = refl
      decodeEncode (f ∷ fs)
        rewrite frameBySiteExact extent (encode fs) (words f) (site f)
          (siteBound f) (width f) | decodeEncode fs = refl

      -- Equal ranks at the same depth retain every original site and
      -- saved word, not just the top frame or projected descriptor.
      sameHistory : (fs gs : List Frame) → depth fs ≡ depth gs →
        encode fs ≡ encode gs → views fs ≡ views gs
      sameHistory fs gs de re =
        cong proj₂ (trans (sym (decodeEncode fs))
          (trans (cong₂ decode de re) (decodeEncode gs)))

-- Generation rank uses the actual native base-3 delimiter 0 and
-- bit trits 1/2. Bits below are in POP order (most significant first);
-- the producer pushes them in reverse. Reuse Radix.popPush, rather
-- than identifying the generation rank with the ordinary frame rank.
-- This structural inverse pays the digit-word layer. Canonical natural
-- to binary expansion and ambient emitted-loop refinement are separate.
module GenerationWord where
  module T = Radix 2
  module B = Radix 1

  data Bit : Set where
    bit0 bit1 : Bit

  bit : Bit → Nat
  bit bit0 = 0
  bit bit1 = 1

  trit : Bit → Nat
  trit b = suc (bit b)

  tritBound : (b : Bit) → trit b < T.base
  tritBound bit0 = s≤s (s≤s z≤n)
  tritBound bit1 = s≤s (s≤s (s≤s z≤n))

  pack : Nat → List Bit → Nat
  pack rank [] = T.push rank zero
  pack rank (b ∷ bs) = T.push (pack rank bs) (trit b)

  restore : Nat → List Bit → Nat
  restore acc [] = acc
  restore acc (b ∷ bs) = restore (B.push acc (bit b)) bs

  -- Trace of the actual pop order, including the final delimiter.
  -- The accumulator update is precisely scale by 2 then add bit.
  data PopTrace : Nat → Nat → Nat → Nat → Set where
    delimiter : ∀ {rank acc rest} →
      T.pop rank ≡ (rest , zero) →
      PopTrace rank acc rest acc
    digit : ∀ {rank rest acc prefix value} (b : Bit) →
      T.pop rank ≡ (rest , trit b) →
      PopTrace rest (B.push acc (bit b)) prefix value →
      PopTrace rank acc prefix value

  exact : (rank acc : Nat) (bs : List Bit) →
    PopTrace (pack rank bs) acc rank (restore acc bs)
  exact rank acc [] = delimiter (T.popPush rank zero (s≤s z≤n))
  exact rank acc (b ∷ bs) =
    digit b (T.popPush (pack rank bs) (trit b) (tritBound b))
      (exact rank (B.push acc (bit b)) bs)

  -- Equal scalar projections cannot identify a bit with a delimiter.
  tritNotDelimiter : (b : Bit) → trit b ≡ zero → ⊥
  tritNotDelimiter bit0 ()
  tritNotDelimiter bit1 ()


  -- A canonical positive binary word has exactly one leading 1.
  -- Its outer constructors are low bits, the native push order.
  data Positive : Set where
    one : Positive
    low : Bit → Positive → Positive

  natural : Positive → Nat
  natural one = 1
  natural (low b p) = B.push (natural p) (bit b)

  bitBound : (b : Bit) → bit b < B.base
  bitBound bit0 = s≤s z≤n
  bitBound bit1 = s≤s (s≤s z≤n)

  positive : (p : Positive) → Σ Nat (λ n → natural p ≡ suc n)
  positive one = zero , refl
  positive (low b p) with positive p
  ... | n , eq rewrite eq with b
  ...   | bit0 = suc (n * 2) , refl
  ...   | bit1 = suc (suc (n * 2)) , refl

  -- Structural push order: pop the low binary digit, append its
  -- nonzero trit, and recurse on the exact remaining positive word.
  appendPositive : Nat → Positive → Nat
  appendPositive rank one = T.push rank 2
  appendPositive rank (low b p) =
    appendPositive (T.push rank (trit b)) p

  lowBinaryPop : (b : Bit) (p : Positive) →
    B.pop (natural (low b p)) ≡ (natural p , bit b)
  lowBinaryPop b p = B.popPush (natural p) (bit b) (bitBound b)

  oneBinaryPop : B.pop (natural one) ≡ (zero , 1)
  oneBinaryPop = B.popPush zero 1 (s≤s (s≤s z≤n))

  -- Invert only the nonzero trits. The final delimiter is handled
  -- independently, so a zero bit never acts as the delimiter.
  data DigitsTrace : Nat → Nat → Nat → Nat → Set where
    done : ∀ {rank acc} → DigitsTrace rank acc rank acc
    more : ∀ {rank rest acc prefix value} (b : Bit) →
      T.pop rank ≡ (rest , trit b) →
      DigitsTrace rest (B.push acc (bit b)) prefix value →
      DigitsTrace rank acc prefix value

  joinDigits : ∀ {r a s b t c} →
    DigitsTrace r a s b → DigitsTrace s b t c → DigitsTrace r a t c
  joinDigits done rest = rest
  joinDigits (more b pop tail) rest = more b pop (joinDigits tail rest)

  positiveDigits : (rank : Nat) (p : Positive) →
    DigitsTrace (appendPositive rank p) zero rank (natural p)
  positiveDigits rank one =
    more bit1 (T.popPush rank 2 (tritBound bit1)) done
  positiveDigits rank (low b p) =
    joinDigits (positiveDigits (T.push rank (trit b)) p)
      (more b (T.popPush rank (trit b) (tritBound b)) done)

  finishDelimiter : ∀ {r a s b t c} →
    DigitsTrace r a s b → PopTrace s b t c → PopTrace r a t c
  finishDelimiter done rest = rest
  finishDelimiter (more b pop tail) rest = digit b pop (finishDelimiter tail rest)

  positiveRoundtrip : (rank : Nat) (p : Positive) →
    PopTrace (appendPositive (T.push rank zero) p) zero rank (natural p)
  positiveRoundtrip rank p =
    finishDelimiter (positiveDigits (T.push rank zero) p)
      (delimiter (T.popPush rank zero (s≤s z≤n)))

  zeroRoundtrip : (rank : Nat) → PopTrace (T.push rank zero) zero rank zero
  zeroRoundtrip rank = delimiter (T.popPush rank zero (s≤s z≤n))


  -- Total canonical normalization: structural increment, then induction
  -- on the original natural. This is a proof constructor, not the
  -- native algorithm or a bound on its physical running time.
  increment : Positive → Positive
  increment one = low bit0 one
  increment (low bit0 p) = low bit1 p
  increment (low bit1 p) = low bit0 (increment p)

  incrementExact : (p : Positive) → natural (increment p) ≡ suc (natural p)
  incrementExact one = refl
  incrementExact (low bit0 p) = refl
  incrementExact (low bit1 p) rewrite incrementExact p = refl

  normalizePositive : Nat → Positive
  normalizePositive zero = one
  normalizePositive (suc n) = increment (normalizePositive n)

  normalizeExact : (n : Nat) → natural (normalizePositive n) ≡ suc n
  normalizeExact zero = refl
  normalizeExact (suc n) rewrite incrementExact (normalizePositive n)
    | normalizeExact n = refl

  packNatural : Nat → Nat → Nat
  packNatural rank zero = T.push rank zero
  packNatural rank (suc n) =
    appendPositive (T.push rank zero) (normalizePositive n)

  naturalRoundtrip : (rank g : Nat) →
    PopTrace (packNatural rank g) zero rank g
  naturalRoundtrip rank zero = zeroRoundtrip rank
  naturalRoundtrip rank (suc n) =
    subst (PopTrace (packNatural rank (suc n)) zero rank)
      (normalizeExact n) (positiveRoundtrip rank (normalizePositive n))

  -- Independent trace of the actual binary push loop, including
  -- positive guard admission and the quotient/remainder equation.
  data PushTrace : Nat → Nat → Nat → Set where
    stopped : ∀ {rank} → PushTrace rank zero rank
    pushed : ∀ {rank g rest result} (b : Bit) →
      (Σ Nat (λ n → g ≡ suc n)) →
      B.pop g ≡ (rest , bit b) →
      PushTrace (T.push rank (trit b)) rest result →
      PushTrace rank g result

  positivePush : (rank : Nat) (p : Positive) →
    PushTrace rank (natural p) (appendPositive rank p)
  positivePush rank one = pushed bit1 (zero , refl) oneBinaryPop stopped
  positivePush rank (low b p) =
    pushed b (positive (low b p)) (lowBinaryPop b p)
      (positivePush (T.push rank (trit b)) p)

  naturalPush : (rank g : Nat) →
    PushTrace (T.push rank zero) g (packNatural rank g)
  naturalPush rank zero = stopped
  naturalPush rank (suc n) =
    subst (λ g → PushTrace (T.push rank zero) g (packNatural rank (suc n)))
      (normalizeExact n) (positivePush (T.push rank zero) (normalizePositive n))
