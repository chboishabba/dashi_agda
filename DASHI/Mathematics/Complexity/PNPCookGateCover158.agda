{-# OPTIONS --safe #-}

module DASHI.Mathematics.Complexity.PNPCookGateCover158 where

-- Original Cook syntax and actual complementary two-row gate ports from
-- check_pnp_canonical_cook_cover_20261210.js. Source-level correspondence;
-- numeric row allocation, finite-wire refinement and machine clock remain
-- separate. Classical truth-table CSP encoding, no priority claim.

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (cong; cong₂; sym; trans)
import DASHI.Mathematics.Complexity.CookLevinCircuitGCTBoundary as Cook

one : Nat
one = suc zero

atZero : Bool → Nat
atZero false = one
atZero true = zero

atOne : Bool → Nat
atOne false = zero
atOne true = one

-- Parent requests input p and contributes row (1-p); child contributes c.
EdgePaid : Bool → Bool → Set
EdgePaid p c =
  (atZero (Cook.notBool p) + atZero c ≡ one) ×
  (atOne (Cook.notBool p) + atOne c ≡ one)

edgeAgrees : ∀ p c → EdgePaid p c → p ≡ c
edgeAgrees false false h = refl
edgeAgrees false true (() , _)
edgeAgrees true false (() , _)
edgeAgrees true true h = refl

edgeComplete : ∀ p → EdgePaid p p
edgeComplete false = refl , refl
edgeComplete true = refl , refl

-- One chosen local table row per original syntax owner. Each occurrence
-- of a variable is connected to the SAME source assignment owner.
data Choice (x : Cook.Assignment) : Cook.BooleanFormula → Bool → Set where
  variable : ∀ i p → EdgePaid p (x i) →
    Choice x (Cook.formulaVar i) p
  constant : ∀ b → Choice x (Cook.constant b) b
  negate : ∀ {f c} p → Choice x f c → EdgePaid p c →
    Choice x (Cook.negate f) (Cook.notBool p)
  conjunction : ∀ {f g a b} p q →
    Choice x f a → Choice x g b → EdgePaid p a → EdgePaid q b →
    Choice x (Cook.conjunction f g) (Cook.andBool p q)
  disjunction : ∀ {f g a b} p q →
    Choice x f a → Choice x g b → EdgePaid p a → EdgePaid q b →
    Choice x (Cook.disjunction f g) (Cook.orBool p q)

choiceSound : ∀ {x f b} → Choice x f b → Cook.evaluate f x ≡ b
choiceSound (variable i p h) = sym (edgeAgrees p _ h)
choiceSound (constant b) = refl
choiceSound (negate p c h) =
  cong Cook.notBool (trans (choiceSound c) (sym (edgeAgrees p _ h)))
choiceSound (conjunction p q a b hp hq) =
  cong₂ Cook.andBool
    (trans (choiceSound a) (sym (edgeAgrees p _ hp)))
    (trans (choiceSound b) (sym (edgeAgrees q _ hq)))
choiceSound (disjunction p q a b hp hq) =
  cong₂ Cook.orBool
    (trans (choiceSound a) (sym (edgeAgrees p _ hp)))
    (trans (choiceSound b) (sym (edgeAgrees q _ hq)))

choiceComplete : ∀ x f → Choice x f (Cook.evaluate f x)
choiceComplete x (Cook.formulaVar i) = variable i (x i) (edgeComplete (x i))
choiceComplete x (Cook.constant b) = constant b
choiceComplete x (Cook.negate f) =
  negate (Cook.evaluate f x) (choiceComplete x f) (edgeComplete (Cook.evaluate f x))
choiceComplete x (Cook.conjunction f g) =
  conjunction (Cook.evaluate f x) (Cook.evaluate g x)
    (choiceComplete x f) (choiceComplete x g)
    (edgeComplete (Cook.evaluate f x)) (edgeComplete (Cook.evaluate g x))
choiceComplete x (Cook.disjunction f g) =
  disjunction (Cook.evaluate f x) (Cook.evaluate g x)
    (choiceComplete x f) (choiceComplete x g)
    (edgeComplete (Cook.evaluate f x)) (edgeComplete (Cook.evaluate g x))

rootSound : ∀ {x f b} → Choice x f b → EdgePaid true b → Cook.Satisfiable f
rootSound {x} c pin = Cook.satisfyingAssignment x
  (trans (choiceSound c) (sym (edgeAgrees true _ pin)))


-- §161: numerical parent/port schedule for the same original syntax.
-- Parent addresses are one-based; nothing is the root pin placeholder.
-- This is the semantic target of the literal edge tape, not its run proof.
module SyntaxEdges161 where
  open import Agda.Builtin.Maybe using (Maybe; nothing; just)
  open import Data.List.Base using (List; []; _∷_; _++_; length)
  import Data.List.Properties as ListP

  nodes : Cook.BooleanFormula → Nat
  nodes (Cook.formulaVar i) = one
  nodes (Cook.constant b) = one
  nodes (Cook.negate f) = suc (nodes f)
  nodes (Cook.conjunction f g) = suc (nodes f + nodes g)
  nodes (Cook.disjunction f g) = suc (nodes f + nodes g)

  Address : Set
  Address = Maybe (Nat × Bool)

  records : Cook.BooleanFormula → Nat → Address → List Address
  records (Cook.formulaVar i) k parent = parent ∷ []
  records (Cook.constant b) k parent = parent ∷ []
  records (Cook.negate f) k parent =
    parent ∷ records f (suc k) (just (k , false))
  records (Cook.conjunction f g) k parent =
    parent ∷ (records f (suc k) (just (k , false)) ++
      records g (suc k + nodes f) (just (k , true)))
  records (Cook.disjunction f g) k parent =
    parent ∷ (records f (suc k) (just (k , false)) ++
      records g (suc k + nodes f) (just (k , true)))

  recordsLength : ∀ f k parent → length (records f k parent) ≡ nodes f
  recordsLength (Cook.formulaVar i) k parent = refl
  recordsLength (Cook.constant b) k parent = refl
  recordsLength (Cook.negate f) k parent =
    cong suc (recordsLength f (suc k) (just (k , false)))
  recordsLength (Cook.conjunction f g) k parent =
    cong suc (trans (ListP.length-++ (records f (suc k) (just (k , false))))
      (cong₂ _+_ (recordsLength f (suc k) (just (k , false)))
        (recordsLength g (suc k + nodes f) (just (k , true)))))
  recordsLength (Cook.disjunction f g) k parent =
    cong suc (trans (ListP.length-++ (records f (suc k) (just (k , false))))
      (cong₂ _+_ (recordsLength f (suc k) (just (k , false)))
        (recordsLength g (suc k + nodes f) (just (k , true)))))

  originalEdges : Cook.BooleanFormula → List Address
  originalEdges f = records f one nothing

  originalEdgesLength : ∀ f → length (originalEdges f) ≡ nodes f
  originalEdgesLength f = recordsLength f one nothing


-- §162 ordered allocation of the original owner rows and paired edge
-- rows. Actual column-incidence transport is a separate literal stage.
module GateSchedule162 where
  open import Data.List.Base using (List; []; _∷_; _++_; length)
  import Data.List.Properties as ListP
  import Data.Nat.Properties as NatP

  data RowKind : Set where
    ownerRow edgeZero edgeOne : RowKind

  owners : Nat → List RowKind
  owners zero = []
  owners (suc n) = ownerRow ∷ owners n

  edgeRows : Nat → List RowKind
  edgeRows zero = []
  edgeRows (suc n) = edgeZero ∷ edgeOne ∷ edgeRows n

  twice : Nat → Nat
  twice zero = zero
  twice (suc n) = suc (suc (twice n))

  ownersLength : ∀ n → length (owners n) ≡ n
  ownersLength zero = refl
  ownersLength (suc n) = cong suc (ownersLength n)

  edgeRowsLength : ∀ n → length (edgeRows n) ≡ twice n
  edgeRowsLength zero = refl
  edgeRowsLength (suc n) = cong (λ k → suc (suc k)) (edgeRowsLength n)

  rowSchedule : Nat → Nat → List RowKind
  rowSchedule g e = owners g ++ edgeRows e

  rowScheduleLength : ∀ g e → length (rowSchedule g e) ≡ g + twice e
  rowScheduleLength g e = trans (ListP.length-++ (owners g))
    (cong₂ _+_ (ownersLength g) (edgeRowsLength e))

  -- Each local truth-table alternative emits its actual value and
  -- requested input values. The §158 complementary incidence lemma
  -- edgeAgrees is unchanged; no extra SAT reduction is introduced.
  record Alternative : Set where
    constructor alt
    field
      out : Bool
      inputs : List Bool

  syntaxTable : Cook.BooleanFormula → List Alternative
  syntaxTable (Cook.formulaVar i) =
    alt false (false ∷ []) ∷ alt true (true ∷ []) ∷ []
  syntaxTable (Cook.constant b) = alt b [] ∷ []
  syntaxTable (Cook.negate f) =
    alt true (false ∷ []) ∷ alt false (true ∷ []) ∷ []
  syntaxTable (Cook.conjunction f g) =
    alt false (false ∷ false ∷ []) ∷
    alt false (false ∷ true ∷ []) ∷
    alt false (true ∷ false ∷ []) ∷
    alt true (true ∷ true ∷ []) ∷ []
  syntaxTable (Cook.disjunction f g) =
    alt false (false ∷ false ∷ []) ∷
    alt true (false ∷ true ∷ []) ∷
    alt true (true ∷ false ∷ []) ∷
    alt true (true ∷ true ∷ []) ∷ []

  sharedTable : List Alternative
  sharedTable = alt false [] ∷ alt true [] ∷ []

  pinTable : List Alternative
  pinTable = alt true (true ∷ []) ∷ []

  syntaxTables : Cook.BooleanFormula → List (List Alternative)
  syntaxTables f@(Cook.formulaVar i) = syntaxTable f ∷ []
  syntaxTables f@(Cook.constant b) = syntaxTable f ∷ []
  syntaxTables f@(Cook.negate g) = syntaxTable f ∷ syntaxTables g
  syntaxTables f@(Cook.conjunction l r) =
    syntaxTable f ∷ (syntaxTables l ++ syntaxTables r)
  syntaxTables f@(Cook.disjunction l r) =
    syntaxTable f ∷ (syntaxTables l ++ syntaxTables r)

  syntaxTablesLength : ∀ f → length (syntaxTables f) ≡ SyntaxEdges161.nodes f
  syntaxTablesLength (Cook.formulaVar i) = refl
  syntaxTablesLength (Cook.constant b) = refl
  syntaxTablesLength (Cook.negate f) = cong suc (syntaxTablesLength f)
  syntaxTablesLength (Cook.conjunction l r) =
    cong suc (trans (ListP.length-++ (syntaxTables l))
      (cong₂ _+_ (syntaxTablesLength l) (syntaxTablesLength r)))
  syntaxTablesLength (Cook.disjunction l r) =
    cong suc (trans (ListP.length-++ (syntaxTables l))
      (cong₂ _+_ (syntaxTablesLength l) (syntaxTablesLength r)))


-- §163 emitted dense columns: one owner bit, followed by one two-bit
-- contribution per original outgoing-ordered edge. Endpoint matching
-- and actual finite-table refinement remain separate proof obligations.
module IncidenceColumn163 where
  open import Data.List.Base using (List; []; _∷_; _++_; length)
  import Data.List.Properties as ListP

  data Role : Set where
    absent : Role
    parent child : Bool → Role

  pair : Role → List Bool
  pair absent = false ∷ false ∷ []
  pair (parent p) = p ∷ Cook.notBool p ∷ []
  pair (child c) = Cook.notBool c ∷ c ∷ []

  pairLength : ∀ r → length (pair r) ≡ suc one
  pairLength absent = refl
  pairLength (parent p) = refl
  pairLength (child c) = refl

  edgeBits : List Role → List Bool
  edgeBits [] = []
  edgeBits (r ∷ rs) = pair r ++ edgeBits rs

  edgeBitsLength : ∀ rs →
    length (edgeBits rs) ≡ GateSchedule162.twice (length rs)
  edgeBitsLength [] = refl
  edgeBitsLength (r ∷ rs) =
    trans (ListP.length-++ (pair r))
      (cong₂ _+_ (pairLength r) (edgeBitsLength rs))

  column : List Bool → List Role → List Bool
  column own rs = own ++ edgeBits rs

  columnLength : ∀ own rs →
    length (column own rs) ≡ length own + GateSchedule162.twice (length rs)
  columnLength own rs = trans (ListP.length-++ own)
    (cong (λ k → length own + k) (edgeBitsLength rs))

  -- Connect actual bit pairs to the existing original exact-one edge.
  pairedPaid : Bool → Bool → Set
  pairedPaid p c =
    (atOne p + atZero c ≡ one) ×
    (atZero p + atOne c ≡ one)

  pairedAgrees : ∀ p c → pairedPaid p c → p ≡ c
  pairedAgrees false false h = refl
  pairedAgrees false true (() , _)
  pairedAgrees true false (() , _)
  pairedAgrees true true h = refl

  pairedComplete : ∀ p → pairedPaid p p
  pairedComplete false = refl , refl
  pairedComplete true = refl , refl


-- §164: dense global coverage bank for the actual exclusive gate owners.
-- All original row bits survive until the final owner, when each row must
-- be paid exactly once. The four transition flags are the existing
-- §155 ternary digit encoding: 0=reject, 1=write zero, 2=write one.
module DenseBank164 where
  open import Data.Maybe.Base using (Maybe; nothing; just)
  open import Data.Product using (proj₁)
  open import Data.List.Base using (List; []; _∷_)
  import Data.Nat.Properties as NatP

  step : Bool → Bool → Bool → Maybe Bool
  step false false false = just false
  step false false true = just true
  step false true false = just true
  step false true true = nothing
  step true false false = nothing
  step true false true = just false
  step true true false = just false
  step true true true = nothing

  digit : Maybe Bool → Nat
  digit nothing = zero
  digit (just false) = one
  digit (just true) = suc one

  triple : Nat → Nat
  triple n = n + (n + n)

  flag : Bool → Bool → Nat
  flag final bit = digit (step final false bit) +
    triple (digit (step final true bit))

  nonfinalZero : flag false false ≡ 7
  nonfinalZero = refl
  nonfinalOne : flag false true ≡ 2
  nonfinalOne = refl
  finalZero : flag true false ≡ 3
  finalZero = refl
  finalOne : flag true true ≡ 1
  finalOne = refl

  carrySound : ∀ old bit out → step false old bit ≡ just out →
    atOne old + atOne bit ≡ atOne out
  carrySound false false false h = refl
  carrySound false false true ()
  carrySound false true false ()
  carrySound false true true h = refl
  carrySound true false false ()
  carrySound true false true h = refl
  carrySound true true false ()
  carrySound true true true ()

  finalSound : ∀ old bit out → step true old bit ≡ just out →
    (atOne old + atOne bit ≡ one) × (out ≡ false)
  finalSound false false false ()
  finalSound false false true ()
  finalSound false true false h = refl , refl
  finalSound false true true ()
  finalSound true false false h = refl , refl
  finalSound true false true ()
  finalSound true true false ()
  finalSound true true true ()

  count : List Bool → Nat
  count [] = zero
  count (b ∷ bs) = atOne b + count bs

  carry : Bool → List Bool → Maybe Bool
  carry old [] = just old
  carry old (b ∷ bs) with step false old b
  ... | nothing = nothing
  ... | just next = carry next bs

  carryCount : ∀ old bs out → carry old bs ≡ just out →
    atOne old + count bs ≡ atOne out
  carryCount false [] false h = refl
  carryCount false [] true ()
  carryCount true [] false ()
  carryCount true [] true h = refl
  carryCount old (b ∷ bs) out h with step false old b in eq
  ... | nothing with h
  ...   | ()
  carryCount old (b ∷ bs) out h | just next =
    trans (sym (NatP.+-assoc (atOne old) (atOne b) (count bs)))
      (trans (cong (λ k → k + count bs) (carrySound old b next eq))
        (carryCount next bs out h))

  -- Exact per-row terminal payment for an arbitrary chosen owner prefix,
  -- not merely for a finite test. The machine-run refinement is separate.
  rowPaid : ∀ bs old lastBit out →
    carry false bs ≡ just old → step true old lastBit ≡ just out →
    count bs + atOne lastBit ≡ one
  rowPaid bs old lastBit out h k =
    trans (cong (λ n → n + atOne lastBit) (carryCount false bs old h))
      (proj₁ (finalSound old lastBit out k))


  -- Converse of rowPaid, for the SAME emitted four flags.  A bank
  -- with a total payment zero or one has no rejecting prefix.
  carryComplete : ∀ old bs out →
    atOne old + count bs ≡ atOne out →
    carry old bs ≡ just out
  carryComplete false [] false h = refl
  carryComplete false [] true ()
  carryComplete true [] false ()
  carryComplete true [] true h = refl
  carryComplete false (false ∷ bs) out h =
    carryComplete false bs out h
  carryComplete false (true ∷ bs) out h =
    carryComplete true bs out h
  carryComplete true (false ∷ bs) out h =
    carryComplete true bs out h
  carryComplete true (true ∷ bs) false ()
  carryComplete true (true ∷ bs) true ()

  rowPaidComplete : ∀ bs lastBit →
    count bs + atOne lastBit ≡ one →
    (carry false bs ≡ just (Cook.notBool lastBit)) ×
    (step true (Cook.notBool lastBit) lastBit ≡ just false)
  rowPaidComplete bs false h =
    carryComplete false bs true
      (trans (sym (NatP.+-identityʳ (count bs))) h) , refl
  rowPaidComplete bs true h =
    carryComplete false bs false
      (NatP.suc-injective (trans (NatP.+-comm one (count bs)) h)) , refl


  -- The existing final root pin is an original constraint, not
  -- advice. Rejecting false-root alternatives at their first trial
  -- preserves every complete original owner sequence and its IDs.
  rootMustTrue : ∀ b → EdgePaid true b → b ≡ true
  rootMustTrue b h = sym (edgeAgrees true b h)

  rootGuardStep : Bool → Bool → Bool → Bool → Maybe Bool
  rootGuardStep false final old bit = nothing
  rootGuardStep true final old bit = step final old bit

  rootGuardPreserves : ∀ b final old bit → EdgePaid true b →
    rootGuardStep b final old bit ≡ step final old bit
  rootGuardPreserves b final old bit h rewrite rootMustTrue b h = refl

  falseRootFlag : digit (rootGuardStep false false false false) +
    triple (digit (rootGuardStep false false true false)) ≡ zero
  falseRootFlag = refl


-- Original signed occurrence monotonicity, with exactly certified
-- complementary sibling subtrees treated as semantically constant.
module SignedPins164 where
  data LeB : Bool → Bool → Set where
    bottom : ∀ b → LeB false b
    top : LeB true true

  reflB : ∀ b → LeB b b
  reflB false = bottom false
  reflB true = top

  antiNot : ∀ {a b} → LeB a b → LeB (Cook.notBool b) (Cook.notBool a)
  antiNot (bottom false) = top
  antiNot (bottom true) = bottom true
  antiNot top = bottom false

  monoAnd : ∀ {a b c d} → LeB a b → LeB c d →
    LeB (Cook.andBool a c) (Cook.andBool b d)
  monoAnd (bottom b) h = bottom _
  monoAnd top h = h

  monoOr : ∀ {a b c d} → LeB a b → LeB c d →
    LeB (Cook.orBool a c) (Cook.orBool b d)
  monoOr (bottom false) h = h
  monoOr (bottom true) h = toTop _
    where
      toTop : ∀ b → LeB b true
      toTop false = bottom true
      toTop true = top
  monoOr top h = top

  Signed : Bool → Bool → Bool → Set
  Signed true a b = LeB a b
  Signed false a b = LeB b a

  signedRefl : ∀ s b → Signed s b b
  signedRefl false b = reflB b
  signedRefl true b = reflB b

  signedNot : ∀ s {a b} → Signed (Cook.notBool s) a b →
    Signed s (Cook.notBool a) (Cook.notBool b)
  signedNot false h = antiNot h
  signedNot true h = antiNot h

  signedAnd : ∀ s {a b c d} → Signed s a b → Signed s c d →
    Signed s (Cook.andBool a c) (Cook.andBool b d)
  signedAnd false h k = monoAnd h k
  signedAnd true h k = monoAnd h k

  signedOr : ∀ s {a b c d} → Signed s a b → Signed s c d →
    Signed s (Cook.orBool a c) (Cook.orBool b d)
  signedOr false h k = monoOr h k
  signedOr true h k = monoOr h k

  andOpp : ∀ b → Cook.andBool b (Cook.notBool b) ≡ false
  andOpp false = refl
  andOpp true = refl

  oppAnd : ∀ b → Cook.andBool (Cook.notBool b) b ≡ false
  oppAnd false = refl
  oppAnd true = refl

  orOpp : ∀ b → Cook.orBool b (Cook.notBool b) ≡ true
  orOpp false = refl
  orOpp true = refl

  oppOr : ∀ b → Cook.orBool (Cook.notBool b) b ≡ true
  oppOr false = refl
  oppOr true = refl

  -- The constructors consume original syntax; a cancellation may
  -- ignore exactly the two occurrences in the matched original pair.
  data Compatible (x y : Cook.Assignment) (s : Bool) :
      Cook.BooleanFormula → Set where
    var : ∀ i → Signed s (x i) (y i) → Compatible x y s (Cook.formulaVar i)
    con : ∀ b → Compatible x y s (Cook.constant b)
    neg : ∀ {f} → Compatible x y (Cook.notBool s) f →
      Compatible x y s (Cook.negate f)
    and : ∀ {f g} → Compatible x y s f → Compatible x y s g →
      Compatible x y s (Cook.conjunction f g)
    or : ∀ {f g} → Compatible x y s f → Compatible x y s g →
      Compatible x y s (Cook.disjunction f g)
    constantCut : ∀ {f} b → (∀ a → Cook.evaluate f a ≡ b) →
      Compatible x y s f
    cancelAndL : ∀ i → Compatible x y s
      (Cook.conjunction (Cook.formulaVar i) (Cook.negate (Cook.formulaVar i)))
    cancelAndR : ∀ i → Compatible x y s
      (Cook.conjunction (Cook.negate (Cook.formulaVar i)) (Cook.formulaVar i))
    cancelOrL : ∀ i → Compatible x y s
      (Cook.disjunction (Cook.formulaVar i) (Cook.negate (Cook.formulaVar i)))
    cancelOrR : ∀ i → Compatible x y s
      (Cook.disjunction (Cook.negate (Cook.formulaVar i)) (Cook.formulaVar i))

  monotone : ∀ {x y s f} → Compatible x y s f →
    Signed s (Cook.evaluate f x) (Cook.evaluate f y)
  monotone (var i h) = h
  monotone {s = s} (con b) = signedRefl s b
  monotone {s = s} (neg h) = signedNot s (monotone h)
  monotone {s = s} (and h k) = signedAnd s (monotone h) (monotone k)
  monotone {s = s} (or h k) = signedOr s (monotone h) (monotone k)
  monotone {x = x} {y = y} {s = s} (constantCut b h)
    rewrite h x | h y = signedRefl s b
  monotone {x = x} {y = y} {s = s} (cancelAndL i)
    rewrite andOpp (x i) | andOpp (y i) = signedRefl s false
  monotone {x = x} {y = y} {s = s} (cancelAndR i)
    rewrite oppAnd (x i) | oppAnd (y i) = signedRefl s false
  monotone {x = x} {y = y} {s = s} (cancelOrL i)
    rewrite orOpp (x i) | orOpp (y i) = signedRefl s true
  monotone {x = x} {y = y} {s = s} (cancelOrR i)
    rewrite oppOr (x i) | oppOr (y i) = signedRefl s true

  trueUp : ∀ {a b} → LeB a b → a ≡ true → b ≡ true
  trueUp (bottom b) ()
  trueUp top h = refl

  pinWitness : ∀ {x y f} → Compatible x y true f →
    Cook.evaluate f x ≡ true → Choice y f true
  pinWitness {y = y} {f = f} h p =
    substChoice (trueUp (monotone h) p) (choiceComplete y f)
    where
      substChoice : ∀ {a b} → a ≡ b → Choice y f a → Choice y f b
      substChoice refl c = c


  -- Every coherent original complementary pair has unequal inputs.
  -- The incompatible rows 00 and 11 are never used by choiceComplete.
  pairInputsDiffer : ∀ b → b ≡ Cook.notBool b → LeB true false
  pairInputsDiffer false ()
  pairInputsDiffer true ()


  -- Neutral-right wrappers preserve the original value (and therefore
  -- the complementary pair's original edge payments), not just SAT.
  neutralRight : Bool → Cook.BooleanFormula → Cook.BooleanFormula
  neutralRight false f = Cook.conjunction f (Cook.constant true)
  neutralRight true f = Cook.disjunction f (Cook.constant false)

  neutralValue : ∀ k f a →
    Cook.evaluate (neutralRight k f) a ≡ Cook.evaluate f a
  neutralValue false f a with Cook.evaluate f a
  ... | false = refl
  ... | true = refl
  neutralValue true f a with Cook.evaluate f a
  ... | false = refl
  ... | true = refl

  maskedAndL : ∀ k i a → Cook.evaluate
    (Cook.conjunction (Cook.formulaVar i)
      (neutralRight k (Cook.negate (Cook.formulaVar i)))) a ≡ false
  maskedAndL k i a rewrite neutralValue k (Cook.negate (Cook.formulaVar i)) a =
    andOpp (a i)

  maskedAndR : ∀ k i a → Cook.evaluate
    (Cook.conjunction (Cook.negate (Cook.formulaVar i))
      (neutralRight k (Cook.formulaVar i))) a ≡ false
  maskedAndR k i a rewrite neutralValue k (Cook.formulaVar i) a =
    oppAnd (a i)

  maskedOrL : ∀ k i a → Cook.evaluate
    (Cook.disjunction (Cook.formulaVar i)
      (neutralRight k (Cook.negate (Cook.formulaVar i)))) a ≡ true
  maskedOrL k i a rewrite neutralValue k (Cook.negate (Cook.formulaVar i)) a =
    orOpp (a i)

  maskedOrR : ∀ k i a → Cook.evaluate
    (Cook.disjunction (Cook.negate (Cook.formulaVar i))
      (neutralRight k (Cook.formulaVar i))) a ≡ true
  maskedOrR k i a rewrite neutralValue k (Cook.formulaVar i) a =
    oppOr (a i)
