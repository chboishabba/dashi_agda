module DASHI.Mathematics.Complexity.PNPHyperfabricConsumerExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)
import DASHI.Core.BidiResidualApproximationExact as Bidi
import DASHI.Reasoning.HistoryTimeIndexedConsumerFibreExact as HT
import DASHI.Core.GovernedIndexedResidualCubeExact as Q
import DASHI.Foundations.RecursiveRadixHypervoxel as CubeAddress
import DASHI.Core.TwinPickoverHypervoxelAdmissibleJoinExact as AdmissibleJoin

-- Specialization of the EXISTING history/time hyperfabric. No new residual
-- carrier, resolution or independent abstract proof architecture.
module Actual (X Time Key Decision Version : Set)
  (key : Time → X → Key)
  (consumer : Time → X → Decision)
  (version : Time → Version) where

  surface : HT.HistoryTimeConsumerFibreSurface
  surface = HT.historyTimeConsumerFibreSurface
    X Time X Decision Version
    (λ x t y → key t y ≡ key t x)
    (λ x t → consumer t)
    (λ x t → version t)
    "original same-key fibre" "actual consumer at epoch" "consumer version"

  -- The anchor is the history coordinate, the epoch is the time coordinate.
  preserves : (t : Time) → Set
  preserves t = ∀ x y → key t x ≡ key t y → consumer t x ≡ consumer t y

  closesAll : (t : Time) → Set
  closesAll t = ∀ x → HT.ConsumerClosedAt surface x t

  preservesToClosure : ∀ t → preserves t → closesAll t
  preservesToClosure t h x y z hy hz = h y z (trans hy (sym hz))

  closureToPreserves : ∀ t → closesAll t → preserves t
  closureToPreserves t h x y eq = h x x y refl (sym eq)

  obstruction : ∀ t x y → key t x ≡ key t y →
    (consumer t x ≡ consumer t y → ⊥) →
    HT.ConsumerClosedAt surface x t → ⊥
  obstruction t x y eq ne closed = ne (closed x y refl (sym eq))

  -- Same surface at each existing five-index cube coordinate. Cross-index
  -- consumer revision or commuting faces still require their own receipts.
  indexedClosure : ∀ {Depth Frob : Set} →
    Q.Index X Time Depth Frob Version → Set
  indexedClosure k = HT.ConsumerClosedAt surface (Q.Index.history k) (Q.Index.time k)

  indexedVersionAligned : ∀ {Depth Frob : Set} →
    Q.Index X Time Depth Frob Version → Set
  indexedVersionAligned k = Q.Index.version k ≡ version (Q.Index.time k)


-- §131: literal incidence specialization of the existing typed Hyperfabric.
-- Scope vertices own local assignments; original variable edges own shared bits.
-- No functional extensionality or proof irrelevance is assumed.
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.Reasoning.TypedHyperfabricConsumerReductionBridgeExact as SR

module Incidence (Scope Var : Set)
  (Inc : Scope → Var → Set)
  (Accept : (s : Scope) → ((v : Var) → Inc s v → Bool) → Set)
  (respect : (s : Scope) →
    (a b : (v : Var) → Inc s v → Bool) →
    (∀ v i → a v i ≡ b v i) → Accept s a → Accept s b) where

  record Local (s : Scope) : Set where
    field
      localValue : (v : Var) → Inc s v → Bool
      localOK : Accept s localValue
  open Local

  fabric : H.TypedHyperfabric Scope Var
  fabric = record
    { vertexStalk = Local
    ; edgeStalk = λ _ → Bool
    ; incidence = Inc
    ; restrict = λ {vertex} {edge} i a → localValue a edge i
    ; edgeProvenance = λ _ → "original Boolean incidence coordinate" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "source signed conservation / crossing Hyperfabric"
    }

  Feasible : (Var → Bool) → Set
  Feasible x = ∀ s → Accept s (λ v _ → x v)

  realize : (x : Var → Bool) → Feasible x → H.GlobalSection fabric
  realize x ok = record
    { vertexValue = λ s → record
        { localValue = λ v _ → x v
        ; localOK = ok s
        }
    ; edgeValue = x
    ; compatible = λ _ → refl
    ; sectionReceipt = "original assignment; local acceptance and shared bits"
    }

  reopen : H.GlobalSection fabric → Var → Bool
  reopen sec = H.edgeValue sec

  reopenOK : (sec : H.GlobalSection fabric) → Feasible (reopen sec)
  reopenOK sec s =
    respect s (localValue (H.vertexValue sec s))
      (λ v _ → reopen sec v)
      (λ v i → H.compatible sec i)
      (localOK (H.vertexValue sec s))

  reopenRealize : (x : Var → Bool) (ok : Feasible x) (v : Var) →
    reopen (realize x ok) v ≡ x v
  reopenRealize x ok v = refl

  realizeReopenLocal : (sec : H.GlobalSection fabric)
    (s : Scope) (v : Var) (i : Inc s v) →
    localValue (H.vertexValue (realize (reopen sec) (reopenOK sec)) s) v i
    ≡ localValue (H.vertexValue sec s) v i
  realizeReopenLocal sec s v i = sym (H.compatible sec i)

  selected : SR.SelectedSectionCarrier fabric
  selected = SR.selected-section-carrier
    (Σ (Var → Bool) Feasible)
    (λ code → realize (proj₁ code) (proj₂ code))
    "Set-sized feasible original assignment"

-- Concrete signed occurrence predicate. Repeated occurrences are retained.
-- Normalization and exact-one recognition are separate source proofs.
data ScopeRule : Set where
  exactlyOne atLeastOne : ScopeRule

signedTruthCount : Bool → Bool → Nat
signedTruthCount true true = 1
signedTruthCount true false = 0
signedTruthCount false true = 0
signedTruthCount false false = 1

ruleOK : ScopeRule → Nat → Set
ruleOK exactlyOne n = n ≡ 1
ruleOK atLeastOne n = 1 ≤ n

module SignedSource (Scope Var : Set) (Inc : Scope → Var → Set)
  (rule : Scope → ScopeRule)
  (occurrences : (s : Scope) → List ((Σ Var (Inc s)) × Bool)) where

  count : ∀ {s} → ((v : Var) → Inc s v → Bool) →
    List ((Σ Var (Inc s)) × Bool) → Nat
  count a [] = 0
  count a (((v , i) , sign) ∷ xs) =
    signedTruthCount sign (a v i) + count a xs

  countCong : ∀ {s} (a b : (v : Var) → Inc s v → Bool) →
    (∀ v i → a v i ≡ b v i) →
    (xs : List ((Σ Var (Inc s)) × Bool)) →
    count a xs ≡ count b xs
  countCong a b eq [] = refl
  countCong a b eq (((v , i) , sign) ∷ xs) =
    cong₂ _+_ (cong (signedTruthCount sign) (eq v i))
      (countCong a b eq xs)

  accept : (s : Scope) → ((v : Var) → Inc s v → Bool) → Set
  accept s a = ruleOK (rule s) (count a (occurrences s))

  respect : (s : Scope) (a b : (v : Var) → Inc s v → Bool) →
    (∀ v i → a v i ≡ b v i) → accept s a → accept s b
  respect s a b eq =
    subst (ruleOK (rule s)) (countCong a b eq (occurrences s))

  module Fabric = Incidence Scope Var Inc accept respect


-- §132: exact cofactor join/reopen on the existing section consumer.
-- The retained interface is shared by every active factor. The untouched
-- factors are independent of the eliminated Bool, not of the interface.
import DASHI.Crypto.ConstraintCouplingSearchExact as Coupling

module Bucket (Port Rest : Set)
  (Active : Bool → Port → Set)
  (Untouched : Port → Rest → Set) where

  Original : Port → Rest → Set
  Original p r = Σ Bool (λ b → Active b p × Untouched p r)

  Contracted : Port → Rest → Set
  Contracted p r = (Active false p ⊎ Active true p) × Untouched p r

  contract : ∀ {p r} → Original p r → Contracted p r
  contract (false , (a , t)) = inj₁ a , t
  contract (true , (a , t)) = inj₂ a , t

  reopenBucket : ∀ {p r} → Contracted p r → Original p r
  reopenBucket (inj₁ a , t) = false , (a , t)
  reopenBucket (inj₂ a , t) = true , (a , t)

  reopenContract : ∀ {p r} (x : Original p r) →
    reopenBucket (contract x) ≡ x
  reopenContract (false , (a , t)) = refl
  reopenContract (true , (a , t)) = refl

  contractReopen : ∀ {p r} (x : Contracted p r) →
    contract (reopenBucket x) ≡ x
  contractReopen (inj₁ a , t) = refl
  contractReopen (inj₂ a , t) = refl

-- Boolean table entry and selected existential witness. The choice is
-- deterministic (false before true); it need not recover a previous
-- arbitrary hidden choice if both cofactors hold.
joinBit : Bool → Bool → Bool
joinBit false b = b
joinBit true b = true

module BooleanBucket (Port : Set) (a : Bool → Port → Bool) where

  contractedBit : Port → Bool
  contractedBit p = joinBit (a false p) (a true p)

  selectBit : (p : Port) → contractedBit p ≡ true →
    Σ Bool (λ b → a b p ≡ true)
  selectBit p h with a false p in eq
  ... | false = true , h
  ... | true = false , eq

  soundBit : (p : Port) (b : Bool) → a b p ≡ true →
    contractedBit p ≡ true
  soundBit p false h rewrite h = refl
  soundBit p true h rewrite h with a false p
  ... | false = refl
  ... | true = refl

-- Preserve the actual existing bounded-width accounting owner. This
-- identity does not assert that arbitrary source graphs have small bags.
sectionBagWork : Coupling.BoundedWidthDPCertificate → Nat
sectionBagWork = Coupling.boundedWidthDPBound

sectionBagWorkExact : (c : Coupling.BoundedWidthDPCertificate) →
  sectionBagWork c ≡
    Coupling.bagCount c * Coupling.statesPerBag c *
      (Coupling.transitionWorkPerState c + Coupling.reconciliationWorkPerState c)
sectionBagWorkExact = Coupling.boundedWidthWorkIsBagStateProduct


-- §133: fixed-cut suffix language is an actual declared consumer.
-- At a cut, actions replace the complete remaining suffix. The prefix
-- code must preserve every such observation, not just existential SAT.
import DASHI.Core.ConsumerRelativeReductionKernelExact as CR
import DASHI.Core.ConsumerRelativeReductionCanonicalBridgeExact as CB

module SuffixConsumer (Prefix Suffix Code : Set)
  (encodePrefix : Prefix → Code)
  (accept : Prefix → Suffix → Bool)
  (reducedAccept : Code → Suffix → Bool)
  (factor : ∀ s r → accept s r ≡ reducedAccept (encodePrefix s) r) where

  rom : CR.ConsumerRelativeReduction (Prefix × Suffix) Suffix Bool
  rom = CR.consumerRelativeReduction
    (Code × Suffix)
    (λ x → encodePrefix (proj₁ x) , proj₂ x)
    (λ r x → proj₁ x , r)
    (λ r x → proj₁ x , r)
    (λ x → accept (proj₁ x) (proj₂ x))
    (λ x → reducedAccept (proj₁ x) (proj₂ x))
    (λ r x → refl)
    (λ x → factor (proj₁ x) (proj₂ x))

  -- Arbitrary fine prefix identity is not recovered from the class alone.
  -- This is exact reopening with the full prefix as retained residual,
  -- distinct from selecting one acceptable new suffix.
  exactPrefixReopening : CR.ExactResidualReopening rom
  exactPrefixReopening = CR.exactResidualReopening
    Prefix proj₁
    (λ code s → s , proj₂ code)
    (λ { (s , r) → refl })

  sameLanguage : Prefix → Prefix → Set
  sameLanguage s t = ∀ r → accept s r ≡ accept t r

  codeSound : ∀ s t → encodePrefix s ≡ encodePrefix t → sameLanguage s t
  codeSound s t eq r =
    trans (factor s r)
      (trans (cong (λ c → reducedAccept c r) eq) (sym (factor t r)))

  codeExact :
    (complete : ∀ s t → sameLanguage s t → encodePrefix s ≡ encodePrefix t) →
    ∀ s t → (encodePrefix s ≡ encodePrefix t → sameLanguage s t) ×
             (sameLanguage s t → encodePrefix s ≡ encodePrefix t)
  codeExact complete s t = codeSound s t , complete s t

-- Exact recursive language criterion: ordered cofactor pair, not
-- unordered support or a single existential bit.
module CofactorLanguage (R : Set) (f g : Bool → R → Bool) where

  Whole : Set
  Whole = ∀ b r → f b r ≡ g b r

  Pair : Set
  Pair = (∀ r → f false r ≡ g false r) ×
         (∀ r → f true r ≡ g true r)

  split : Whole → Pair
  split h = h false , h true

  join : Pair → Whole
  join h false r = proj₁ h r
  join h true r = proj₂ h r

  joinSplitPointwise : (h : Whole) (b : Bool) (r : R) →
    join (split h) b r ≡ h b r
  joinSplitPointwise h false r = refl
  joinSplitPointwise h true r = refl

-- Unit conditioning is language-preserving only if the unit itself
-- remains in the residual consumer. Do not erase the forced bit.
module RetainedUnit (R : Set) (b : Bool) (F : Bool → R → Set) where

  condition : ∀ {x r} → x ≡ b × F x r → x ≡ b × F b r
  condition (eq , h) = eq , subst (λ v → F v _) eq h

  reopenUnit : ∀ {x r} → x ≡ b × F b r → x ≡ b × F x r
  reopenUnit (eq , h) = eq , subst (λ v → F v _) (sym eq) h


-- §134: support shrink and exact discriminators on the actual suffix
-- consumer. No assumption that arbitrary syntactic residuals merge.
import DASHI.Core.ConsumerIndexedResidualRefinementExact as IR

module PostingClosure (Var : Set)
  (S : Var → Set)
  (F : (Var → Bool) → Bool)
  (depends : ∀ x y → (∀ v → S v → x v ≡ y v) → F x ≡ F y)
  (write : (Var → Bool) → Var → Bool → Var → Bool)
  (written : ∀ x v b → write x v b v ≡ b)
  (untouched : ∀ x v b w → (w ≡ v → ⊥) → write x v b w ≡ x w) where

  -- If a coordinate has no posting, it cannot affect this factor.
  noPosting : ∀ x v b → (S v → ⊥) → F (write x v b) ≡ F x
  noPosting x v b absent =
    depends (write x v b) x
      (λ w sw → untouched x v b w (λ eq → absent (subst S eq sw)))

  -- Cofactor dependencies are contained in the original support.
  -- The caller supplies decidable coordinate equality for the split.
  cofactorShrink : ∀ v b x y →
    (∀ w → S w → (w ≡ v → ⊥) → x w ≡ y w) →
    (∀ w → (w ≡ v) ⊎ (w ≡ v → ⊥)) →
    F (write x v b) ≡ F (write y v b)
  cofactorShrink v b x y agree dec =
    depends (write x v b) (write y v b) local
    where
    local : ∀ w → S w → write x v b w ≡ write y v b w
    local w sw with dec w
    ... | inj₁ refl = trans (written x v b) (sym (written y v b))
    ... | inj₂ ne =
      trans (untouched x v b w ne)
        (trans (agree w sw ne) (sym (untouched y v b w ne)))

-- A signed parity path is composition of Bool translations. The star
-- representation is justified by this local transport, plus graph
-- traversal and consistency checks in the executable receiver.
parityShift : Bool → Bool → Bool
parityShift false b = b
parityShift true false = true
parityShift true true = false

parityCompose : ∀ p q b →
  parityShift p (parityShift q b) ≡ parityShift (parityShift p q) b
parityCompose false q b = refl
parityCompose true false b = refl
parityCompose true true false = refl
parityCompose true true true = refl

parityStarEdge : ∀ p q b →
  parityShift (parityShift p q) (parityShift p b) ≡ parityShift q b
parityStarEdge false q b = refl
parityStarEdge true false false = refl
parityStarEdge true false true = refl
parityStarEdge true true b = refl

module SuffixDiscriminator (Prefix Suffix Surface : Set)
  (coarse : Prefix → Surface) (accept : Prefix → Suffix → Bool) where

  actualCollision : ∀ s t r → coarse s ≡ coarse t →
    (accept s r ≡ accept t r → ⊥) →
    IR.ConsumerRelevantCollision coarse (λ x → accept x r)
  actualCollision s t r eq ne =
    IR.consumer-relevant-collision s t eq ne

  cannotMerge : ∀ {Code : Set} (encode : Prefix → Code) →
    (∀ s t → encode s ≡ encode t → ∀ r → accept s r ≡ accept t r) →
    ∀ s t r → (accept s r ≡ accept t r → ⊥) →
    encode s ≡ encode t → ⊥
  cannotMerge encode sound s t r ne eq = ne (sound s t eq r)


-- §135: retain the actual source obstruction rather than a dead cut ID.
-- A selected core is impossible under the original valid assignment
-- consumer, independently of any variable order or residual encoding.
module SelectedCore (Var Assignment : Set)
  (Valid : Assignment → Set)
  (Selected : Assignment → Var → Set) where

  Contains : (Var → Set) → Assignment → Set
  Contains C x = ∀ v → C v → Selected x v

  Dead : (Var → Set) → Set
  Dead C = ∀ x → Valid x → Contains C x → ⊥

  transportDead : ∀ {C P : Var → Set} →
    Dead C → (∀ v → C v → P v) → Dead P
  transportDead dead includes x ok p =
    dead x ok (λ v c → p v (includes v c))

  Extend : (Var → Set) → Var → Var → Set
  Extend C t v = C v ⊎ (v ≡ t)

  extendContains : ∀ {C : Var → Set} {x t} →
    Contains C x → Selected x t → Contains (Extend C t) x
  extendContains p hit v (inj₁ c) = p v c
  extendContains p hit v (inj₂ refl) = hit

  -- All original row alternatives, not only the surviving candidates,
  -- must be represented. A source row supplies an actual selected t.
  rowExhaust : ∀ {C Row : Var → Set} →
    (∀ x → Valid x → Σ Var (λ t → Row t × Selected x t)) →
    (∀ t → Row t → Dead (Extend C t)) →
    Dead C
  rowExhaust choose reject x ok p with choose x ok
  ... | t , (member , hit) =
    reject t member x ok (extendContains p hit)

  blockedAlternative : ∀ {C : Var → Set} (u t : Var) →
    C u →
    (∀ x → Valid x → Selected x u → Selected x t → ⊥) →
    Dead (Extend C t)
  blockedAlternative u t inCore conflict x ok p =
    conflict x ok (p u (inj₁ inCore)) (p t (inj₂ refl))

  -- A child proof independent of the newly selected t can be returned
  -- directly to the ancestor that already contains its core.
  ancestorBackjump : ∀ {C P : Var → Set} →
    Dead C → (∀ v → C v → P v) → Dead P
  ancestorBackjump = transportDead

  -- This is the suffix-consumer zero-language transport. Prefix
  -- realization is required; merely sharing a coarse code is not enough.
  module Residual (Prefix Suffix : Set)
    (realize : Prefix → Suffix → Assignment)
    (accept : Prefix → Suffix → Set)
    (sound : ∀ s r → accept s r → Valid (realize s r)) where

    zeroLanguage : ∀ {C : Var → Set} (s : Prefix) →
      Dead C →
      (∀ r → Contains C (realize s r)) →
      ∀ r → accept s r → ⊥
    zeroLanguage s dead retained r ok =
      dead (realize s r) (sound s r ok) (retained r)

    -- Add the globally entailed obstruction to the actual consumer
    -- before quotienting, without relying on a representative prefix.
    retainsClause : ∀ {C : Var → Set} s r →
      Dead C → accept s r →
      accept s r × (Contains C (realize s r) → ⊥)
    retainsClause s r dead ok =
      ok , dead (realize s r) (sound s r ok)

    forgetClause : ∀ {C : Var → Set} s r →
      accept s r × (Contains C (realize s r) → ⊥) →
      accept s r
    forgetClause s r = proj₁

    -- The representative need not be an injective encoding of all
    -- prefixes. Its language must be pointwise equal to the others.
    deadRepresentative : ∀ s t →
      (∀ r → accept t r → accept s r) →
      (∀ r → accept s r → ⊥) →
      ∀ r → accept t r → ⊥
    deadRepresentative s t same dead r ok = dead r (same r ok)


-- §136: signed original-coordinate obstructions and generation-bound
-- extension lookup. These specialize the §135 owner, not a new quotient.
module SignedCutObstruction (Var Assignment : Set)
  (Valid : Assignment → Set) (value : Assignment → Var → Bool) where

  Literal : Set
  Literal = Var × Bool

  Holds : Assignment → Literal → Set
  Holds x l = value x (proj₁ l) ≡ proj₂ l

  module Core = SelectedCore Literal Assignment Valid Holds

  trueNotFalse : true ≡ false → ⊥
  trueNotFalse ()

  blockedRejected : ∀ {C : Literal → Set} t →
    C (t , false) → Core.Dead (Core.Extend C (t , true))
  blockedRejected t rejected x ok p =
    trueNotFalse (trans (sym (p (t , true) (inj₂ refl)))
      (p (t , false) (inj₁ rejected)))

  module Residual (Prefix Suffix : Set)
    (realize : Prefix → Suffix → Assignment)
    (accept : Prefix → Suffix → Set)
    (sound : ∀ s r → accept s r → Valid (realize s r)) where

    -- Retained units need only hold on accepting continuations.
    zeroWithUnits : ∀ {C : Literal → Set} s →
      Core.Dead C →
      (∀ r → accept s r → Core.Contains C (realize s r)) →
      ∀ r → accept s r → ⊥
    zeroWithUnits s dead retained r ok =
      dead (realize s r) (sound s r ok) (retained r ok)

module CoreGeneration (Generation Var Id : Set)
  (Active : Generation → Id → Set) (Member : Id → Var → Set) where

  Contained : (Var → Set) → Id → Set
  Contained P i = ∀ v → Member i v → P v

  Clean : Generation → (Var → Set) → Set
  Clean g P = ∀ i → Active g i → Contained P i → ⊥

  Extend : (Var → Set) → Var → Var → Set
  Extend P t v = P v ⊎ (v ≡ t)

  -- A hit at the same generation must lie in the added coordinate's
  -- incidence posting. Negative membership at t is impossible.
  newHit : ∀ {g P} i t →
    Clean g P → Active g i → Contained (Extend P t) i →
    (Member i t ⊎ (Member i t → ⊥)) → Member i t
  newHit {g} {P} i t clean active hit (inj₁ yes) = yes
  newHit {g} {P} i t clean active hit (inj₂ no) =
    ⊥-elim (clean i active old)
    where
    old : Contained P i
    old v mv with hit v mv
    ... | inj₁ pv = pv
    ... | inj₂ eq = ⊥-elim (no (subst (Member i) eq mv))

  extensionClean : ∀ {g P} t →
    Clean g P →
    (∀ i → Member i t ⊎ (Member i t → ⊥)) →
    (∀ i → Active g i → Member i t → Contained (Extend P t) i → ⊥) →
    Clean g (Extend P t)
  extensionClean t clean dec posting i active hit =
    posting i active (newHit i t clean active hit (dec i)) hit

  -- §137: a negative certificate survives retirement, and only newly
  -- published active entries or the added coordinate can introduce a hit.
  publicationCandidate : ∀ {g h P} (Published : Id → Set) i t →
    Clean g P → Active h i → Contained (Extend P t) i →
    (Active h i → Active g i ⊎ Published i) →
    (Member i t ⊎ (Member i t → ⊥)) →
    Member i t ⊎ Published i
  publicationCandidate {g} {h} {P} Published i t clean active hit cover dec
    with cover active
  ... | inj₁ old = inj₁ (newHit i t clean old hit dec)
  ... | inj₂ fresh = inj₂ fresh

  publicationExtensionClean : ∀ {g h P} (Published : Id → Set) t →
    Clean g P →
    (∀ i → Active h i → Active g i ⊎ Published i) →
    (∀ i → Member i t ⊎ (Member i t → ⊥)) →
    (∀ i → Active h i → Member i t → Contained (Extend P t) i → ⊥) →
    (∀ i → Active h i → Published i → Contained (Extend P t) i → ⊥) →
    Clean h (Extend P t)
  publicationExtensionClean Published t clean cover dec posting journal i active hit
    with publicationCandidate Published i t clean active hit (cover i) (dec i)
  ... | inj₁ member = posting i active member hit
  ... | inj₂ fresh = journal i active fresh hit

  retirementClean : ∀ {g h P} →
    Clean g P → (∀ i → Active h i → Active g i) → Clean h P
  retirementClean clean survives i active hit = clean i (survives i active) hit

import Base369 as T
import DASHI.Foundations.Base369TriTruthField as F3
import DASHI.Foundations.FiniteLinear.F3Subspace as L3

module CutF3 where

  -- Weighted row combinations use the existing Base369 field and
  -- finite-linear distributivity. No assumption of Boolean completeness.
  record Equation : Set where
    constructor equation
    field
      row : List T.TriTruth
      rhs : T.TriTruth

  add : Equation → Equation → Equation
  add (equation a b) (equation c d) =
    equation (L3.zipAdd a c) (F3.triAdd b d)

  scale : T.TriTruth → Equation → Equation
  scale k (equation a b) =
    equation (L3.scaleList k a) (F3.triMul k b)

  Satisfies : List T.TriTruth → Equation → Set
  Satisfies x (equation a b) = L3.dotList a x ≡ b

  addSound : ∀ {x} a b → Satisfies x a → Satisfies x b →
    Satisfies x (add a b)
  addSound {x} (equation a b) (equation c d) h k =
    trans (L3.dotAddLeft a c x) (cong₂ F3.triAdd h k)

  scaleSound : ∀ {x} k a → Satisfies x a → Satisfies x (scale k a)
  scaleSound {x} k (equation a b) h =
    trans (L3.dotScaleLeft k a x) (cong (F3.triMul k) h)

  -- Any independently reconstructed row consequence whose evaluation
  -- is fixed by the retained literals is an exact rejecting witness.
  module Obstruction (Var Assignment : Set)
    (Valid : Assignment → Set) (value : Assignment → Var → Bool)
    (embed : Assignment → List T.TriTruth) where
    module Signed = SignedCutObstruction Var Assignment Valid value

    reject : ∀ {C : Signed.Literal → Set} (a : Equation) k →
      (∀ x → Valid x → Satisfies (embed x) a) →
      (∀ x → Valid x → Signed.Core.Contains C x →
        L3.dotList (Equation.row a) (embed x) ≡ k) →
      (k ≡ Equation.rhs a → ⊥) → Signed.Core.Dead C
    reject a k consequence fixed different x ok holds =
      different (trans (sym (fixed x ok holds)) (consequence x ok))

  -- Concrete four-row F3 separator: one coefficient survives.
  row1 row2 row3 row4 : Equation
  row1 = equation (T.tri-mid ∷ T.tri-low ∷ T.tri-mid ∷ T.tri-mid ∷ T.tri-mid ∷ []) T.tri-mid
  row2 = equation (T.tri-mid ∷ T.tri-mid ∷ T.tri-low ∷ T.tri-mid ∷ T.tri-mid ∷ []) T.tri-mid
  row3 = equation (T.tri-mid ∷ T.tri-mid ∷ T.tri-mid ∷ T.tri-low ∷ T.tri-mid ∷ []) T.tri-mid
  row4 = equation (T.tri-mid ∷ T.tri-mid ∷ T.tri-mid ∷ T.tri-mid ∷ T.tri-low ∷ []) T.tri-mid

  selector : Equation
  selector = equation (T.tri-mid ∷ T.tri-low ∷ T.tri-low ∷ T.tri-low ∷ T.tri-low ∷ []) T.tri-mid

  selectorCombination : add (add row1 row2) (add row3 row4) ≡ selector
  selectorCombination = refl

  selectorSound : ∀ {x} →
    Satisfies x row1 → Satisfies x row2 →
    Satisfies x row3 → Satisfies x row4 → Satisfies x selector
  selectorSound {x} h1 h2 h3 h4 =
    subst (Satisfies x) selectorCombination
      (addSound {x = x} (add row1 row2) (add row3 row4)
        (addSound {x = x} row1 row2 h1 h2)
        (addSound {x = x} row3 row4 h3 h4))

  zeroRow : ∀ xs → L3.dotList
    (T.tri-low ∷ T.tri-low ∷ T.tri-low ∷ T.tri-low ∷ []) xs ≡ T.tri-low
  zeroRow [] = refl
  zeroRow (a ∷ []) = refl
  zeroRow (a ∷ b ∷ []) = refl
  zeroRow (a ∷ b ∷ c ∷ []) = refl
  zeroRow (a ∷ b ∷ c ∷ d ∷ xs) = refl

  selectorValue : ∀ a xs → Satisfies (a ∷ xs) selector → a ≡ T.tri-mid
  selectorValue a xs h =
    trans (sym (F3.triAdd-identityʳ a))
      (trans (cong (F3.triAdd a) (sym (zeroRow xs))) h)


-- §138: specialize the existing factorisation spine to proof receipts.
-- A source/version is part of the dependent cell. An active query slot
-- is not a historical proof ID; reuse changes its publication coordinate.
import DASHI.Core.QueryFactorisationSufficiency as Query
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.ConsumerFibreRepairExact as Repair
import DASHI.Core.FactorisationSpineCrosswalkExact as Spine

module ProofReceiptCell (Source Mask Var Assignment : Set)
  (Valid : Source → Assignment → Set)
  (Selected : Assignment → Var → Set)
  (Member : Mask → Var → Set) where

  Receipt : Source → Mask → Set
  Receipt s m = SelectedCore.Dead Var Assignment (Valid s) Selected (Member m)

  Cell : Set
  Cell = Σ Source (λ s → Σ Mask (Receipt s))

  sourceOf : Cell → Source
  sourceOf = proj₁

  maskOf : Cell → Mask
  maskOf c = proj₁ (proj₂ c)

  replay : (c : Cell) → Receipt (sourceOf c) (maskOf c)
  replay c = proj₂ (proj₂ c)

  data Question : Set where
    supportQuery sourceQuery : Question

  Answer : Question → Set
  Answer supportQuery = Mask
  Answer sourceQuery = Source

  ask : (q : Question) → Cell → Answer q
  ask supportQuery = maskOf
  ask sourceQuery = sourceOf

  questions : Query.InquiryQuestionFamily Cell Question
  questions = Query.inquiryQuestionFamily Answer ask

  supportFactors : Query.FactorsThrough questions maskOf supportQuery
  supportFactors = Query.factorsThrough (λ m → m) (λ _ → refl)

  supportAndSource : Cell → Mask × Source
  supportAndSource c = maskOf c , sourceOf c

  indexedSourceFactors :
    Query.FactorsThrough questions supportAndSource sourceQuery
  indexedSourceFactors = Query.factorsThrough proj₂ (λ _ → refl)

  -- The source query need not descend through the support alone.
  -- The canonical fibre repair requires every sufficient refinement
  -- to distinguish an actual same-support/different-source collision.
  sourceCollision : (a b : Cell) →
    maskOf a ≡ maskOf b → (sourceOf a ≡ sourceOf b → ⊥) →
    Descent.ConsumerNonDescentWitness maskOf sourceOf
  sourceCollision a b same different =
    Descent.consumerNonDescentWitness a b same different

  sourceDoesNotDescend : (a b : Cell) →
    maskOf a ≡ maskOf b → (sourceOf a ≡ sourceOf b → ⊥) →
    Query.FactorsThrough questions maskOf sourceQuery → ⊥
  sourceDoesNotDescend a b same different factor =
    different (Descent.factorsThroughImpliesFibreConstant
      (Spine.queryFactorsToFactorized factor) a b same)

  sourceRepairSeparates : ∀ {Fine : Set} (refine : Cell → Fine)
    (a b : Cell) → maskOf a ≡ maskOf b →
    (sourceOf a ≡ sourceOf b → ⊥) →
    Repair.RefinementRepairs maskOf refine sourceOf →
    refine a ≡ refine b → ⊥
  sourceRepairSeparates refine a b same different =
    Repair.refinementRepairSeparatesWitness
      (sourceCollision a b same different)

  -- §139: composition of already checked child receipts at the
  -- original source boundary. The parent does not need a second
  -- traversal of the proof term carried by each child.
  module AtSource (s : Source) where
    module Core = SelectedCore Var Assignment (Valid s) Selected

    composeRow : ∀ {m : Mask} {Row : Var → Set} →
      (∀ x → Valid s x → Σ Var (λ t → Row t × Selected x t)) →
      (∀ t → Row t → Σ Mask (λ k → Receipt s k ×
        (∀ v → Member k v → Core.Extend (Member m) t v))) →
      Receipt s m
    composeRow {m} {Row} choose children =
      Core.rowExhaust {C = Member m} {Row = Row} choose
        (λ t inRow → Core.transportDead
          (proj₁ (proj₂ (children t inRow)))
          (proj₂ (proj₂ (children t inRow))))

    composeBlocked : ∀ {m : Mask} (u t : Var) →
      Member m u →
      (∀ x → Valid s x → Selected x u → Selected x t → ⊥) →
      Core.Dead (Core.Extend (Member m) t)
    composeBlocked {m} u t inCore conflict =
      Core.blockedAlternative {C = Member m} u t inCore conflict

  -- Retiring a query root does not remove the already retained dependent
  -- proof term. Only an exact source/mask receipt permits original replay.
  retainedSound : (c : Cell) (x : Assignment) →
    Valid (sourceOf c) x → (∀ v → Member (maskOf c) v → Selected x v) → ⊥
  retainedSound c = replay c

-- A recycled slot must never be used as the immutable Id parameter of
-- CoreGeneration. Instantiate with (slot , publication), so Member is
-- stable for the full identity, including if its slot is later recycled.
module PublicationIdentity (Slot Generation : Set) where
  Id : Set
  Id = Slot × Generation

  distinctPublication : ∀ {slot : Slot} {g h : Generation} →
    (g ≡ h → ⊥) → ((slot , g) ≡ (slot , h) → ⊥)
  distinctPublication different same = different (cong proj₂ same)


-- Concrete inhabited sources with the same impossible two-value support.
-- Both receipt cells are valid, but source identity does not descend.
module ReceiptCollisionControl where
  module Demo = ProofReceiptCell Bool Bool Bool Bool
    (λ s x → x ≡ s) (λ x v → x ≡ v) (λ m _ → m ≡ true)

  falseTrue : false ≡ true → ⊥
  falseTrue ()

  bothDead : ∀ s → Demo.Receipt s true
  bothDead s x ok both =
    falseTrue (trans (sym (both false refl)) (both true refl))

  leftCell rightCell : Demo.Cell
  leftCell = false , (true , bothDead false)
  rightCell = true , (true , bothDead true)

  sameSupport : Demo.maskOf leftCell ≡ Demo.maskOf rightCell
  sameSupport = refl

  supportDoesNotRecoverSource :
    Query.FactorsThrough Demo.questions Demo.maskOf Demo.sourceQuery → ⊥
  supportDoesNotRecoverSource =
    Demo.sourceDoesNotDescend leftCell rightCell sameSupport falseTrue


-- §139: bounded width is a publication query, not an identity of the
-- dependent proof cell. Stop when the bound has already been exceeded.
-- The list is the duplicate-free selected-support enumeration supplied
-- by the original coordinate codec.
module PublicationWidth where
  open import Data.List.Base using (length)

  fits : ∀ {A : Set} → Nat → List A → Bool
  fits k [] = true
  fits zero (_ ∷ _) = false
  fits (suc k) (_ ∷ xs) = fits k xs

  sound : ∀ {A : Set} k (xs : List A) →
    fits k xs ≡ true → length xs ≤ k
  sound k [] h = z≤n
  sound zero (_ ∷ _) ()
  sound (suc k) (_ ∷ xs) h = s≤s (sound k xs h)

  complete : ∀ {A : Set} k (xs : List A) →
    length xs ≤ k → fits k xs ≡ true
  complete k [] h = refl
  complete zero (_ ∷ _) ()
  complete (suc k) (_ ∷ xs) (s≤s h) = complete k xs h

-- Actual disjoint incidence sections glue without consulting the other
-- component's internal assignment. Use the existing local acceptance
-- respect law and global incidence Hyperfabric, not a new factor type.
module DetachedIncidence (Scope Var : Set)
  (Inc : Scope → Var → Set)
  (Accept : (s : Scope) → ((v : Var) → Inc s v → Bool) → Set)
  (respect : (s : Scope) →
    (a b : (v : Var) → Inc s v → Bool) →
    (∀ v i → a v i ≡ b v i) → Accept s a → Accept s b)
  (rowSide : Scope → Bool) (varSide : Var → Bool)
  (noCross : ∀ s v → Inc s v → varSide v ≡ rowSide s) where

  module Fabric = Incidence Scope Var Inc Accept respect

  sideValue : Bool → Bool → Bool → Bool
  sideValue false l r = l
  sideValue true l r = r

  glue : (Var → Bool) → (Var → Bool) → Var → Bool
  glue l r v = sideValue (varSide v) (l v) (r v)

  glueFeasible : (l r : Var → Bool) →
    (∀ s → rowSide s ≡ false → Accept s (λ v _ → l v)) →
    (∀ s → rowSide s ≡ true → Accept s (λ v _ → r v)) →
    Fabric.Feasible (glue l r)
  glueFeasible l r left right s with rowSide s in eq
  ... | false = respect s (λ v _ → l v) (λ v _ → glue l r v)
    (λ v i → sym (cong (λ b → sideValue b (l v) (r v))
      (trans (noCross s v i) eq))) (left s eq)
  ... | true = respect s (λ v _ → r v) (λ v _ → glue l r v)
    (λ v i → sym (cong (λ b → sideValue b (l v) (r v))
      (trans (noCross s v i) eq))) (right s eq)

  glueSection : (l r : Var → Bool) →
    (∀ s → rowSide s ≡ false → Accept s (λ v _ → l v)) →
    (∀ s → rowSide s ≡ true → Accept s (λ v _ → r v)) →
    H.GlobalSection Fabric.fabric
  glueSection l r left right =
    Fabric.realize (glue l r) (glueFeasible l r left right)


-- §140: instantiate the retained suffix fibre on the exact original
-- uncovered-row and available-column masks. This does not identify
-- selected prefix histories or grant authority to historical blockers.
module CoverBoundaryFibre (Row Var : Set) (Inc : Row → Var → Set) where
  record Key : Set where
    field
      remaining : Row → Bool
      available : Var → Bool
  open Key

  ExactlyOne : (Var → Bool) → Row → Set
  ExactlyOne x j = Σ Var (λ v → Inc j v ×
    ((x v ≡ true) × (∀ u → Inc j u → x u ≡ true → u ≡ v)))

  Accept : Key → (Var → Bool) → Set
  Accept k x =
    (∀ v → x v ≡ true → available k v ≡ true) ×
    (∀ j → remaining k j ≡ true → ExactlyOne x j)

  SameKey : Key → Key → Set
  SameKey k l =
    (∀ j → remaining k j ≡ remaining l j) ×
    (∀ v → available k v ≡ available l v)

  transportLocal : ∀ {k l x} → SameKey k l → Accept k x → Accept l x
  transportLocal (rows , cols) (inside , cover) =
    (λ v selected → trans (sym (cols v)) (inside v selected)) ,
    (λ j live → cover j (trans (rows j) live))

  sameKeySym : ∀ {k l} → SameKey k l → SameKey l k
  sameKeySym (rows , cols) = (λ j → sym (rows j)) , (λ v → sym (cols v))

  Fibre : Key → Set
  Fibre k = Σ (Var → Bool) (Accept k)

  reopenLocal : ∀ {k l} → SameKey k l → Fibre k → Fibre l
  reopenLocal eq (x , ok) = x , transportLocal eq ok

  reopenPreservesAssignment : ∀ {k l} (eq : SameKey k l) (w : Fibre k) →
    proj₁ (reopenLocal eq w) ≡ proj₁ w
  reopenPreservesAssignment eq (x , ok) = refl

  localEmptyTransport : ∀ {k l} → SameKey k l → (Fibre k → ⊥) → Fibre l → ⊥
  localEmptyTransport eq reject w = reject (reopenLocal (sameKeySym eq) w)


  -- §142: an inhabited conditional cover with no available column
  -- crossing its target has exactly the union of its available
  -- column supports as its target. Thus a cache keyed *after*
  -- conditioning cannot ordinarily share charts across distinct
  -- inhabited targets. Keep the unfiltered parent carrier instead.
  ClosedCarrier : Key → Set
  ClosedCarrier k = ∀ j v → available k v ≡ true → Inc j v →
    remaining k j ≡ true

  SupportUnion : Key → Row → Set
  SupportUnion k j = Σ Var (λ v → available k v ≡ true × Inc j v)

  liveToUnion : ∀ {k} → Fibre k → ∀ j →
    remaining k j ≡ true → SupportUnion k j
  liveToUnion (x , inside , cover) j live with cover j live
  ... | v , inc , selected , unique = v , inside v selected , inc

  unionToLive : ∀ {k} → ClosedCarrier k → ∀ j →
    SupportUnion k j → remaining k j ≡ true
  unionToLive closed j (v , av , inc) = closed j v av inc

  transportUnion : ∀ {k l} →
    (∀ v → available k v ≡ available l v) → ∀ j →
    SupportUnion k j → SupportUnion l j
  transportUnion cols j (v , av , inc) =
    v , trans (sym (cols v)) av , inc

  sameBool : ∀ (a b : Bool) →
    (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  sameBool true b f g = sym (f refl)
  sameBool false true f g = g refl
  sameBool false false f g = refl

  targetDetermined : ∀ {k l} → ClosedCarrier k → ClosedCarrier l →
    Fibre k → Fibre l →
    (∀ v → available k v ≡ available l v) → ∀ j →
    remaining k j ≡ remaining l j
  targetDetermined {k} {l} ck cl fk fl cols j =
    sameBool (remaining k j) (remaining l j)
      (λ live → unionToLive cl j
        (transportUnion {k = k} {l = l} cols j
          (liveToUnion {k = k} fk j live)))
      (λ live → unionToLive ck j
        (transportUnion {k = l} {l = k} (λ v → sym (cols v)) j
          (liveToUnion {k = l} fl j live)))

-- The existing SelectedCore.blockedAlternative and rowExhaust
-- constructors authorize a freshly rebuilt original proof. A same-key
-- local emptiness result is deliberately NOT an automatic Dead proof
-- for a different selected prefix. The executable rebind supplies the
-- new conflict witnesses and replays these same constructors.

-- §143: a completely reopened root label table can authorize a
-- source-scoped empty selected core. An unverified zero scalar or
-- refused chart cannot supply the complete-table premise.
module RootFoldAuthority (Var Assignment Label : Set)
  (Valid : Assignment → Set)
  (Selected : Assignment → Var → Set)
  (labelOf : Assignment → Label)
  (target : Label)
  (Recorded : Label → Set)
  (rootLabel : ∀ x → Valid x → labelOf x ≡ target)
  (complete : ∀ x → Valid x → Recorded (labelOf x)) where

  module Core = SelectedCore Var Assignment Valid Selected

  rootObstruction : (Recorded target → ⊥) → Core.Dead (λ _ → ⊥)
  rootObstruction empty x ok _ =
    empty (subst Recorded (rootLabel x ok) (complete x ok))

  -- No historical blockers are needed only because this is the
  -- ORIGINAL root carrier. It says nothing about a conditioned
  -- selected history without a separate transport receipt.

-- §145: original selected-mask authority. The consumer restricts each
-- original exact-one model containing the selected columns to the
-- actual residual. Excluded nonselected columns carry a concrete
-- original row conflict witness; no arbitrary local island is a core.
module ConditionedCoverAuthority145
  (Row Var : Set) (Inc : Row → Var → Set)
  (chosen : Var → Bool) where

  module Fibre = CoverBoundaryFibre Row Var Inc
  open Fibre using (Key; ExactlyOne)
  open Fibre.Key using (remaining; available)

  Original : (Var → Bool) → Set
  Original x = ∀ j → ExactlyOne x j

  Chosen : Var → Set
  Chosen v = chosen v ≡ true

  module Core = SelectedCore Var (Var → Bool) Original
    (λ x v → x v ≡ true)

  dropBit : Bool → Bool → Bool
  dropBit false x = x
  dropBit true x = false

  drop : (Var → Bool) → Var → Bool
  drop x v = dropBit (chosen v) (x v)

  falseNotTrue : false ≡ true → ⊥
  falseNotTrue ()

  dropWhenFalse : ∀ x v → chosen v ≡ false → drop x v ≡ x v
  dropWhenFalse x v h rewrite h = refl

  dropSelected : ∀ x v → drop x v ≡ true →
    (x v ≡ true) × (chosen v ≡ false)
  dropSelected x v hit with chosen v
  ... | false = hit , refl
  ... | true = ⊥-elim (falseNotTrue hit)

  module Residual (k : Key)
    (clearRow : ∀ j v → remaining k j ≡ true → Inc j v →
      chosen v ≡ false)
    (excluded : ∀ v → chosen v ≡ false → available k v ≡ false →
      Σ Row (λ j → Σ Var (λ u →
        Chosen u × (Inc j u × (Inc j v × (u ≡ v → ⊥)))))) where

    -- A residual-selected column cannot be an excluded original
    -- alternative, because original row uniqueness forbids its
    -- simultaneous selection with the actual blocking column.
    inside : ∀ x → Original x → Core.Contains Chosen x →
      ∀ v → drop x v ≡ true → available k v ≡ true
    inside x ok contains v hit with available k v in av
    ... | true = refl
    ... | false with excluded v (proj₂ (dropSelected x v hit)) av
    ...   | j , u , selected , iu , iv , distinct with ok j
    ...     | t , it , xt , unique =
      ⊥-elim (distinct (trans (unique u iu (contains u selected))
        (sym (unique v iv (proj₁ (dropSelected x v hit))))))

    cover : ∀ x → Original x → ∀ j →
      remaining k j ≡ true → ExactlyOne (drop x) j
    cover x ok j live with ok j
    ... | v , iv , hit , unique =
      v , iv , trans (dropWhenFalse x v (clearRow j v live iv)) hit ,
      (λ u iu selected → unique u iu (proj₁ (dropSelected x u selected)))

    restrict : ∀ x → Original x → Core.Contains Chosen x →
      Fibre.Fibre k
    restrict x ok contains =
      drop x , inside x ok contains , cover x ok

    conditionedObstruction : (Fibre.Fibre k → ⊥) → Core.Dead Chosen
    conditionedObstruction empty x ok contains =
      empty (restrict x ok contains)

  -- Selecting any original row alternative excludes every other
  -- alternative, including the chosen one from the continuation.
  rowDeleted : ∀ x → Original x → Core.Contains Chosen x →
    ∀ j t → Inc j t → Chosen t →
    ∀ v → Inc j v → drop x v ≡ true → ⊥
  rowDeleted x ok contains j t it ct v iv hit with ok j
  ... | u , iu , xu , unique =
    falseNotTrue (trans (sym (proj₂ (dropSelected x v hit)))
      (trans (cong chosen (trans
        (unique v iv (proj₁ (dropSelected x v hit)))
        (sym (unique t it (contains t ct))))) ct))


-- §146: the immutable original component and its exact local target
-- and eligible columns are the consumer surface. Reuse the existing
-- CoverBoundaryFibre transport, not a new equality of coarse counts.
module ComponentTargetKey146 (Row Var : Set) (Inc : Row → Var → Set)
  (component : Var → Bool) where

  module F = CoverBoundaryFibre Row Var Inc
  open F using (Key; Accept; SameKey)
  open F.Key using (remaining; available)

  both : Bool → Bool → Bool
  both false b = false
  both true b = b

  localKey : (Row → Bool) → (Var → Bool) → Key
  localKey target eligible = record
    { remaining = target
    ; available = λ v → both (component v) (eligible v)
    }

  sameLocalKey : ∀ {t u a b} →
    (∀ j → t j ≡ u j) → (∀ v → a v ≡ b v) →
    SameKey (localKey t a) (localKey u b)
  sameLocalKey rows cols =
    rows , (λ v → cong (both (component v)) (cols v))

  sameLanguage : ∀ {t u a b} →
    (∀ j → t j ≡ u j) → (∀ v → a v ≡ b v) →
    ∀ x → (Accept (localKey t a) x → Accept (localKey u b) x) ×
          (Accept (localKey u b) x → Accept (localKey t a) x)
  sameLanguage rows cols x =
    F.transportLocal (sameLocalKey rows cols) ,
    F.transportLocal (F.sameKeySym (sameLocalKey rows cols))

  reopen : ∀ {t u a b} →
    (∀ j → t j ≡ u j) → (∀ v → a v ≡ b v) →
    F.Fibre (localKey t a) → F.Fibre (localKey u b)
  reopen rows cols = F.reopenLocal (sameLocalKey rows cols)

  reopenOriginal : ∀ {t u a b}
    (rows : ∀ j → t j ≡ u j) (cols : ∀ v → a v ≡ b v)
    (w : F.Fibre (localKey t a)) →
    proj₁ (reopen rows cols w) ≡ proj₁ w
  reopenOriginal {t} {u} {a} {b} rows cols w =
    F.reopenPreservesAssignment
      (sameLocalKey {t = t} {u = u} {a = a} {b = b} rows cols) w

-- Original support equality transports actual conflict witnesses.
-- Distinct equal-support alternatives may share a continuation, but
-- their original selected bits are not identified.
module ParallelSupport146 (Row Var : Set) (Inc : Row → Var → Set)
  (v w : Var)
  (forward : ∀ j → Inc j v → Inc j w)
  (backward : ∀ j → Inc j w → Inc j v) where

  Conflict : Var → Var → Set
  Conflict a b = Σ Row (λ j → Inc j a × Inc j b)

  sameConflict : ∀ u →
    (Conflict v u → Conflict w u) ×
    (Conflict w u → Conflict v u)
  sameConflict u =
    (λ { (j , iv , iu) → j , forward j iv , iu }) ,
    (λ { (j , iw , iu) → j , backward j iw , iu })


------------------------------------------------------------------------
-- §151: source-owned frontier retirement. All future incidence is
-- contained in the live row set. Covered bits outside it cannot affect
-- future eligibility or remaining row demand. Reuse the original
-- CoverBoundaryFibre rather than equating original prefix identities.
------------------------------------------------------------------------
module LiveFrontierRetirement151 (Row Var : Set) (Inc : Row → Var → Set)
  (live : Row → Bool) (future : Var → Bool)
  (scope : ∀ j v → future v ≡ true → Inc j v → live j ≡ true) where

  module F = CoverBoundaryFibre Row Var Inc
  open F using (Key; Accept; SameKey)
  open F.Key using (remaining; available)

  demand : Bool → Bool → Bool
  demand false b = false
  demand true false = true
  demand true true = false

  Compatible : (Row → Bool) → Var → Set
  Compatible covered v = (future v ≡ true) ×
    (∀ j → Inc j v → covered j ≡ false)

  key : (Row → Bool) → (Var → Bool) → Key
  key covered eligible = record
    { remaining = λ j → demand (live j) (covered j)
    ; available = eligible
    }

  -- The executable computes the eligible posting set by intersection.
  -- Its exact reflection is stated explicitly, not inferred from a count.
  Reflects : (Row → Bool) → (Var → Bool) → Set
  Reflects covered eligible =
    (∀ v → eligible v ≡ true → Compatible covered v) ×
    (∀ v → Compatible covered v → eligible v ≡ true)

  AgreeLive : (Row → Bool) → (Row → Bool) → Set
  AgreeLive a b = ∀ j → live j ≡ true → a j ≡ b j

  compatibleForward : ∀ {a b} → AgreeLive a b →
    ∀ v → Compatible a v → Compatible b v
  compatibleForward same v (f , clear) =
    f , (λ j inc → trans (sym (same j (scope j v f inc))) (clear j inc))

  demandSame : ∀ {a b} → AgreeLive a b → ∀ j →
    demand (live j) (a j) ≡ demand (live j) (b j)
  demandSame {a} {b} same j with live j in eq
  ... | false = refl
  ... | true = cong (demand true) (same j eq)

  eligibleSame : ∀ {a b ea eb} → AgreeLive a b →
    Reflects a ea → Reflects b eb → ∀ v → ea v ≡ eb v
  eligibleSame {ea = ea} {eb = eb} same ra rb v =
    F.sameBool (ea v) (eb v)
      (λ hit → proj₂ rb v (compatibleForward same v (proj₁ ra v hit)))
      (λ hit → proj₂ ra v
        (compatibleForward (λ j h → sym (same j h)) v (proj₁ rb v hit)))

  sameContinuation : ∀ {a b ea eb} → AgreeLive a b →
    Reflects a ea → Reflects b eb → SameKey (key a ea) (key b eb)
  sameContinuation same ra rb = demandSame same , eligibleSame same ra rb

  -- No proof irrelevance, equality of complete prefixes or marginal
  -- approximation needed. Exactly the SAME suffix assignment reopens.
  reopenContinuation : ∀ {a b ea eb} → AgreeLive a b →
    Reflects a ea → Reflects b eb → F.Fibre (key a ea) → F.Fibre (key b eb)
  reopenContinuation same ra rb = F.reopenLocal (sameContinuation same ra rb)

  sameContinuationLanguage : ∀ {a b ea eb} → AgreeLive a b →
    Reflects a ea → Reflects b eb → ∀ x →
    (Accept (key a ea) x → Accept (key b eb) x) ×
    (Accept (key b eb) x → Accept (key a ea) x)
  sameContinuationLanguage same ra rb x =
    F.transportLocal (sameContinuation same ra rb) ,
    F.transportLocal (F.sameKeySym (sameContinuation same ra rb))


  -- §152: share the suffix computation without quotienting the path.
  -- History may carry the actual typed path, signed labels, zero mask,
  -- original provenance and residuals from the existing indexed codec.
  retainHistory : ∀ {History : Set} {a b ea eb} →
    AgreeLive a b → Reflects a ea → Reflects b eb →
    (History × F.Fibre (key a ea)) →
    (History × F.Fibre (key b eb))
  retainHistory same ra rb (h , w) =
    h , reopenContinuation same ra rb w

  retainHistoryPath : ∀ {History : Set} {a b ea eb}
    (same : AgreeLive a b) (ra : Reflects a ea) (rb : Reflects b eb)
    (p : History × F.Fibre (key a ea)) →
    proj₁ (retainHistory same ra rb p) ≡ proj₁ p
  retainHistoryPath same ra rb (h , w) = refl

  retainHistorySuffix : ∀ {History : Set} {a b ea eb}
    (same : AgreeLive a b) (ra : Reflects a ea) (rb : Reflects b eb)
    (p : History × F.Fibre (key a ea)) →
    proj₁ (proj₂ (retainHistory same ra rb p)) ≡ proj₁ (proj₂ p)
  retainHistorySuffix same ra rb (h , w) =
    F.reopenPreservesAssignment (sameContinuation same ra rb) w

  -- If the history observer separates two prefixes, a common suffix
  -- cannot justify identifying their retained history coordinates.
  retainHistorySeparates : ∀ {History O : Set} {a b ea eb}
    (same : AgreeLive a b) (ra : Reflects a ea) (rb : Reflects b eb)
    (observe : History → O) (h₀ h₁ : History)
    (w : F.Fibre (key a ea)) →
    (observe h₀ ≡ observe h₁ → ⊥) →
    retainHistory same ra rb (h₀ , w) ≡
      retainHistory same ra rb (h₁ , w) → ⊥
  retainHistorySeparates same ra rb observe h₀ h₁ w different eq =
    different (cong (λ p → observe (proj₁ p)) eq)


------------------------------------------------------------------------
-- §153: source-event analogue of Blaze HaltBoundary. This is an
-- archive stage index, NOT a literal instruction or physical clock.
-- A skipped owner adds a path event without selecting another column.
------------------------------------------------------------------------
module SourcePoint153 (Var Valuation : Set) where
  data Choice : Set where
    skip : Choice
    select : Var → Choice

  record Point : Set where
    constructor point
    field
      valuation : Valuation
      reversePath : List Choice
  open Point public

  eventCount : List Choice → Nat
  eventCount [] = zero
  eventCount (c ∷ cs) = suc (eventCount cs)

  skipEvent : Point → Point
  skipEvent (point v h) = point v (skip ∷ h)

  skipValuation : ∀ p → valuation (skipEvent p) ≡ valuation p
  skipValuation (point v h) = refl

  skipIndex : ∀ p →
    eventCount (reversePath (skipEvent p)) ≡ suc (eventCount (reversePath p))
  skipIndex (point v h) = refl

  predNat : Nat → Nat
  predNat zero = zero
  predNat (suc n) = n

  noNextSelf : ∀ n → n ≡ suc n → ⊥
  noNextSelf zero ()
  noNextSelf (suc n) eq = noNextSelf n (cong predNat eq)

  skipDistinct : ∀ p → p ≡ skipEvent p → ⊥
  skipDistinct p eq =
    noNextSelf (eventCount (reversePath p))
      (trans (cong (λ q → eventCount (reversePath q)) eq) (skipIndex p))

  noValuationOnlyReopen : (decode : Valuation → Point) → ∀ p →
    decode (valuation p) ≡ p →
    decode (valuation (skipEvent p)) ≡ skipEvent p → ⊥
  noValuationOnlyReopen decode p left right =
    skipDistinct p (trans (sym left) (trans
      (cong decode (sym (skipValuation p))) right))


------------------------------------------------------------------------
-- §154: observer demand selects a suffix, not all history observations.
-- The original path and its suffix remain separately typed.
------------------------------------------------------------------------
module EndpointDemand154 (P S : Set) (Compatible : P → S → Set) where
  Section : Set
  Section = Σ P (λ p → Σ S (Compatible p))

  Demand : P → Set
  Demand p = Σ S (Compatible p)

  pull : (p : P) → Demand p → Section
  pull p (s , witness) = p , (s , witness)

  push : (z : Section) → Demand (proj₁ z)
  push (p , (s , witness)) = s , witness

  pushPull : ∀ p (d : Demand p) → push (pull p d) ≡ d
  pushPull p (s , witness) = refl

  pullPush : ∀ z → pull (proj₁ z) (push z) ≡ z
  pullPush (p , (s , witness)) = refl

  -- A witness-only demand can be satisfied by one section; this gives
  -- no authority to report a population count or erase other paths.
  demandWitness : (p : P) → Demand p → Section
  demandWitness = pull


-- Matching-region interface: shared exceptional assignment, private
-- internal witness per source-owned region. The local matching decision
-- must independently prove soundness/completeness on its restricted port.
-- This pays only the constructive glue, NOT that oracle's native proof,
-- discovery of regions, or its execution cost.
module MatchingRegionPull (Region GlobalPort : Set)
  (Port Local : Region → Set)
  (restrictPort : (r : Region) → GlobalPort → Port r)
  (accept : (r : Region) → Port r → Local r → Set)
  (test : (r : Region) → Port r → Bool)
  (sound : ∀ r p → test r p ≡ true →
    Σ (Local r) (accept r p))
  (complete : ∀ r p x → accept r p x → test r p ≡ true) where

  Original : GlobalPort → Set
  Original p = ∀ r → Σ (Local r) (accept r (restrictPort r p))

  Projected : GlobalPort → Set
  Projected p = ∀ r → test r (restrictPort r p) ≡ true

  contract : ∀ p → Original p → Projected p
  contract p section r =
    complete r (restrictPort r p) (proj₁ (section r)) (proj₂ (section r))

  reopen : ∀ p → Projected p → Original p
  reopen p section r = sound r (restrictPort r p) (section r)

  contractGlobal : Σ GlobalPort Original → Σ GlobalPort Projected
  contractGlobal (p , section) = p , contract p section

  reopenGlobal : Σ GlobalPort Projected → Σ GlobalPort Original
  reopenGlobal (p , section) = p , reopen p section

  preservesPort : (x : Σ GlobalPort Original) →
    proj₁ (reopenGlobal (contractGlobal x)) ≡ proj₁ x
  preservesPort (p , section) = refl


-- Joint ternary matching dual: after exact original row-payment
-- normalization, the selected reduced costs are nonnegative naturals.
-- This proves the tight-face retirement step, not native Hungarian
-- dual feasibility, original signed-sum transport, or its clock.
module JointMatchingSlack where

  total : List Nat → Nat
  total [] = zero
  total (n ∷ ns) = n + total ns

  data AllZero : List Nat → Set where
    empty : AllZero []
    consZero : ∀ {ns} → AllZero ns → AllZero (zero ∷ ns)

  zeroTotal : (ns : List Nat) → total ns ≡ zero → AllZero ns
  zeroTotal [] h = empty
  zeroTotal (zero ∷ ns) h = consZero (zeroTotal ns h)
  zeroTotal (suc n ∷ ns) ()

  data PositiveEntry : List Nat → Set where
    here : ∀ {n ns} → PositiveEntry (suc n ∷ ns)
    there : ∀ {n ns} → PositiveEntry ns → PositiveEntry (n ∷ ns)

  excludesPositive : ∀ {ns} → AllZero ns → PositiveEntry ns → ⊥
  excludesPositive empty ()
  excludesPositive (consZero h) (there p) = excludesPositive h p

  tightRetires : (ns : List Nat) → total ns ≡ zero →
    PositiveEntry ns → ⊥
  tightRetires ns h = excludesPositive (zeroTotal ns h)


-- Scoped dual budget. Once source normalization proves the exact sum
-- of nonnegative slacks, conditioning spends the selected prefix only.
-- A descendant certificate is not an ancestor certificate.
module ScopedMatchingBudget where
  open JointMatchingSlack using (total)

  append : List Nat → List Nat → List Nat
  append [] ys = ys
  append (x ∷ xs) ys = x ∷ append xs ys

  totalAppend : ∀ xs ys →
    total (append xs ys) ≡ total xs + total ys
  totalAppend [] ys = refl
  totalAppend (x ∷ xs) ys =
    trans (cong (λ n → x + n) (totalAppend xs ys))
      (sym (+-assoc x (total xs) (total ys)))

  prefixBound : ∀ x y → x ≤ x + y
  prefixBound zero y = z≤n
  prefixBound (suc x) y = s≤s (prefixBound x y)

  budgetSound : ∀ xs ys g →
    total (append xs ys) ≡ g → total xs ≤ g
  budgetSound xs ys g h =
    subst (λ n → total xs ≤ n)
      (trans (sym (totalAppend xs ys)) h)
      (prefixBound (total xs) (total ys))

  predLocal : Nat → Nat
  predLocal zero = zero
  predLocal (suc n) = n

  cancelPaid : ∀ x y z → x + y ≡ x + z → y ≡ z
  cancelPaid zero y z h = h
  cancelPaid (suc x) y z h = cancelPaid x y z (cong predLocal h)

  suffixBudget : ∀ xs ys left g →
    total (append xs ys) ≡ g →
    total xs + left ≡ g →
    total ys ≡ left
  suffixBudget xs ys left g source ledger =
    cancelPaid (total xs) (total ys) left
      (trans (sym (totalAppend xs ys)) (trans source (sym ledger)))

  -- Per-row minimum floor on one original partition. Other partitions
  -- bound the SAME suffix, so their bounds may be maximized, not added.
  data Floors : List Nat → List Nat → Set where
    emptyFloors : Floors [] []
    nextFloor : ∀ {m n ms ns} → m ≤ n → Floors ms ns →
      Floors (m ∷ ms) (n ∷ ns)

  floorsSound : ∀ {ms ns} → Floors ms ns → total ms ≤ total ns
  floorsSound emptyFloors = z≤n
  floorsSound (nextFloor h hs) = +-mono-≤ h (floorsSound hs)


-- Original live-row cancellation: integer counts, not an F3-only
-- equality. The source compiler owes the actual shared posting split.
module LiveRowCancellation where
  open ScopedMatchingBudget using (cancelPaid)

  commonCancels : ∀ common a b →
    common + a ≡ 1 → common + b ≡ 1 → a ≡ b
  commonCancels common a b ha hb =
    cancelPaid common a b (trans ha (sym hb))

  subsetForcesZero : ∀ common a →
    common + a ≡ 1 → common ≡ 1 → a ≡ zero
  subsetForcesZero common a ha hc =
    commonCancels common a zero ha (trans (+-identityʳ common) hc)

-- Witness-only consumer of a disjoint selected prefix. Prefix identity
-- is retained elsewhere; a count or complete history observer cannot
-- identify distinct prefixes by this footprint.
module PhaseFootprint (Prefix Suffix Row : Set)
  (paid : Prefix → Row → Bool)
  (count : Suffix → Row → Nat) where

  demand : Bool → Nat → Set
  demand false n = n ≡ 1
  demand true n = n ≡ zero

  Residual : Prefix → Suffix → Set
  Residual p s = ∀ r → demand (paid p r) (count s r)

  SameFootprint : Prefix → Prefix → Set
  SameFootprint p q = ∀ r → paid p r ≡ paid q r

  transportSuffix : ∀ p q s → SameFootprint p q →
    Residual p s → Residual q s
  transportSuffix p q s h ok r =
    subst (λ b → demand b (count s r)) (h r) (ok r)

  sameConsumer : ∀ p q s → SameFootprint p q →
    (Residual p s → Residual q s) × (Residual q s → Residual p s)
  sameConsumer p q s h =
    transportSuffix p q s h ,
    transportSuffix q p s (λ r → sym (h r))

  deadTransport : ∀ p q → SameFootprint p q →
    (∀ s → Residual p s → ⊥) →
    ∀ s → Residual q s → ⊥
  deadTransport p q h dead s ok =
    dead s (transportSuffix q p s (λ r → sym (h r)) ok)


-- Partial-footprint retirement: a column blocked in every exhaustive
-- phase is false throughout the current source scope. The caller owes
-- phase exhaustiveness and actual original-row blocking.
module CommonPhaseRetirement (Witness Phase Column : Set)
  (phaseOf : Witness → Phase)
  (selected : Witness → Column → Set)
  (blocked : Phase → Column → Set)
  (sound : ∀ w c → blocked (phaseOf w) c → selected w c → ⊥) where

  retire : ∀ c → (∀ p → blocked p c) → ∀ w → selected w c → ⊥
  retire c h w = sound w c (h (phaseOf w))

-- A common row is paid exactly once by its owner. The other original
-- payments must vanish. Replacing the common row by its private
-- selector is exact provided the lifted phase pays that row once and
-- all other retained ports contribute zero.
module CommonRowSelector where

  otherZero : ∀ n → suc n ≡ suc zero → n ≡ zero
  otherZero n h = cong ScopedMatchingBudget.predLocal h

  restore : ∀ n → n ≡ zero → suc n ≡ suc zero
  restore n h = cong suc h

  commonRowExact : ∀ n → (suc n ≡ suc zero → n ≡ zero) ×
    (n ≡ zero → suc n ≡ suc zero)
  commonRowExact n = otherZero n , restore n

-- Factorized continuation: original port assignment and independent
-- local sections, not a Cartesian enumeration of their histories.
module IndependentPortProduct (Factor : Set)
  (Local : Factor → Set)
  (Accept : (f : Factor) → Local f → Set) where

  Section : Set
  Section = ∀ f → Σ (Local f) (Accept f)

  reopen : (choose : (f : Factor) → Local f) →
    (∀ f → Accept f (choose f)) → Section
  reopen choose ok f = choose f , ok f

  project : Section → (f : Factor) → Local f
  project section f = proj₁ (section f)

  projectReopen : ∀ choose ok f →
    project (reopen choose ok) f ≡ choose f
  projectReopen choose ok f = refl

  emptyFactor : (f : Factor) →
    (∀ x → Accept f x → ⊥) → Section → ⊥
  emptyFactor f empty section =
    empty (proj₁ (section f)) (proj₂ (section f))


-- Wide exact-one seam: integer prefix payments, not a parity bank.
-- A final payment of one bounds every intermediate payment by one.
-- Each local carry is uniquely determined by its previous value and
-- literal payment. The actual source/gate incidence weld is separate.
module ExactOneCarrySeam where
  open JointMatchingSlack using (total)
  open ScopedMatchingBudget using (prefixBound)

  data Carry : Nat → List Nat → Nat → Set where
    done : ∀ {n} → Carry n [] n
    step : ∀ {before x next xs end} →
      before + x ≡ next → Carry next xs end →
      Carry before (x ∷ xs) end

  traceSum : ∀ {before xs end} → Carry before xs end →
    before + total xs ≡ end
  traceSum {before} done = +-identityʳ before
  traceSum (step {before} {x} {next} {xs} eq rest) =
    trans (sym (+-assoc before x (total xs)))
      (trans (cong (λ n → n + total xs) eq) (traceSum rest))

  traceBuild : ∀ before xs → Carry before xs (before + total xs)
  traceBuild before [] =
    subst (Carry before []) (sym (+-identityʳ before)) done
  traceBuild before (x ∷ xs) =
    subst (Carry before (x ∷ xs)) (+-assoc before x (total xs))
      (step refl (traceBuild (before + x) xs))

  boundedByFinal : ∀ {before xs end} → Carry before xs end → before ≤ end
  boundedByFinal {before} {xs} t =
    subst (λ n → before ≤ n) (traceSum t)
      (prefixBound before (total xs))

  exactOneFromCarry : ∀ {xs} → Carry zero xs 1 → total xs ≡ 1
  exactOneFromCarry = traceSum

  carryFromExactOne : ∀ xs → total xs ≡ 1 → Carry zero xs 1
  carryFromExactOne xs h = subst (Carry zero xs) h (traceBuild zero xs)

  nextUnique : ∀ before x a b →
    before + x ≡ a → before + x ≡ b → a ≡ b
  nextUnique before x a b ha hb = trans (sym ha) hb


-- Actual collective matching cycle: one alternative per original left
-- owner, and the right owner is rotated by a permutation. The explicit
-- reverse permutation supplies coverage AND uniqueness of the right
-- owner. Source membership and zero third excess must be checked
-- separately; no existence of an improving cycle is assumed.
module MatchingCycleTransport (Owner Column : Set)
  (left right : Column → Owner)
  (old next : Owner → Column)
  (pi piInv sigma sigmaInv : Owner → Owner)
  (piLeft : ∀ i → piInv (pi i) ≡ i)
  (piRight : ∀ i → pi (piInv i) ≡ i)
  (sigmaLeft : ∀ i → sigmaInv (sigma i) ≡ i)
  (sigmaRight : ∀ i → sigma (sigmaInv i) ≡ i)
  (oldRight : ∀ i → right (old i) ≡ pi i)
  (nextLeft : ∀ i → left (next i) ≡ i)
  (nextRight : ∀ i → right (next i) ≡ right (old (sigma i))) where

  newOwner : Owner → Owner
  newOwner i = right (next i)

  newInverse : Owner → Owner
  newInverse j = sigmaInv (piInv j)

  ownerExact : ∀ i → newOwner i ≡ pi (sigma i)
  ownerExact i = trans (nextRight i) (oldRight (sigma i))

  inverseAfterOwner : ∀ i → newInverse (newOwner i) ≡ i
  inverseAfterOwner i =
    trans (cong newInverse (ownerExact i))
      (trans (cong sigmaInv (piLeft (sigma i))) (sigmaLeft i))

  ownerAfterInverse : ∀ j → newOwner (newInverse j) ≡ j
  ownerAfterInverse j =
    trans (ownerExact (newInverse j))
      (trans (cong pi (sigmaRight (piInv j))) (piRight j))

  rightUnique : ∀ i j → newOwner i ≡ newOwner j → i ≡ j
  rightUnique i j h =
    trans (sym (inverseAfterOwner i))
      (trans (cong newInverse h) (inverseAfterOwner j))

  rightCovered : ∀ j → Σ Owner (λ i → right (next i) ≡ j)
  rightCovered j = newInverse j , ownerAfterInverse j

  leftExact : ∀ i → left (next i) ≡ i
  leftExact = nextLeft


-- Persistent evidence is owned by the original Boolean column, not by
-- the path currently preferred by the suffix observer. A new window
-- can change the preferred path without modifying the source carrier.
module PersistentOwnerCredit where
  selectLoss : Bool → Nat → Nat → Nat
  selectLoss false z o = z
  selectLoss true z o = o

  selectAccumulated : ∀ b z o dz do′ →
    selectLoss b (z + dz) (o + do′) ≡
    selectLoss b z o + selectLoss b dz do′
  selectAccumulated false z o dz do′ = refl
  selectAccumulated true z o dz do′ = refl

  pathLoss : List Nat → Nat
  pathLoss = JointMatchingSlack.total

  prependCongruence : ∀ local a b → a ≡ b →
    local + a ≡ local + b
  prependCongruence local a b eq = cong (λ t → local + t) eq

  -- Hard evidence is a filter on the same source witness. Neither a
  -- failed speculative filter nor a soft optimum deletes other rows.
  record Admitted {X : Set} (source hard : X → Set) (x : X) : Set where
    constructor admitted
    field
      sourceOK : source x
      hardOK : hard x

  refineHard : ∀ {X : Set} {source hard next : X → Set} {x : X} →
    Admitted source hard x → next x →
    Admitted source (λ y → Σ (hard y) (λ _ → next y)) x
  refineHard (admitted s h) q = admitted s (h , q)


-- Original shared row: local section types, not selected optima.
-- Donor: dashiCORE direct owner alias 17626a7f289de6e55397ffc0ca37267bce672a90.
-- Actual source partition and local incidence checks remain separate.
module SharedOriginalRow (Arm : Set) (Zero One : Arm → Set) where
  data Sections : List Arm → Nat → Set where
    nil : Sections [] 0
    unpaid : ∀ {a as n} → Zero a → Sections as n → Sections (a ∷ as) n
    paid : ∀ {a as n} → One a → Sections as n → Sections (a ∷ as) (suc n)

  zeroSplit : ∀ {a as} → Sections (a ∷ as) 0 → Zero a × Sections as 0
  zeroSplit (unpaid z t) = z , t

  zeroJoin : ∀ {a as} → Zero a × Sections as 0 → Sections (a ∷ as) 0
  zeroJoin (z , t) = unpaid z t

  zeroRoundTrip : ∀ {a as} (s : Sections (a ∷ as) 0) →
    zeroJoin (zeroSplit s) ≡ s
  zeroRoundTrip (unpaid z t) = refl

  zeroReverse : ∀ {a as} (p : Zero a × Sections as 0) →
    zeroSplit (zeroJoin p) ≡ p
  zeroReverse (z , t) = refl

  oneSplit : ∀ {a as} → Sections (a ∷ as) 1 →
    (Zero a × Sections as 1) ⊎ (One a × Sections as 0)
  oneSplit (unpaid z t) = inj₁ (z , t)
  oneSplit (paid o t) = inj₂ (o , t)

  oneJoin : ∀ {a as} →
    (Zero a × Sections as 1) ⊎ (One a × Sections as 0) →
    Sections (a ∷ as) 1
  oneJoin (inj₁ (z , t)) = unpaid z t
  oneJoin (inj₂ (o , t)) = paid o t

  oneRoundTrip : ∀ {a as} (s : Sections (a ∷ as) 1) →
    oneJoin (oneSplit s) ≡ s
  oneRoundTrip (unpaid z t) = refl
  oneRoundTrip (paid o t) = refl

  oneReverse : ∀ {a as}
    (p : (Zero a × Sections as 1) ⊎ (One a × Sections as 0)) →
    oneSplit (oneJoin p) ≡ p
  oneReverse (inj₁ (z , t)) = refl
  oneReverse (inj₂ (o , t)) = refl

  emptyCannotPay : Sections [] 1 → ⊥
  emptyCannotPay ()


-- Recursive original payment boundaries. Each bit is an INTEGER payment,
-- never an F2 cancellation. A double payment has no constructor.
-- Donors: SharedOriginalRow above and direct coefficient owner 17626a7f.
-- The source partition / graph-discovery and physical-cost welds are separate.
module MultiRowPayment where
  data JoinBit : Bool → Bool → Bool → Set where
    neither : JoinBit false false false
    leftOnly : JoinBit true false true
    rightOnly : JoinBit false true true

  noDouble : ∀ {c} → JoinBit true true c → ⊥
  noDouble ()

  bitUnique : ∀ {a b c d} → JoinBit a b c → JoinBit a b d → c ≡ d
  bitUnique neither neither = refl
  bitUnique leftOnly leftOnly = refl
  bitUnique rightOnly rightOnly = refl

  data JoinMask : List Bool → List Bool → List Bool → Set where
    empty : JoinMask [] [] []
    cons : ∀ {a b c as bs cs} → JoinBit a b c →
      JoinMask as bs cs → JoinMask (a ∷ as) (b ∷ bs) (c ∷ cs)

  maskUnique : ∀ {a b c d} → JoinMask a b c → JoinMask a b d → c ≡ d
  maskUnique empty empty = refl
  maskUnique (cons h t) (cons h′ t′) =
    cong₂ _∷_ (bitUnique h h′) (maskUnique t t′)

  -- Sum-product and min-plus consume the same admissible section pair.
  record Compatible {A B : Set}
    (leftPay : A → List Bool) (rightPay : B → List Bool)
    (target : List Bool) : Set where
    constructor compatible
    field
      leftSection : A
      rightSection : B
      disjointPayment : JoinMask (leftPay leftSection) (rightPay rightSection) target

  leftProject : ∀ {A B : Set} {l : A → List Bool} {r : B → List Bool} {s} →
    Compatible l r s → A
  leftProject (compatible a b h) = a

  rightProject : ∀ {A B : Set} {l : A → List Bool} {r : B → List Bool} {s} →
    Compatible l r s → B
  rightProject (compatible a b h) = b


-- BIDI composition acts on original owner slots. The no-double mask
-- law is reused; distinct source edge alternatives may share a residual.
-- This is the pointwise action weld, not a universal cycle-discovery proof.
module DisjointCycleConstituents (Owner Column : Set)
  (old left right : Owner → Column)
  (L R : Owner → Bool)
  (join : Owner → Bool)
  (compat : ∀ i → MultiRowPayment.JoinBit (L i) (R i) (join i)) where

  select : Bool → Column → Column → Column
  select false a b = b
  select true a b = a

  leftThenRight : Owner → Column
  leftThenRight i = select (R i) (right i) (select (L i) (left i) (old i))

  rightThenLeft : Owner → Column
  rightThenLeft i = select (L i) (left i) (select (R i) (right i) (old i))

  commutePoint : ∀ i → leftThenRight i ≡ rightThenLeft i
  commutePoint i with L i | R i | join i | compat i
  ... | false | false | false | MultiRowPayment.neither = refl
  ... | false | false | true | ()
  ... | true | false | false | ()
  ... | true | false | true | MultiRowPayment.leftOnly = refl
  ... | false | true | false | ()
  ... | false | true | true | MultiRowPayment.rightOnly = refl
  ... | true | true | false | ()
  ... | true | true | true | ()

-- Exact neutral-plus-neutral example: counts (2,1,0), moves
-- excess -> intermediate and intermediate -> missing. Both neutral,
-- combined counts (1,1,1) pay the original debt.
module NeutralDebtComposition where
  excess : Nat → Nat
  excess zero = zero
  excess (suc n) = n

  debt3 : Nat → Nat → Nat → Nat
  debt3 a b c = excess a + excess b + excess c

  initialDebt : debt3 2 1 0 ≡ 1
  initialDebt = refl

  firstNeutral : debt3 1 2 0 ≡ debt3 2 1 0
  firstNeutral = refl

  secondNeutral : debt3 2 0 1 ≡ debt3 2 1 0
  secondNeutral = refl

  joinedPaid : debt3 1 1 1 ≡ 0
  joinedPaid = refl


-- Residual-directed unit profile: a simple colour path pays its interior
-- incidence twice, once on each side; endpoint changes remain. Original
-- token grouping, admissible lifts and the physical clock are separate.
module UnitResidualFlow (Colour : Set) where
  data Path : Colour → Colour → Set where
    empty : ∀ {a} → Path a a
    step : ∀ {a b c} → Path b c → Path a c

  departures : ∀ {a b} → Path a b → List Colour
  departures empty = []
  departures (step {a = a} p) = a ∷ departures p

  arrivals : ∀ {a b} → Path a b → List Colour
  arrivals empty = []
  arrivals (step {b = b} p) = b ∷ arrivals p

  -- Pointwise conservation under an arbitrary colour observer.
  mass : (Colour → Nat) → List Colour → Nat
  mass w [] = 0
  mass w (a ∷ as) = w a + mass w as

  endpointBalance : (w : Colour → Nat) → ∀ {a b} (p : Path a b) →
    mass w (departures p) + w b ≡ w a + mass w (arrivals p)
  endpointBalance w empty = trans (+-identityˡ _) (sym (+-identityʳ _))
  endpointBalance w (step {a = a} {b = b} {c = c} p) =
    trans (+-assoc (w a) (mass w (departures p)) (w c))
      (cong (λ z → w a + z) (endpointBalance w p))

-- Terminal cut replay: every original token forced inside the cut must
-- occur inside it under EVERY admitted selection. Count the same tokens
-- rather than introduce independently owned transfer occurrences.
module UnitProfileCut where
  data Included : Bool → Bool → Set where
    no-no : Included false false
    no-yes : Included false true
    yes-yes : Included true true

  data Tokenwise : List Bool → List Bool → Set where
    empty : Tokenwise [] []
    cons : ∀ {a b as bs} → Included a b →
      Tokenwise as bs → Tokenwise (a ∷ as) (b ∷ bs)

  count : List Bool → Nat
  count [] = 0
  count (false ∷ as) = count as
  count (true ∷ as) = suc (count as)

  forcedMassBound : ∀ {a b} → Tokenwise a b → count a ≤ count b
  forcedMassBound empty = z≤n
  forcedMassBound (cons no-no h) = forcedMassBound h
  forcedMassBound (cons no-yes h) = ≤-step (forcedMassBound h)
  forcedMassBound (cons yes-yes h) = s≤s (forcedMassBound h)


-- Collective activation seam, not a paint-only seam.
-- Donors: Dialectic27ThreeColourPantsSeamExact (9f1bbba7),
-- TSFVOriginalHiddenHistoryFiltrationWeldExact (9f1bbba7),
-- PNPF3CollectiveNormalExact, and MultiRowPayment above.
-- One original right owner receives its staying slot or predecessor's
-- advancing slot, exactly once. The common activation is forced by
-- this payment condition, not assumed from the colour residual.
module CollectiveActivationSeam where
  stay : Bool → Bool
  stay false = true
  stay true = false

  exactRightPayment :
    ∀ {own predecessor} →
    MultiRowPayment.JoinBit (stay own) predecessor true →
    own ≡ predecessor
  exactRightPayment {false} {false} MultiRowPayment.leftOnly = refl
  exactRightPayment {false} {true} ()
  exactRightPayment {true} {false} ()
  exactRightPayment {true} {true} MultiRowPayment.rightOnly = refl

  data Chain : Bool → Bool → Set where
    nil : ∀ {a} → Chain a a
    cons : ∀ {a b c} →
      MultiRowPayment.JoinBit (stay a) b true →
      Chain b c → Chain a c

  sharedActivation : ∀ {a b} → Chain a b → a ≡ b
  sharedActivation nil = refl
  sharedActivation (cons h t) =
    trans (exactRightPayment h) (sharedActivation t)

-- The TSFV-style forward observation and terminal restriction must
-- refer to the SAME original alternative, not independently selected
-- witnesses. This is a computational fibre restriction, no physical
-- time-reversal or quantum assertion.
module CollectiveTwoBoundary (Original PairBoundary ColourBoundary : Set)
  (pairRead : Original → PairBoundary)
  (colourRead : Original → ColourBoundary) where

  Complete : (p : PairBoundary) (c : ColourBoundary) → Original → Set
  Complete p c x = (pairRead x ≡ p) × (colourRead x ≡ c)

  backwardRefinesForward :
    ∀ p c → Bidi.FibreRefines (Complete p c) (λ x → pairRead x ≡ p)
  backwardRefinesForward p c x h = proj₁ h

  forwardRefinesBackward :
    ∀ p c → Bidi.FibreRefines (Complete p c) (λ x → colourRead x ≡ c)
  forwardRefinesBackward p c x h = proj₂ h



-- Same-source signed Hall incidence. Reuse UnitProfileCut and the original
-- no-double payment owner. Hall (1935), On Representatives of Subsets,
-- doi:10.1112/jlms/s1-10.37.26; source boundary: finite matching theorem.
-- DASHI extension: a whole mode owns both observations. The list masks
-- are original slot occurrences, not independently selectable transfers.
-- Actual graph compilation, SCC algorithm, and whole-machine bound are
-- separate obligations. Source-written, kernel not yet executed.
module CollectiveSignedHall where
  open UnitProfileCut using (Tokenwise; count; forcedMassBound)

  hallBound : ∀ {forced actual cap} →
    Tokenwise forced actual → count actual ≤ cap → count forced ≤ cap
  hallBound h b = ≤-trans (forcedMassBound h) b

  forcedUpper : ∀ {forced actual} →
    Tokenwise forced actual → count actual ≡ 1 → count forced ≤ 1
  forcedUpper {forced} f paid =
    subst (λ n → count forced ≤ n) paid (forcedMassBound f)

  possibleLower : ∀ {actual possible} →
    Tokenwise actual possible → count actual ≡ 1 → 1 ≤ count possible
  possibleLower {possible = possible} p paid =
    subst (λ n → n ≤ count possible) paid (forcedMassBound p)

  equalIncidenceExact : ∀ {forced actual possible} →
    Tokenwise forced actual → Tokenwise actual possible →
    count forced ≡ count possible → count actual ≡ 1 →
    count forced ≡ 1
  equalIncidenceExact f p same paid =
    ≤-antisym (forcedUpper f paid)
      (subst (λ n → 1 ≤ n) (sym same) (possibleLower p paid))

  collisionExcluded : ∀ {a b c} →
    MultiRowPayment.JoinBit a b c → a ≡ true → b ≡ true → ⊥
  collisionExcluded h refl refl = MultiRowPayment.noDouble h



-- Joint F3-normal / integer Hall min-plus trace, 13 December 2026.
-- Same-source CollectiveSignedHall and existing BIDI residual owner.
-- A state is a position and retained syndrome; a transition has the
-- integer Hall payment of one original Boolean choice. This proves
-- the lower-bound/exclusion invariant from certified local transitions.
-- The actual F3 table compilation, attainment/completeness and physical
-- clock refinement are separate; source-written, kernel unrun.
module JointNormalHallTrace (State : Set)
  (start : State)
  (Edge : State → State → Nat → Set)
  (lower : State → Nat)
  (startBound : lower start ≤ 0)
  (stepBound : ∀ {u v cost} → Edge u v cost →
    lower v ≤ lower u + cost) where

  data Trace : State → Nat → Set where
    origin : Trace start 0
    extend : ∀ {u v paid cost} →
      Trace u paid → Edge u v cost → Trace v (paid + cost)

  lowerAlong : ∀ {v paid} → Trace v paid → lower v ≤ paid
  lowerAlong origin = startBound
  lowerAlong (extend t e) =
    ≤-trans (stepBound e) (+-mono-≤ (lowerAlong t) ≤-refl)

  exclude : ∀ {v paid cap} →
    (lower v ≤ cap → ⊥) → Trace v paid → paid ≤ cap → ⊥
  exclude no t h = no (≤-trans (lowerAlong t) h)



-- Productive local section transport from the original blocker fibre.
-- LILA donor: dashiCORE 3e890a516a55, x369_junction_learning.rs
-- compatible join and retained separator traceback. Here the replacement
-- need not be injective, unique or the only admitted polarity.
-- The source compiler must exhibit a repair on EVERY possible blocker
-- tuple, with the same integer-payment footprint. This module proves
-- exterior compatibility is preserved by that certified repair, not
-- universal affordable discovery or the executable compiler.
module OriginalBlockerSectionTransport (Exterior Parent Child : Set)
  (exteriorPay : Exterior → List Bool)
  (parentPay : Parent → List Bool)
  (childPay : Child → List Bool)
  (target : List Bool)
  (repair : Parent → Child)
  (samePay : ∀ p → childPay (repair p) ≡ parentPay p) where

  ParentSection : Set
  ParentSection = MultiRowPayment.Compatible exteriorPay parentPay target

  ChildSection : Set
  ChildSection = MultiRowPayment.Compatible exteriorPay childPay target

  reopen : ParentSection → ChildSection
  reopen (MultiRowPayment.compatible e p h) =
    MultiRowPayment.compatible e (repair p)
      (subst (λ m → MultiRowPayment.JoinMask (exteriorPay e) m target)
        (sym (samePay p)) h)



-- Coherent inhabitation in the admissible original exterior contexts.
-- Reuses the typed GlobalSection / matched pants interface distinction
-- (TypedHyperfabricCore, TypedHyperfabricPantsGluingBridgeExact,
-- GlobalAmbiguityBoundary) and OriginalBlockerSectionTransport above.
-- A regional profile may omit a signature only when its exterior
-- cannot be inhabited. No uniqueness or universal discovery claimed.
module ContextualSectionTransport (Boundary : Set)
  (Parent Child Exterior : Boundary → Set) where

  record ParentSection : Set where
    constructor parentSection
    field
      seam : Boundary
      local : Parent seam
      exterior : Exterior seam

  record ChildSection : Set where
    constructor childSection
    field
      seam : Boundary
      local : Child seam
      exterior : Exterior seam

  reopen :
    (∀ s → Parent s → Child s ⊎ (Exterior s → ⊥)) →
    ParentSection → ChildSection
  reopen certify (parentSection s p e) with certify s p
  ... | inj₁ q = childSection s q e
  ... | inj₂ no = ⊥-elim (no e)

  -- The receiver need not decide every context, count all witnesses,
  -- or prove that the other child is empty.
  reopenAdmissible :
    (∀ s → Exterior s → Parent s → Child s) →
    ParentSection → ChildSection
  reopenAdmissible repair (parentSection s p e) =
    childSection s (repair s e p) e



-- Same original exterior member cannot complete two distinct payments.
-- A continuation quotient must preserve existence by a constructive
-- lift, not identify the original exterior selections literally.
module OriginalExteriorSignature (Boundary Exterior : Set)
  (completedAt : Exterior → Boundary) where

  sameSignature : ∀ {s t e} →
    completedAt e ≡ s → completedAt e ≡ t → s ≡ t
  sameSignature p q = trans (sym p) q

-- Ordered reduced diagram semantics (original row order supplied by the
-- compiler). A zero-suppression node with no high members is equivalent
-- to its low branch. No universal diagram-size or compiler proof here.
module SymbolicPaymentFamily where

  data Diagram : Set where
    emptyFamily : Diagram
    emptyPayment : Diagram
    branch : Nat → Diagram → Diagram → Diagram

  data Member : Diagram → List Nat → Set where
    unitPayment : Member emptyPayment []
    skipRow : ∀ {r lo hi s} →
      Member lo s → Member (branch r lo hi) s
    takeRow : ∀ {r lo hi s} →
      Member hi s → Member (branch r lo hi) (r ∷ s)

  suppress : ∀ {r lo s} →
    Member (branch r lo emptyFamily) s → Member lo s
  suppress (skipRow p) = p
  suppress (takeRow ())

  unsuppress : ∀ {r lo s} →
    Member lo s → Member (branch r lo emptyFamily) s
  unsuppress p = skipRow p

-- Root equality is useful ONLY with the actual image compiler and
-- original constructive traceback receipts. Contextual root equality
-- then yields the existing same-seam productive transport.
module SymbolicContextualReceipt (Boundary Root : Set)
  (Parent Child Exterior : Boundary → Set)
  (decode : Root → Boundary → Set)
  (parentRoot childRoot : Root)
  (encode : ∀ s → Parent s → Exterior s → decode parentRoot s)
  (reopenChild : ∀ s → decode childRoot s → Child s) where

  contextualReopen : parentRoot ≡ childRoot →
    ∀ s → Exterior s → Parent s → Child s
  contextualReopen eq s e p =
    reopenChild s (subst (λ r → decode r s) eq (encode s p e))



-- Pull a predicate back into an existing ranked chart. The address
-- carrier is independent of reachability and the query; no enumeration
-- of the ambient carrier or uniform cheap search is asserted.
-- Donors: HyperfabricDenseContinuationRankExact, RecursiveRadixHypervoxel,
-- PredicatePullbackLatticeExact, StratifiedResolutionTowerExact.
module RankedAmbientFibrePull (Address Original : Set)
  (decode : Address → Original)
  (encode : Original → Address)
  (decodeEncode : ∀ x → decode (encode x) ≡ x)
  (encodeDecode : ∀ i → encode (decode i) ≡ i) where

  Pulled : (Original → Set) → Set
  Pulled P = Σ Address (λ i → P (decode i))

  Source : (Original → Set) → Set
  Source P = Σ Original P

  toSource : ∀ {P} → Pulled P → Source P
  toSource (i , h) = decode i , h

  toAddress : ∀ {P} → Source P → Pulled P
  toAddress {P} (x , h) =
    encode x , subst P (sym (decodeEncode x)) h

  sourceValueRoundTrip : ∀ {P} (s : Source P) →
    proj₁ (toSource {P = P} (toAddress {P = P} s)) ≡ proj₁ s
  sourceValueRoundTrip {P} (x , h) = decodeEncode x

  addressValueRoundTrip : ∀ {P} (s : Pulled P) →
    proj₁ (toAddress {P = P} (toSource {P = P} s)) ≡ proj₁ s
  addressValueRoundTrip {P} (i , h) = encodeDecode i

  pullTogether : ∀ {P Q : Original → Set} →
    Pulled (λ x → P x × Q x) → Pulled P × Pulled Q
  pullTogether (i , p , q) = (i , p) , (i , q)

  -- Keep the SAME original address when joining independently queried
  -- predicates. Two unrelated witnesses are not a common inhabitant.
  joinAt : ∀ {P Q : Original → Set} (i : Address) →
    P (decode i) → Q (decode i) → Pulled (λ x → P x × Q x)
  joinAt i p q = i , p , q



-- Source-factor region transport. The seam is the product of the
-- original shared row payments and the local free-weight payment.
-- Replacing a local section must preserve that SAME seam, not merely
-- the existence/count of an unrelated local section.
module CollectiveFactorPaymentTransport (Local Exterior Signature : Set)
  (signature : Local → Signature)
  (Parent Child : Local → Set)
  (Compatible : Signature → Exterior → Set) where

  ParentPoint : Set
  ParentPoint = Σ Local (λ l → Parent l × Σ Exterior (Compatible (signature l)))

  ChildPoint : Set
  ChildPoint = Σ Local (λ l → Child l × Σ Exterior (Compatible (signature l)))

  LocalRepair : Set
  LocalRepair = ∀ l → Parent l →
    Σ Local (λ q → Child q × (signature q ≡ signature l))

  transport : LocalRepair → ParentPoint → ChildPoint
  transport repair (l , p , e , h) with repair l p
  ... | q , child , same =
    q , child , e , subst (λ s → Compatible s e) (sym same) h

  parentExterior : ParentPoint → Exterior
  parentExterior (l , p , e , h) = e

  childExterior : ChildPoint → Exterior
  childExterior (l , p , e , h) = e

  exteriorPreserved : (repair : LocalRepair) (p : ParentPoint) →
    childExterior (transport repair p) ≡ parentExterior p
  exteriorPreserved repair (l , p , e , h) with repair l p
  ... | q , child , same = refl

-- Integer residual expressed as two natural payments.
-- A factor swap affects a given original row by +1, -1 or 0.
-- A missing payment demands at least one positive remaining move;
-- an excess demands at least one negative remaining move.
-- This is a necessary-sign lemma, not a bounded-distance or clock
-- theorem for the whole original problem.
module SignedFactorDemand where

  data Sign : Set where
    plus minus neutral : Sign

  positiveCount : List Sign → Nat
  positiveCount [] = zero
  positiveCount (plus ∷ xs) = suc (positiveCount xs)
  positiveCount (minus ∷ xs) = positiveCount xs
  positiveCount (neutral ∷ xs) = positiveCount xs

  negativeCount : List Sign → Nat
  negativeCount [] = zero
  negativeCount (minus ∷ xs) = suc (negativeCount xs)
  negativeCount (plus ∷ xs) = negativeCount xs
  negativeCount (neutral ∷ xs) = negativeCount xs

  data HasPlus : List Sign → Set where
    plusHere : ∀ {xs} → HasPlus (plus ∷ xs)
    plusThere : ∀ {x xs} → HasPlus xs → HasPlus (x ∷ xs)

  data HasMinus : List Sign → Set where
    minusHere : ∀ {xs} → HasMinus (minus ∷ xs)
    minusThere : ∀ {x xs} → HasMinus xs → HasMinus (x ∷ xs)

  positivePresent : (xs : List Sign) → zero < positiveCount xs → HasPlus xs
  positivePresent [] ()
  positivePresent (plus ∷ xs) h = plusHere
  positivePresent (minus ∷ xs) h = plusThere (positivePresent xs h)
  positivePresent (neutral ∷ xs) h = plusThere (positivePresent xs h)

  negativePresent : (xs : List Sign) → zero < negativeCount xs → HasMinus xs
  negativePresent [] ()
  negativePresent (minus ∷ xs) h = minusHere
  negativePresent (plus ∷ xs) h = minusThere (negativePresent xs h)
  negativePresent (neutral ∷ xs) h = minusThere (negativePresent xs h)

  paymentDemand : ∀ {have want p n : Nat} →
    have < want → have + p ≡ want + n → zero < p
  paymentDemand {have} {want} {zero} {n} lt balance =
    ⊥-elim (<-irrefl refl
      (<-≤-trans lt
        (subst (want ≤_)
          (sym (trans (sym (+-identityʳ have)) balance))
          (m≤m+n want n))))
  paymentDemand {p = suc p} lt balance = s≤s z≤n

  missingNeedsPlus : ∀ {have want : Nat} (moves : List Sign) →
    have < want →
    have + positiveCount moves ≡ want + negativeCount moves →
    HasPlus moves
  missingNeedsPlus moves lt balance =
    positivePresent moves (paymentDemand lt balance)

  excessNeedsMinus : ∀ {have want : Nat} (moves : List Sign) →
    want < have →
    have + positiveCount moves ≡ want + negativeCount moves →
    HasMinus moves
  excessNeedsMinus moves lt balance =
    negativePresent moves (paymentDemand lt (sym balance))



-- Classical min-plus separator dominance (Dechter, Bucket elimination,
-- Artificial Intelligence 113 (1999), doi:10.1016/S0004-3702(99)00059-4).
-- DASHI specialization: the same original seam permits replacement
-- with the cheaper original trace, retaining exactly the same exterior.
-- Native donor: dashiCORE 3e890a516a55 x369_junction_learning.rs.
module CollectiveMinPlusDominance (Local Exterior Key : Set)
  (key : Local → Key)
  (localCost : Local → Nat)
  (exteriorCost : Exterior → Nat)
  (Compatible : Key → Exterior → Set) where

  record Dominates (cheap expensive : Local) : Set where
    constructor dominance
    field
      sameKey : key cheap ≡ key expensive
      costBound : localCost cheap ≤ localCost expensive

  replaceTrace : ∀ {cheap expensive} →
    Dominates cheap expensive →
    (e : Exterior) →
    Compatible (key expensive) e →
    Compatible (key cheap) e
  replaceTrace d e p =
    subst (λ k → Compatible k e) (sym (Dominates.sameKey d)) p

  jointCostBound : ∀ {cheap expensive} →
    Dominates cheap expensive → (e : Exterior) →
    localCost cheap + exteriorCost e ≤
    localCost expensive + exteriorCost e
  jointCostBound d e = +-mono-≤ (Dominates.costBound d) ≤-refl

  contractOrderCost : ∀ (a b c : Nat) →
    (a + b) + c ≡ a + (b + c)
  contractOrderCost = +-assoc

-- Exact regional refutation is scoped to its retained selected exterior.
-- A core is an explicit assumption family; a global witness must violate
-- at least one of its assumptions (constructive negation, no choice of
-- violating coordinate without a finite decision procedure).
module ExteriorAssumptionCore (Original Assumption : Set)
  (Valid : Original → Set)
  (Holds : Original → Assumption → Set) where

  All : Original → List Assumption → Set
  All x [] = ⊤
  All x (a ∷ as) = Holds x a × All x as

  Core : List Assumption → Set
  Core as = ∀ x → Valid x → All x as → ⊥

  refutesExtension : ∀ {as bs} →
    (∀ x → All x bs → All x as) →
    Core as → Core bs
  refutesExtension retain core x valid pins =
    core x valid (retain x pins)



-- Bipartite optimum phase relation, after the classical König
-- matching/cover certificate. Source: D. König, Gráfok és mátrixok
-- (1931), translation arXiv:2009.03780; A. L. Dulmage and
-- N. S. Mendelsohn, Coverings of Bipartite Graphs (1958),
-- doi:10.4153/CJM-1958-052-0. DASHI original-column phase pulling.
-- The compiler's reachability and matching receipts remain separate.
module BidiClosedPhase (V : Set) (Edge : V → V → Set)
  (Positive Negative : V → Set)
  (positiveForward : ∀ {u v} → Edge u v → Positive u → Positive v)
  (negativeBackward : ∀ {u v} → Edge u v → Negative v → Negative u)
  (separate : ∀ v → Positive v → Negative v → ⊥)
  (positive? : ∀ v → Positive v ⊎ (Positive v → ⊥)) where

  phase : V → Bool
  phase v with positive? v
  ... | inj₁ p = true
  ... | inj₂ np = false

  positiveTrue : ∀ v → Positive v → phase v ≡ true
  positiveTrue v p with positive? v
  ... | inj₁ q = refl
  ... | inj₂ np = ⊥-elim (np p)

  truePositive : ∀ v → phase v ≡ true → Positive v
  truePositive v eq with positive? v
  ... | inj₁ p = p
  ... | inj₂ np with eq
  ...   | ()

  negativeFalse : ∀ v → Negative v → phase v ≡ false
  negativeFalse v n with positive? v
  ... | inj₁ p = ⊥-elim (separate v p n)
  ... | inj₂ np = refl

  implication : ∀ {u v} → Edge u v →
    phase u ≡ true → phase v ≡ true
  implication {u} {v} edge h =
    positiveTrue v (positiveForward edge (truePositive u h))

-- A union of two closed positive/negative demands is safe precisely
-- when both internal and both cross intersections are empty. This is
-- the constructive seam lemma used by outside-column pair pulling.
module BidiDemandUnion (V : Set)
  (P₁ N₁ P₂ N₂ : V → Set)
  (own₁ : ∀ v → P₁ v → N₁ v → ⊥)
  (own₂ : ∀ v → P₂ v → N₂ v → ⊥)
  (cross₁₂ : ∀ v → P₁ v → N₂ v → ⊥)
  (cross₂₁ : ∀ v → P₂ v → N₁ v → ⊥) where

  unionSeparate : ∀ v → P₁ v ⊎ P₂ v → N₁ v ⊎ N₂ v → ⊥
  unionSeparate v (inj₁ p) (inj₁ n) = own₁ v p n
  unionSeparate v (inj₁ p) (inj₂ n) = cross₁₂ v p n
  unionSeparate v (inj₂ p) (inj₁ n) = cross₂₁ v p n
  unionSeparate v (inj₂ p) (inj₂ n) = own₂ v p n



-- Original known-boundary trialectic specialization. Reuse the
-- TypedHyperfabricPantsGluingBridgeExact and retained packet owners as
-- conceptual donors; no canonical BranchChannel InterfaceMatch is
-- manufactured from a row-payment equality. The source interpretation,
-- original paths, and destination admission remain explicit.
module TrialecticKnownBoundary
  (Left Right Meet LeftKey RightKey Destination : Set)
  (observeLeft : Left → LeftKey)
  (observeRight : Right → RightKey)
  (demandLeft : Meet → LeftKey)
  (demandRight : Meet → RightKey)
  (synthesize : (m : Meet) → (l : Left) → (r : Right) →
    observeLeft l ≡ demandLeft m →
    observeRight r ≡ demandRight m → Destination) where

  LeftFibre : Meet → Set
  LeftFibre m = Σ Left (λ l → observeLeft l ≡ demandLeft m)

  RightFibre : Meet → Set
  RightFibre m = Σ Right (λ r → observeRight r ≡ demandRight m)

  Joined : Meet → Set
  Joined m = LeftFibre m × RightFibre m

  AllMeets : Set
  AllMeets = Σ Meet Joined

  destination : (m : Meet) → Joined m → Destination
  destination m ((l , p) , (r , q)) = synthesize m l r p q

  reopenLeft : ∀ {m} → Joined m → LeftFibre m
  reopenLeft = proj₁

  reopenRight : ∀ {m} → Joined m → RightFibre m
  reopenRight = proj₂

  joinAt : (m : Meet) → LeftFibre m → RightFibre m → AllMeets
  joinAt m l r = m , l , r

-- Each internally disjoint original packing has at most one owner
-- per row and each original column has a representative row. Its
-- payment observation has an exact, checked predecessor. An arbitrary
-- row vector is NOT silently promoted to a local selection.
module OriginalPackingPredecessor (Column Row : Set) where
  open import Agda.Builtin.Maybe using (Maybe; just; nothing)

  module Scoped (owner : Row → Maybe Column) (anchor : Column → Row)
    (anchorOwner : ∀ c → owner (anchor c) ≡ just c) where

    observe : (Column → Bool) → Row → Bool
    observe x r with owner r
    ... | nothing = false
    ... | just c = x c

    pull : (Row → Bool) → Column → Bool
    pull p c = p (anchor c)

    pullObserve : (x : Column → Bool) (c : Column) →
      pull (observe x) c ≡ x c
    pullObserve x c rewrite anchorOwner c = refl

    Admitted : (Row → Bool) → Set
    Admitted p = ∀ r → observe (pull p) r ≡ p r

    predecessor : (p : Row → Bool) → Admitted p →
      Σ (Column → Bool) (λ x → ∀ r → observe x r ≡ p r)
    predecessor p h = pull p , h

-- Exact original row payments after gluing. Zero residual and zero
-- change are different types; neither is a wildcard or unknown trit.
module TrialecticRowReceipt where

  bit : Bool → Nat
  bit false = zero
  bit true = suc zero

  data Paid : Bool → Bool → Bool → Set where
    byLeft : Paid true false false
    byMeet : Paid false true false
    byRight : Paid false false true

  exactOne : ∀ {l m r} → Paid l m r →
    (bit l + bit m) + bit r ≡ suc zero
  exactOne byLeft = refl
  exactOne byMeet = refl
  exactOne byRight = refl

  data DisjointMode : Bool → Bool → Bool → Set where
    unpaid : DisjointMode false false false
    paid : ∀ {l m r} → Paid l m r → DisjointMode l m r

  residual : ∀ {l m r} → DisjointMode l m r → Bool
  residual unpaid = true
  residual (paid p) = false

  data Sign : Set where
    minus zeroChange plus : Sign

  difference : Bool → Bool → Sign
  difference false false = zeroChange
  difference false true = plus
  difference true false = minus
  difference true true = zeroChange

  neutralPreserves : ∀ b → difference b b ≡ zeroChange
  neutralPreserves false = refl
  neutralPreserves true = refl

  zeroResidualNotZeroChange :
    (residual (paid byLeft) ≡ false) ×
    (difference false true ≡ plus)
  zeroResidualNotZeroChange = refl , refl

-- A zero affine quotient residual only authorizes a coarse candidate.
-- The fine Boolean predecessor must be independently supplied.
module TrialecticQuotientGuard (Boundary Quotient : Set)
  (project : Boundary → Quotient)
  (Coarse : Quotient → Set)
  (Fine : Boundary → Set)
  (sound : ∀ b → Fine b → Coarse (project b)) where

  projected : (b : Boundary) → Fine b → Coarse (project b)
  projected = sound

  guarded : (b : Boundary) → Fine b →
    Σ Boundary Fine
  guarded b h = b , h

  rejectedZero : (b : Boundary) → Coarse (project b) →
    (Fine b → ⊥) → Fine b → ⊥
  rejectedZero b q refuse = refuse

-- Failure at a known boundary can be restricted to an explicit set
-- of original row requirements. Any actual later lift cannot agree
-- on all of those requirements. Finite support lookup belongs to the
-- executable receiver, not to this generic logical implication.
module KnownBoundaryFailureCore (Row : Set)
  (Valid : (Row → Bool) → Set) where

  Agree : (Row → Bool) → (Row → Bool) → List Row → Set
  Agree p q [] = ⊤
  Agree p q (r ∷ rs) = (p r ≡ q r) × Agree p q rs

  Core : (Row → Bool) → List Row → Set
  Core p rs = ∀ q → Agree p q rs → Valid q → ⊥

  mustChange : ∀ {p rs} → Core p rs →
    (q : Row → Bool) → Valid q → Agree p q rs → ⊥
  mustChange core q valid same = core q same valid


-- Domain-specific cube guard contraction. The canonical address join
-- is reused, not redefined. An observed value alone is not sufficient
-- to assert the exact original parent and residual address.
module PNPCubeAddressJoin where

  exactAddress :
    ∀ {rank coarseDepth fineDepth}
    (a b : CubeAddress.TernaryAddress rank coarseDepth)
    (u v : CubeAddress.AddressSuffix rank fineDepth) →
    a ≡ b → u ≡ v →
    CubeAddress.joinAddress a u ≡ CubeAddress.joinAddress b v
  exactAddress = AdmissibleJoin.fineAgreement

-- The three-coordinate cell (incoming residue, term, outgoing
-- residue) has a deterministic outgoing coordinate. Splitting a
-- long form into these cells neither invents nor loses endpoints.
module CubeResidualChain (Trit : Set) (step : Trit → Trit → Trit) where

  evaluate : Trit → List Trit → Trit
  evaluate s [] = s
  evaluate s (x ∷ xs) = evaluate (step s x) xs

  data Path : Trit → List Trit → Trit → Set where
    finished : ∀ s → Path s [] s
    cell : ∀ {s x xs t} →
      Path (step s x) xs t → Path s (x ∷ xs) t

  construct : (s : Trit) → (xs : List Trit) →
    Path s xs (evaluate s xs)
  construct s [] = finished s
  construct s (x ∷ xs) = cell (construct (step s x) xs)

  endpoint : ∀ {s xs t} → Path s xs t → evaluate s xs ≡ t
  endpoint (finished s) = refl
  endpoint (cell p) = endpoint p

  uniqueEndpoint : ∀ {s xs t u} →
    Path s xs t → Path s xs u → t ≡ u
  uniqueEndpoint p q = trans (sym (endpoint p)) (endpoint q)

-- Original guard owners are disjoint (supplied by the compiler);
-- shared coordinates are an interface, not another payment owner.
module GuardedFaceJoin (Left Right Interface : Set)
  (leftFace : Left → Interface) (rightFace : Right → Interface)
  (leftWeight : Left → Nat) (rightWeight : Right → Nat)
  (LeftAdmitted : Left → Set) (RightAdmitted : Right → Set) where

  record Joined : Set where
    constructor join
    field
      leftPath : Left
      rightPath : Right
      sameFace : leftFace leftPath ≡ rightFace rightPath
      leftGuard : LeftAdmitted leftPath
      rightGuard : RightAdmitted rightPath

  weight : Joined → Nat
  weight j = leftWeight (Joined.leftPath j) +
             rightWeight (Joined.rightPath j)

  reopen : (j : Joined) →
    Σ Left (λ l → Σ Right (λ r →
      (leftFace l ≡ rightFace r) ×
      (LeftAdmitted l × RightAdmitted r)))
  reopen (join l r e p q) = l , r , e , p , q

  reconstruct : (j : Joined) →
    weight j ≡ leftWeight (Joined.leftPath j) +
               rightWeight (Joined.rightPath j)
  reconstruct j = refl
