module DASHI.Philosophy.NonginKinshipCompositionExact where

-- Johl Brown / DASHI, ChatGPT-assisted, 2026-12-13.
-- Original nongin 1+1 / 3=(1+1)+1 readings and the existing three-role
-- FamilyDecimalMonsterCrossPollination owner motivate these structural tests.
-- No normative family form, empirical relationship outcome, or cultural
-- authority follows. See NonginKinshipComposition20261213.md.

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat)
open import Data.Empty using (⊥)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Foundations.FamilyDecimalMonsterCrossPollination as Family
import DASHI.Philosophy.NonginRetainedCompletionSeamExact as N
import DASHI.Philosophy.TopologyChangeCriteria as Top
import DASHI.Reasoning.CoherentUniversalInhabitationExact as U
import DASHI.Reasoning.CoherentRetainedPacketExact as Packet
import DASHI.Reasoning.ZetaRetainedPacketExact as Z
import DASHI.Algebra.TriadicDepthOneCharacters as Phase
open import Data.Product using (Σ)
open import Agda.Builtin.Unit using (⊤; tt)
open U using (stay; step)

------------------------------------------------------------------------
-- The original three-role chart is a local role assignment, NOT three
-- necessarily distinct people and not a complete family ontology.
------------------------------------------------------------------------
record SupportChart (Person : Set) : Set where
  constructor chart
  field
    personAt : Family.FamilyRole → Person

open SupportChart public

twoSupportChart : ∀ {Person : Set} → Person → Person → Person → SupportChart Person
twoSupportChart a b c = chart (λ
  { Family.parentRoleA → a
  ; Family.parentRoleB → b
  ; Family.childRole → c })

------------------------------------------------------------------------
-- Shared identity gluing: S is the explicitly identified overlap.
-- L and R are the remaining distinct people. No inferred name matching.
-- This is the split-inclusion pushout, with pointwise universal property.
------------------------------------------------------------------------
module SharedUnion (S L R : Set) where

  data Person : Set where
    shared : S → Person
    leftOnly : L → Person
    rightOnly : R → Person

  includeL : S ⊎ L → Person
  includeL (inj₁ s) = shared s
  includeL (inj₂ l) = leftOnly l

  includeR : S ⊎ R → Person
  includeR (inj₁ s) = shared s
  includeR (inj₂ r) = rightOnly r

  overlapMatches : (s : S) → includeL (inj₁ s) ≡ includeR (inj₁ s)
  overlapMatches s = refl

  mediate : ∀ {X : Set} → (S ⊎ L → X) → (S ⊎ R → X) → Person → X
  mediate f g (shared s) = f (inj₁ s)
  mediate f g (leftOnly l) = f (inj₂ l)
  mediate f g (rightOnly r) = g (inj₂ r)

  leftLaw : ∀ {X : Set} (f : S ⊎ L → X) (g : S ⊎ R → X) (x : S ⊎ L) →
    mediate f g (includeL x) ≡ f x
  leftLaw f g (inj₁ s) = refl
  leftLaw f g (inj₂ l) = refl

  rightLaw : ∀ {X : Set} (f : S ⊎ L → X) (g : S ⊎ R → X) →
    ((s : S) → f (inj₁ s) ≡ g (inj₁ s)) →
    (x : S ⊎ R) → mediate f g (includeR x) ≡ g x
  rightLaw f g agree (inj₁ s) = agree s
  rightLaw f g agree (inj₂ r) = refl

  uniqueAt : ∀ {X : Set} (f : S ⊎ L → X) (g : S ⊎ R → X)
    (h : Person → X) →
    ((x : S ⊎ L) → h (includeL x) ≡ f x) →
    ((x : S ⊎ R) → h (includeR x) ≡ g x) →
    (p : Person) → h p ≡ mediate f g p
  uniqueAt f g h l r (shared s) = l (inj₁ s)
  uniqueAt f g h l r (leftOnly x) = l (inj₂ x)
  uniqueAt f g h l r (rightOnly x) = r (inj₂ x)

  -- Exact reconstruction of both source role assignments after gluing.
  -- A local chart uses the appropriate injection, not a new person.
  leftDistinct : (x y : S ⊎ L) → includeL x ≡ includeL y → x ≡ y
  leftDistinct (inj₁ s) (inj₁ t) refl = refl
  leftDistinct (inj₁ s) (inj₂ l) ()
  leftDistinct (inj₂ l) (inj₁ s) ()
  leftDistinct (inj₂ l) (inj₂ m) refl = refl

  rightDistinct : (x y : S ⊎ R) → includeR x ≡ includeR y → x ≡ y
  rightDistinct (inj₁ s) (inj₁ t) refl = refl
  rightDistinct (inj₁ s) (inj₂ r) ()
  rightDistinct (inj₂ r) (inj₁ s) ()
  rightDistinct (inj₂ r) (inj₂ t) refl = refl

data SupportPerson : Set where supportA supportB : SupportPerson
data FirstChild : Set where firstChild : FirstChild
data SecondChild : Set where secondChild : SecondChild

module Siblings = SharedUnion SupportPerson FirstChild SecondChild

siblingOne siblingTwo : SupportChart Siblings.Person
siblingOne = twoSupportChart (Siblings.shared supportA)
  (Siblings.shared supportB) (Siblings.leftOnly firstChild)
siblingTwo = twoSupportChart (Siblings.shared supportA)
  (Siblings.shared supportB) (Siblings.rightOnly secondChild)

sharedFirstSupport : personAt siblingOne Family.parentRoleA ≡ personAt siblingTwo Family.parentRoleA
sharedFirstSupport = refl

sharedSecondSupport : personAt siblingOne Family.parentRoleB ≡ personAt siblingTwo Family.parentRoleB
sharedSecondSupport = refl

siblingsRemainDistinct :
  personAt siblingOne Family.childRole ≡ personAt siblingTwo Family.childRole → ⊥
siblingsRemainDistinct ()

------------------------------------------------------------------------
-- Generic grammar extension: two disjoint source networks plus an
-- explicitly admitted relation. It preserves old paths and generates
-- previously impossible cross-network paths. This is graph reachability,
-- not a claim of change of arbitrary topological spaces.
------------------------------------------------------------------------
Path : ∀ {P : Set} → (P → P → Set) → P → P → Set
Path = U.TransportPath

append : ∀ {P : Set} {E : P → P → Set} {p q r} →
  Path E p q → Path E q r → Path E p r
append = U.appendPath

module JoinNetworks {L R : Set} (EL : L → L → Set) (ER : R → R → Set)
    (l : L) (r : R) (Admission : Set) where

  data Old : L ⊎ R → L ⊎ R → Set where
    oldL : ∀ {x y} → EL x y → Old (inj₁ x) (inj₁ y)
    oldR : ∀ {x y} → ER x y → Old (inj₂ x) (inj₂ y)

  data New : L ⊎ R → L ⊎ R → Set where
    retained : ∀ {x y} → Old x y → New x y
    partnerLR : Admission → New (inj₁ l) (inj₂ r)
    partnerRL : Admission → New (inj₂ r) (inj₁ l)

  side : L ⊎ R → Bool
  side (inj₁ _) = false
  side (inj₂ _) = true

  oldSide : ∀ {x y} → Old x y → side x ≡ side y
  oldSide (oldL e) = refl
  oldSide (oldR e) = refl

  oldPathSide : ∀ {x y} → Path Old x y → side x ≡ side y
  oldPathSide stay = refl
  oldPathSide (step e p) = trans (oldSide e) (oldPathSide p)

  falseNotTrue : false ≡ true → ⊥
  falseNotTrue ()

  noOldCross : (x : L) (y : R) → Path Old (inj₁ x) (inj₂ y) → ⊥
  noOldCross x y p = falseNotTrue (oldPathSide p)

  retainPath : ∀ {x y} → Path Old x y → Path New x y
  retainPath stay = stay
  retainPath (step e p) = step (retained e) (retainPath p)

  leftPath : ∀ {x y} → Path EL x y → Path Old (inj₁ x) (inj₁ y)
  leftPath stay = stay
  leftPath (step e p) = step (oldL e) (leftPath p)

  rightPath : ∀ {x y} → Path ER x y → Path Old (inj₂ x) (inj₂ y)
  rightPath stay = stay
  rightPath (step e p) = step (oldR e) (rightPath p)

  -- The new cross-family path is a composition of original paths and
  -- one admitted seam. It is not freely adjoined for every pair.
  cross : (a : Admission) → ∀ {x y} → Path EL x l → Path ER r y →
    Path New (inj₁ x) (inj₂ y)
  cross a p q =
    append (retainPath (leftPath p))
      (step (partnerLR a) (retainPath (rightPath q)))

------------------------------------------------------------------------
-- Two sibling groups, each with grandparents, caregivers and children.
-- Edges are schematic undirected kinship connectivity, not actual care,
-- authority, consent, legal status or biological claims.
------------------------------------------------------------------------
data LocalPerson : Set where
  grandA grandB caregiverA caregiverB sibA sibB : LocalPerson

data Kin : LocalPerson → LocalPerson → Set where
  grandLinkA : Kin grandA caregiverA
  grandLinkB : Kin grandB caregiverA
  firstA : Kin caregiverA sibA
  firstB : Kin caregiverB sibA
  secondA : Kin caregiverA sibB
  secondB : Kin caregiverB sibB
  reverseKin : ∀ {x y} → Kin x y → Kin y x

data FixtureAdmission : Set where admittedFixture : FixtureAdmission

module Families = JoinNetworks Kin Kin sibA sibA FixtureAdmission

otherSiblingToPartner : Path Kin sibB sibA
otherSiblingToPartner = step (reverseKin secondA) (step firstA stay)

partnerToGrand : Path Kin sibA grandA
partnerToGrand = step (reverseKin firstA) (step (reverseKin grandLinkA) stay)

newSiblingGrandPath : Path Families.New (inj₁ sibB) (inj₂ grandA)
newSiblingGrandPath = Families.cross admittedFixture otherSiblingToPartner partnerToGrand

oldSiblingGrandImpossible : Path Families.Old (inj₁ sibB) (inj₂ grandA) → ⊥
oldSiblingGrandImpossible = Families.noOldCross sibB grandA

-- Changing residence need not change kinship or any person's identity.
data Home : Set where homeA homeB sharedHome : Home

record ResidentialView (Person : Set) : Set where
  constructor residence
  field homeOf : Person → Home

-- Birth/adoption/new support role needs its own evidence. A partnership
-- does not construct this evidence or a new dependent person by itself.
record DependentAdmission (Person : Set) (Evidence : Set) : Set where
  field
    supportingPerson : Person
    admissionEvidence : Evidence

-- New identity is a tagged extension, not a consequence of old token
-- conservation. The old people retain exact identity.
data ExtendedPerson (Person : Set) : Set where
  earlier : Person → ExtendedPerson Person
  newDependent : ExtendedPerson Person

oldPersonReflects : ∀ {Person : Set} (x y : Person) →
  earlier x ≡ earlier y → x ≡ y
oldPersonReflects x y refl = refl

newNotOld : ∀ {Person : Set} (x : Person) → newDependent ≡ earlier x → ⊥
newNotOld x ()

-- This operation consumes domain evidence, not the existence of a couple.
admittedDependent : ∀ {Person Evidence : Set} →
  DependentAdmission Person Evidence → ExtendedPerson Person
admittedDependent a = newDependent

------------------------------------------------------------------------
-- A multi-sibling chart with any explicitly supplied child index.
-- It is a family of views of one carrier, not separate copies of carers.
------------------------------------------------------------------------
record SiblingFamily (Person ChildIndex : Set) : Set where
  constructor siblingFamily
  field
    firstSupport secondSupport : Person
    childAt : ChildIndex → Person

open SiblingFamily public

childChart : ∀ {P I : Set} → SiblingFamily P I → I → SupportChart P
childChart f i = twoSupportChart (firstSupport f) (secondSupport f) (childAt f i)

sharedSupportsForAllChildren : ∀ {P I : Set} (f : SiblingFamily P I) (i j : I) →
  (personAt (childChart f i) Family.parentRoleA ≡
   personAt (childChart f j) Family.parentRoleA) ×
  (personAt (childChart f i) Family.parentRoleB ≡
   personAt (childChart f j) Family.parentRoleB)
sharedSupportsForAllChildren f i j = refl , refl

-- Same underlying family carrier; the child index does not by itself
-- assert distinct children. That is a separately supplied identity law.
record DistinctSiblings {P I : Set} (f : SiblingFamily P I) : Set where
  field
    childIdentityReflects : (i j : I) → childAt f i ≡ childAt f j → i ≡ j

localSiblings : SiblingFamily LocalPerson Bool
localSiblings = siblingFamily caregiverA caregiverB (λ { false → sibA ; true → sibB })

localDistinct : DistinctSiblings localSiblings
localDistinct = record
  { childIdentityReflects = λ
      { false false eq → refl
      ; false true ()
      ; true false ()
      ; true true eq → refl } }

------------------------------------------------------------------------
-- A fresh dependent is an EXPLICIT carrier extension, with separately
-- admitted care links. Old identities and induced old-edge grammar are
-- preserved. The fixture only tests these constructor laws.
------------------------------------------------------------------------
module ExtendDependent {P : Set} (E : P → P → Set)
    (a b : P) (Admission : Set) where

  data NewEdge : ExtendedPerson P → ExtendedPerson P → Set where
    priorEdge : ∀ {x y} → E x y → NewEdge (earlier x) (earlier y)
    careA : Admission → NewEdge (earlier a) newDependent
    careB : Admission → NewEdge (earlier b) newDependent
    childToA : Admission → NewEdge newDependent (earlier a)
    childToB : Admission → NewEdge newDependent (earlier b)

  restrictOldEdge : ∀ {x y} → NewEdge (earlier x) (earlier y) → E x y
  restrictOldEdge (priorEdge e) = e

  retainedEdgeExact : ∀ {x y} (e : E x y) → restrictOldEdge (priorEdge e) ≡ e
  retainedEdgeExact e = refl

  retainOldPath : ∀ {x y} → Path E x y → Path NewEdge (earlier x) (earlier y)
  retainOldPath stay = stay
  retainOldPath (step e p) = step (priorEdge e) (retainOldPath p)

  -- The child identity is not the new relationship token.
  dependentChart : Admission → SupportChart (ExtendedPerson P)
  dependentChart admitted = twoSupportChart (earlier a) (earlier b) newDependent

  supportRoute : (admitted : Admission) → Path NewEdge (earlier a) (earlier b)
  supportRoute admitted = step (careA admitted) (step (childToB admitted) stay)

module NewGeneration = ExtendDependent Families.New
  (inj₁ sibA) (inj₂ sibA) FixtureAdmission

otherSiblingToNewDependent : Path NewGeneration.NewEdge (earlier (inj₁ sibB)) newDependent
otherSiblingToNewDependent =
  append
    (NewGeneration.retainOldPath (Families.retainPath (Families.leftPath otherSiblingToPartner)))
    (step (NewGeneration.careA admittedFixture) stay)

-- Residential changes are projections on the same kinship carrier.
beforeResidence afterResidence : ResidentialView (LocalPerson ⊎ LocalPerson)
beforeResidence = residence (λ { (inj₁ x) → homeA ; (inj₂ x) → homeB })
afterResidence = residence (λ
  { (inj₁ sibA) → sharedHome
  ; (inj₂ sibA) → sharedHome
  ; (inj₁ x) → homeA
  ; (inj₂ x) → homeB })

residenceChanges : homeOf beforeResidence (inj₁ sibA) ≡
  homeOf afterResidence (inj₁ sibA) → ⊥
residenceChanges ()

-- Both views refer to the exact same already constructed kinship path.
residentialViewsKeepKinship :
  ResidentialView (LocalPerson ⊎ LocalPerson) →
  Path Families.New (inj₁ sibB) (inj₂ grandA)
residentialViewsKeepKinship _ = newSiblingGrandPath

-- Preserve the repo's stronger boundary for arbitrary topology.
-- The constructive result here is changed graph connectivity, not
-- a promotion from an arbitrary changed state to a topology theorem.
topologyPromotionBoundary = Top.canonicalFeedbackDoesNotAutomaticallyChangeTopology

------------------------------------------------------------------------
-- Reopen the actual local charts after synthesis. Agreement on shared
-- role identities is required, not manufactured by a constant support.
------------------------------------------------------------------------
record MatchedCharts (P : Set) : Set where
  field
    leftChart rightChart : SupportChart P
    matchA : personAt leftChart Family.parentRoleA ≡ personAt rightChart Family.parentRoleA
    matchB : personAt leftChart Family.parentRoleB ≡ personAt rightChart Family.parentRoleB

open MatchedCharts public

assembleSiblings : ∀ {P : Set} → MatchedCharts P → SiblingFamily P Bool
assembleSiblings m = siblingFamily
  (personAt (leftChart m) Family.parentRoleA)
  (personAt (leftChart m) Family.parentRoleB)
  (λ { false → personAt (leftChart m) Family.childRole
     ; true → personAt (rightChart m) Family.childRole })

reopenLeftRole : ∀ {P : Set} (m : MatchedCharts P) (role : Family.FamilyRole) →
  personAt (childChart (assembleSiblings m) false) role ≡ personAt (leftChart m) role
reopenLeftRole m Family.parentRoleA = refl
reopenLeftRole m Family.parentRoleB = refl
reopenLeftRole m Family.childRole = refl

reopenRightRole : ∀ {P : Set} (m : MatchedCharts P) (role : Family.FamilyRole) →
  personAt (childChart (assembleSiblings m) true) role ≡ personAt (rightChart m) role
reopenRightRole m Family.parentRoleA = matchA m
reopenRightRole m Family.parentRoleB = matchB m
reopenRightRole m Family.childRole = refl

protectedLeft : ∀ {P : Set} (role : Family.FamilyRole) →
  N.ProtectedTransition (λ (m : MatchedCharts P) → personAt (leftChart m) role) assembleSiblings
protectedLeft role = record
  { read = λ f → personAt (childChart f false) role
  ; retains = λ m → reopenLeftRole m role }

protectedRight : ∀ {P : Set} (role : Family.FamilyRole) →
  N.ProtectedTransition (λ (m : MatchedCharts P) → personAt (rightChart m) role) assembleSiblings
protectedRight role = record
  { read = λ f → personAt (childChart f true) role
  ; retains = λ m → reopenRightRole m role }

matchedSiblingFixture : MatchedCharts Siblings.Person
matchedSiblingFixture = record
  { leftChart = siblingOne ; rightChart = siblingTwo
  ; matchA = sharedFirstSupport ; matchB = sharedSecondSupport }

------------------------------------------------------------------------
-- Two couples between the same sibling groups: the second independent
-- seam changes direct adjacency but not component connectivity.
-- The original first seam already yields a path between the endpoints.
------------------------------------------------------------------------
module ExtendRelation {P : Set} (E : P → P → Set)
    (a b : P) (Admission : Set) where
  data Edge : P → P → Set where
    prior : ∀ {x y} → E x y → Edge x y
    additional : Admission → Edge a b
    additionalReverse : Admission → Edge b a

  retain : ∀ {x y} → Path E x y → Path Edge x y
  retain stay = stay
  retain (step e p) = step (prior e) (retain p)

module SecondCouple = ExtendRelation Families.New
  (inj₁ sibB) (inj₂ sibB) FixtureAdmission

partnerToOtherSibling : Path Kin sibA sibB
partnerToOtherSibling = step (reverseKin firstA) (step secondA stay)

beforeSecondCouplePath : Path Families.New (inj₁ sibB) (inj₂ sibB)
beforeSecondCouplePath =
  Families.cross admittedFixture otherSiblingToPartner partnerToOtherSibling

noPriorSecondDirectEdge : Families.New (inj₁ sibB) (inj₂ sibB) → ⊥
noPriorSecondDirectEdge (Families.retained ())

secondCoupleClosedWalk : Path SecondCouple.Edge (inj₁ sibB) (inj₁ sibB)
secondCoupleClosedWalk =
  append (SecondCouple.retain beforeSecondCouplePath)
    (step (SecondCouple.additionalReverse admittedFixture) stay)

------------------------------------------------------------------------
-- Same actual family graph, now equipped with a synthetic C3 transport.
-- All original edges are identity transports; the second couple seam
-- advances in one direction and reverses that advance in the other.
-- These labels are not social evaluations or inferred obligations.
------------------------------------------------------------------------
oldPhaseDiagram : U.ContextDiagram (LocalPerson ⊎ LocalPerson)
  Families.New (λ _ → Phase.C3Phase)
oldPhaseDiagram = record { transport = λ a x → x }

oldAtomic : U.UniversalExists oldPhaseDiagram
oldAtomic = record { choose = λ _ → Phase.phase0 ; coherent = λ _ → refl }

phaseDiagram : U.ContextDiagram (LocalPerson ⊎ LocalPerson)
  SecondCouple.Edge (λ _ → Phase.C3Phase)
phaseDiagram = record
  { transport = λ
      { (SecondCouple.prior e) x → x
      ; (SecondCouple.additional a) x → Z.step Z.advance x
      ; (SecondCouple.additionalReverse a) x →
          Z.step Z.advance (Z.step Z.advance x) } }

oldPathIdentity : ∀ {x y} (p : Path Families.New x y) (v : Phase.C3Phase) →
  U.pathMap phaseDiagram (SecondCouple.retain p) v ≡ v
oldPathIdentity stay v = refl
oldPathIdentity (step a p) v = oldPathIdentity p v

loopShift : (v : Phase.C3Phase) →
  U.pathMap phaseDiagram secondCoupleClosedWalk v ≡
  Z.step Z.advance (Z.step Z.advance v)
loopShift v =
  trans (U.appendPathLaw phaseDiagram
    (SecondCouple.retain beforeSecondCouplePath)
    (step (SecondCouple.additionalReverse admittedFixture) stay) v)
    (cong (λ x → Z.step Z.advance (Z.step Z.advance x))
      (oldPathIdentity beforeSecondCouplePath v))

loopNoFixed : (v : Phase.C3Phase) →
  U.pathMap phaseDiagram secondCoupleClosedWalk v ≡ v → ⊥
loopNoFixed Phase.phase0 eq with trans (sym (loopShift Phase.phase0)) eq
... | ()
loopNoFixed Phase.phase1 eq with trans (sym (loopShift Phase.phase1)) eq
... | ()
loopNoFixed Phase.phase2 eq with trans (sym (loopShift Phase.phase2)) eq
... | ()

newAtomicImpossible : U.UniversalExists phaseDiagram → ⊥
newAtomicImpossible =
  U.closedPathObstruction {D = phaseDiagram} secondCoupleClosedWalk loopNoFixed

-- Explicit old routes from the other sibling to every source person.
localOut : (p : LocalPerson) → Path Kin sibB p
localOut grandA = step (reverseKin secondA) (step (reverseKin grandLinkA) stay)
localOut grandB = step (reverseKin secondA) (step (reverseKin grandLinkB) stay)
localOut caregiverA = step (reverseKin secondA) stay
localOut caregiverB = step (reverseKin secondB) stay
localOut sibA = otherSiblingToPartner
localOut sibB = stay

partnerOut : (p : LocalPerson) → Path Kin sibA p
partnerOut grandA = partnerToGrand
partnerOut grandB = step (reverseKin firstA) (step (reverseKin grandLinkB) stay)
partnerOut caregiverA = step (reverseKin firstA) stay
partnerOut caregiverB = step (reverseKin firstB) stay
partnerOut sibA = stay
partnerOut sibB = partnerToOtherSibling

oldOut : (p : LocalPerson ⊎ LocalPerson) → Path Families.New (inj₁ sibB) p
oldOut (inj₁ p) = Families.retainPath (Families.leftPath (localOut p))
oldOut (inj₂ p) = Families.cross admittedFixture otherSiblingToPartner (partnerOut p)

newOut : (p : LocalPerson ⊎ LocalPerson) → Path SecondCouple.Edge (inj₁ sibB) p
newOut p = SecondCouple.retain (oldOut p)

reverseOld : ∀ {x y} → Families.New x y → Families.New y x
reverseOld (Families.retained (Families.oldL e)) = Families.retained (Families.oldL (reverseKin e))
reverseOld (Families.retained (Families.oldR e)) = Families.retained (Families.oldR (reverseKin e))
reverseOld (Families.partnerLR a) = Families.partnerRL a
reverseOld (Families.partnerRL a) = Families.partnerLR a

reverseNew : ∀ {x y} → SecondCouple.Edge x y → SecondCouple.Edge y x
reverseNew (SecondCouple.prior e) = SecondCouple.prior (reverseOld e)
reverseNew (SecondCouple.additional a) = SecondCouple.additionalReverse a
reverseNew (SecondCouple.additionalReverse a) = SecondCouple.additional a

returnPath : ∀ {x y} → SecondCouple.Edge x y → Path SecondCouple.Edge y x
returnPath e = step (reverseNew e) stay

undoEdge : ∀ {x y} (e : SecondCouple.Edge x y) (v : Phase.C3Phase) →
  U.transport phaseDiagram e (U.pathMap phaseDiagram (returnPath e) v) ≡ v
undoEdge (SecondCouple.prior e) v = refl
undoEdge (SecondCouple.additional a) v = Z.cycleThree v
undoEdge (SecondCouple.additionalReverse a) v = Z.cycleThree v

module Orbit = Packet.RootOrbit phaseDiagram (inj₁ sibB) Phase.phase0
  newOut returnPath undoEdge

-- The full root packet is actually generated by the newly available
-- closed walk, rather than selected as a vacuous full-carrier fallback.
rootAll : (v : Phase.C3Phase) → Orbit.Reach (inj₁ sibB) v
rootAll Phase.phase0 = Orbit.rootMember
rootAll Phase.phase2 = secondCoupleClosedWalk , loopShift Phase.phase0
rootAll Phase.phase1 = append secondCoupleClosedWalk secondCoupleClosedWalk ,
  trans (U.appendPathLaw phaseDiagram secondCoupleClosedWalk secondCoupleClosedWalk Phase.phase0)
    (trans (cong (U.pathMap phaseDiagram secondCoupleClosedWalk) (loopShift Phase.phase0))
      (loopShift Phase.phase2))

allAt : (p : LocalPerson ⊎ LocalPerson) (v : Phase.C3Phase) → Orbit.Reach p v
allAt p v with rootAll v
... | q , eq = append q (newOut p) ,
  trans (U.appendPathLaw phaseDiagram q (newOut p) Phase.phase0)
    (trans (cong (U.pathMap phaseDiagram (newOut p)) eq)
      (oldPathIdentity (oldOut p) v))

noGeneratedSelector : Orbit.P.CoherentSelector Orbit.generatedPacket → ⊥
noGeneratedSelector s = newAtomicImpossible (Orbit.P.selectorSection Orbit.generatedPacket s)
