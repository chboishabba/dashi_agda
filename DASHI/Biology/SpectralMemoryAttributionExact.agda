module DASHI.Biology.SpectralMemoryAttributionExact where

open import DASHI.Core.Prelude
open import Agda.Builtin.String using (String)
open import Data.Product using (_×_; _,_)
import DASHI.Core.AttributedSourceCore as Attr
import DASHI.Core.TypedProvenanceDependencyGraphExact as Dep
import DASHI.Core.SnowballAttributionProvenanceInvariantExact as Snow

-- Original source authors retain their results. JMD source geometry and Johl
-- Brown's rotational-memory proposal are distinct from DASHI formal synthesis.
-- Custody, authorship, source evidence and proof/empirical receipts are separate.

data ContributionRole : Set where
  originalResearch originalMathematics originalDataset sourceCustody
    jmdSourceGeometry johlArchitecturalProposal dashiFormalisation
    dashiImplementation independentVerification jointSynthesis : ContributionRole

record Contribution : Set where
  constructor contribution
  field
    dependency : Dep.AttributedDependency
    contributionRole : ContributionRole
    creditedContributor : String
    exactLocator : String
    revisionOrMissing : String
    licenceOrMissing : String
    claimCeiling : String

-- Keep actual contribution objects, not merely counts or display labels.
record AttributedFibre (A : Set) : Set where
  constructor fibre
  field
    payload : A
    provenance : List Contribution

open AttributedFibre public

rechart : {A B : Set} → (A → B) → AttributedFibre A → AttributedFibre B
rechart f (fibre x p) = fibre (f x) p

rechartKeepsProvenance : {A B : Set} (f : A → B) (x : AttributedFibre A) →
  provenance (rechart f x) ≡ provenance x
rechartKeepsProvenance f (fibre x p) = refl

append : {A : Set} → List A → List A → List A
append [] ys = ys
append (x ∷ xs) ys = x ∷ append xs ys

compose : {A B C : Set} → (A → B → C) →
  AttributedFibre A → AttributedFibre B → AttributedFibre C
compose f (fibre x p) (fibre y q) = fibre (f x y) (append p q)

composeKeepsBoth : {A B C : Set} (f : A → B → C)
  (x : AttributedFibre A) (y : AttributedFibre B) →
  provenance (compose f x y) ≡ append (provenance x) (provenance y)
composeKeepsBoth f (fibre x p) (fibre y q) = refl

-- A lossless split keeps a source reconstruction and inherits attribution.
record Codec (A B R : Set) : Set where
  field
    encode : A → B × R
    decode : B × R → A
    roundtrip : (x : A) → decode (encode x) ≡ x

reopen : {A B R : Set} → Codec A B R → AttributedFibre A → AttributedFibre A
reopen c = rechart (λ x → Codec.decode c (Codec.encode c x))

reopenPayload : {A B R : Set} (c : Codec A B R) (x : AttributedFibre A) →
  payload (reopen c x) ≡ payload x
reopenPayload c (fibre x p) = Codec.roundtrip c x

reopenProvenance : {A B R : Set} (c : Codec A B R) (x : AttributedFibre A) →
  provenance (reopen c x) ≡ provenance x
reopenProvenance c x = rechartKeepsProvenance
  (λ a → Codec.decode c (Codec.encode c a)) x

citationNoProof : (c : Contribution) →
  Attr.citationImportsProof (Dep.source (Contribution.dependency c)) ≡ false
citationNoProof c = Dep.attributedDependencyCannotImportProofByCitation
  (Contribution.dependency c)

citationNoAuthority : (c : Contribution) →
  Attr.citationCreatesAuthority (Dep.source (Contribution.dependency c)) ≡ false
citationNoAuthority c = Dep.attributedDependencyCannotCreateAuthorityByCitation
  (Contribution.dependency c)

sourceSnowball : (c : Contribution) →
  Snow.SourceRoleSnowballReceipt (Dep.source (Contribution.dependency c))
sourceSnowball c = Snow.canonicalSourceRoleSnowballReceipt
  (Dep.source (Contribution.dependency c))

-- Consumer identifiability is weaker than historical identity. This is the
-- forward half of the factorisation criterion; no decoder is manufactured
-- for unseen observations or arbitrary infinite history spaces.
record ConsumerFactor {H O C : Set} (observe : H → O) (consumer : H → C) : Set where
  field
    read : O → C
    sound : (h : H) → read (observe h) ≡ consumer h

factorImpliesConstant : {H O C : Set} {observe : H → O} {consumer : H → C} →
  ConsumerFactor observe consumer → (h k : H) →
  observe h ≡ observe k → consumer h ≡ consumer k
factorImpliesConstant f h k eq =
  trans (sym (ConsumerFactor.sound f h))
    (trans (cong (ConsumerFactor.read f) eq) (ConsumerFactor.sound f k))
