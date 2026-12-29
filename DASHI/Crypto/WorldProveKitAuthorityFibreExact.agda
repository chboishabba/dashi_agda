module DASHI.Crypto.WorldProveKitAuthorityFibreExact where

-- External owners: Shamir (1979), Shannon (1949), Setty (Spartan 2020),
-- Arnon/Chiesa/Fenzi/Yogev (WHIR 2025), World Foundation (ProveKit 2026).
-- DASHI: reuse existing deterministic observer sufficiency and residual repair.
-- Not a WHIR implementation, a proof of deployed security or attack code.
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_; proj₁; proj₂; Σ)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.ConsumerFibreRepairExact as R

-- Abstract additive-sharing translation contract. A finite group supplies
-- these identities with second x r = x-r. Uniform randomness and distribution
-- counting are additional obligations, not inferred from mere non-descent.
record SharingAlgebra (G : Set) : Set where
  field
    second : G → G → G
    recover : G → G → G
    reconstruct : ∀ x r → recover r (second x r) ≡ x
    randomForSecond : G → G → G
    secondSurjective : ∀ x s → second x (randomForSecond x s) ≡ s
    secondInjective : ∀ x r → randomForSecond x (second x r) ≡ r
open SharingAlgebra

secret : ∀ {G : Set} → G × G → G
secret = proj₁

firstShare : ∀ {G : Set} → G × G → G
firstShare = proj₂

secondShare : ∀ {G : Set} → SharingAlgebra G → G × G → G
secondShare A (x , r) = second A x r

bothShares : ∀ {G : Set} → SharingAlgebra G → G × G → G × G
bothShares A (x , r) = r , second A x r

firstFibreAllSecrets : ∀ {G : Set} (s x : G) →
  firstShare (x , s) ≡ s
firstFibreAllSecrets s x = refl

secondFibreAllSecrets : ∀ {G : Set} (A : SharingAlgebra G) (s x : G) →
  secondShare A (x , randomForSecond A x s) ≡ s
secondFibreAllSecrets A s x = secondSurjective A x s

jointSufficient : ∀ {G : Set} (A : SharingAlgebra G) →
  D.ConsumerSufficient (bothShares A) secret
jointSufficient A (x , r) (y , t) eq =
  trans (sym (reconstruct A x r))
    (trans (cong (λ p → recover A (proj₁ p) (proj₂ p)) eq)
      (reconstruct A y t))

firstNonDescent : ∀ {G : Set} (x y r : G) →
  (x ≡ y → ⊥) → D.ConsumerNonDescentWitness firstShare secret
firstNonDescent x y r ne = D.consumerNonDescentWitness (x , r) (y , r) refl ne

secondNonDescent : ∀ {G : Set} (A : SharingAlgebra G) (x y s : G) →
  (x ≡ y → ⊥) → D.ConsumerNonDescentWitness (secondShare A) secret
secondNonDescent A x y s ne = D.consumerNonDescentWitness
  (x , randomForSecond A x s) (y , randomForSecond A y s)
  (trans (secondSurjective A x s) (sym (secondSurjective A y s))) ne

-- Fully constructive binary instance, not an assertion about World shares.
xor : Bool → Bool → Bool
xor false y = y
xor true false = true
xor true true = false

xorCancel : ∀ x r → xor r (xor x r) ≡ x
xorCancel false false = refl
xorCancel false true = refl
xorCancel true false = refl
xorCancel true true = refl

xorLeftCancel : ∀ x r → xor x (xor x r) ≡ r
xorLeftCancel false false = refl
xorLeftCancel false true = refl
xorLeftCancel true false = refl
xorLeftCancel true true = refl

binarySharing : SharingAlgebra Bool
binarySharing = record
  { second = xor
  ; recover = xor
  ; reconstruct = xorCancel
  ; randomForSecond = xor
  ; secondSurjective = xorLeftCancel
  ; secondInjective = xorLeftCancel
  }

falseNotTrue : false ≡ true → ⊥
falseNotTrue ()

binaryFirstWitness : D.ConsumerNonDescentWitness firstShare secret
binaryFirstWitness = firstNonDescent false true false falseNotTrue

binarySecondWitness : D.ConsumerNonDescentWitness (secondShare binarySharing) secret
binarySecondWitness = secondNonDescent binarySharing false true false falseNotTrue

-- Any sufficient observation augmentation MUST separate the collision;
-- canonical J+1 fibre repair owner, not a new refinement definition.
binaryRepairSeparates : ∀ {T : Set} {f : Bool × Bool → T} →
  R.RefinementRepairs firstShare f secret →
  f (false , false) ≡ f (true , false) → ⊥
binaryRepairSeparates = R.refinementRepairSeparatesWitness binaryFirstWitness

-- Credential authority is not an algebraic acceptance bit.
-- A sound proof of R does not make R sufficient for the semantic consumer.
record CredentialWorld : Set where
  constructor credentialWorld
  field
    circuitAccepts : Bool
    actuallyAuthorized : Bool
open CredentialWorld

authorityCollision : D.ConsumerNonDescentWitness circuitAccepts actuallyAuthorized
authorityCollision = D.consumerNonDescentWitness
  (credentialWorld true true) (credentialWorld true false) refl (λ ())

authorityCannotDescend :
  D.ConsumerSufficient circuitAccepts actuallyAuthorized → ⊥
authorityCannotDescend = D.nonDescentWitnessBlocksSufficiency authorityCollision

-- A conditional composition theorem, not evidence that any implementation
-- supplies either premise. R may represent R1CS witness satisfaction and
-- Authority a genuine issuer/policy relation.
module ConditionalComposition {Statement Proof Witness : Set}
  (Verify : Statement → Proof → Set)
  (Relation : Statement → Witness → Set)
  (Authority : Statement → Set) where
  SoundExtraction : Set
  SoundExtraction = ∀ s p → Verify s p → Σ Witness (Relation s)

  SemanticAdequacy : Set
  SemanticAdequacy = ∀ s w → Relation s w → Authority s

  acceptedImpliesAuthority : SoundExtraction → SemanticAdequacy →
    ∀ s p → Verify s p → Authority s
  acceptedImpliesAuthority extract adequate s p accepted with extract s p accepted
  ... | w , relation = adequate s w relation

-- SoundExtraction is a deterministic idealization; actual cryptographic
-- extraction is probabilistic, adversary/resource indexed, with an error bound.
-- No postulates, no claim of implementation or kernel acceptance.
