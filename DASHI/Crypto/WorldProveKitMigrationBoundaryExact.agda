module DASHI.Crypto.WorldProveKitMigrationBoundaryExact where

-- Logical policy composition, not a cryptographic reduction. Old/new
-- verification must bind the same statement, scope, epoch and authority.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D

module Migration {Statement : Set}
  (Old New Authority : Statement → Set) where

  Sound : (Statement → Set) → Set
  Sound Verify = ∀ x → Verify x → Authority x

  Either Both : Statement → Set
  Either x = Old x ⊎ New x
  Both x = Old x × New x

  eitherSound : Sound Old → Sound New → Sound Either
  eitherSound old new x (inj₁ p) = old x p
  eitherSound old new x (inj₂ p) = new x p

  eitherImpliesOldSound : Sound Either → Sound Old
  eitherImpliesOldSound sound x p = sound x (inj₁ p)

  eitherImpliesNewSound : Sound Either → Sound New
  eitherImpliesNewSound sound x p = sound x (inj₂ p)

  bothSoundFromOld : Sound Old → Sound Both
  bothSoundFromOld sound x p = sound x (proj₁ p)

  bothSoundFromNew : Sound New → Sound Both
  bothSoundFromNew sound x p = sound x (proj₂ p)

  eitherFailsWithOldWitness :
    (x : Statement) → Old x → (Authority x → ⊥) → Sound Either → ⊥
  eitherFailsWithOldWitness x old noAuthority sound =
    noAuthority (sound x (inj₁ old))

-- Temporal model: a rotation cannot revoke observations already copied.
-- It is intentionally a logical two-epoch observer, not an encryption model.
record EpochWorld : Set where
  constructor epochWorld
  field
    archived oldKey newKey : Bool
open EpochWorld

oldObservation : EpochWorld → Bool
oldObservation = archived

newObservation : EpochWorld → Bool
newObservation = newKey

archiveNotDeterminedByNewKey :
  D.ConsumerNonDescentWitness newObservation oldObservation
archiveNotDeterminedByNewKey = D.consumerNonDescentWitness
  (epochWorld false false true)
  (epochWorld true false true)
  refl (λ ())

-- Both-vs-either result concerns authority, NOT privacy or availability.
-- An actual migration must show same-subject binding, revocation/freshness,
-- downgrade exclusion, historical transcript handling and independently
-- trusted reissuance. No deployment or post-quantum claim follows.
