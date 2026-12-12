{-# OPTIONS --safe #-}
module DASHI.Crypto.MathTierPrimitiveContractsExact where

-- Defensive public specification boundaries. These extend the existing
-- TopTenCryptoBlueTeamProfilesExact coverage without identifying primitive
-- correctness with cryptographic security or claiming a cryptanalytic result.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥)
open import Agda.Builtin.List using (List; []; _∷_)

data HashFamily : Set where
  sha256 sha3-256 : HashFamily

data AdditionalPrimitive : Set where
  codeBasedKEM pairingSystem isogenySystem hawkSignature : AdditionalPrimitive

data Role : Set where
  kem algebraicGroupMap algebraicCurveMap signature : Role

role : AdditionalPrimitive → Role
role codeBasedKEM = kem
role pairingSystem = algebraicGroupMap
role isogenySystem = algebraicCurveMap
role hawkSignature = signature

-- Public known-answer correctness, separate from security assumptions.
record KnownAnswer {Message Digest : Set}
  (H : Message → Digest) : Set where
  constructor kat
  field
    message : Message
    expected : Digest
    correct : H message ≡ expected

-- Actual equality-bearing notions, not an unconstrained Evidence field.
-- Existence of a collision is a mathematical predicate, not a practical
-- attack. No absence of collisions is asserted for finite-output hashes.
Collision : ∀ {Message Digest : Set} → (Message → Digest) → Set
Collision {Message} H =
  Σ Message (λ x → Σ Message (λ y →
    ((x ≡ y) → ⊥) × (H x ≡ H y)))

record KEMCorrectness (PK SK Coins Cipher Shared : Set) : Set where
  field
    publicKey : SK → PK
    encapsulate : PK → Coins → Cipher × Shared
    decapsulate : SK → Cipher → Shared
    honestCorrectness : ∀ sk coins →
      decapsulate sk (proj₁ (encapsulate (publicKey sk) coins))
        ≡ proj₂ (encapsulate (publicKey sk) coins)

record SignatureCorrectness (PK SK Message Coins Signature : Set) : Set where
  field
    publicKey : SK → PK
    sign : SK → Message → Coins → Signature
    Accepted : PK → Message → Signature → Set
    honestCorrectness : ∀ sk m coins →
      Accepted (publicKey sk) m (sign sk m coins)

-- The public map equations required for a mathematical pairing.
-- This is not a zero-knowledge protocol or a security theorem.
record BilinearMap (G H T : Set) : Set where
  field
    _∙G_ : G → G → G
    _∙H_ : H → H → H
    _∙T_ : T → T → T
    pairing : G → H → T
    leftBilinear : ∀ x y z →
      pairing (x ∙G y) z ≡ pairing x z ∙T pairing y z
    rightBilinear : ∀ x y z →
      pairing x (y ∙H z) ≡ pairing x y ∙T pairing x z

-- A group-map boundary only, not the full algebraic-geometric definition
-- of an isogeny (finiteness, surjectivity and morphism data remain required).
record GroupMap (G H : Set) : Set where
  field
    _∙G_ : G → G → G
    _∙H_ : H → H → H
    map : G → H
    preservesProduct : ∀ x y → map (x ∙G y) ≡ map x ∙H map y
