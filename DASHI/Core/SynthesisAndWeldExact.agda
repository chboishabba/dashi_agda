module DASHI.Core.SynthesisAndWeldExact where

open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat; _+_; _*_; _^_)
open import Agda.Builtin.String using (String)
open import Data.Nat.DivMod using (_/_; _%_)

data Trit : Set where
  neg zero pos : Trit

record Vec3 : Set where
  constructor vec3
  field bAxis hAxis fAxis : Trit

open Vec3 public

rawAdd : Trit → Trit → Trit
rawAdd neg neg = neg
rawAdd neg zero = neg
rawAdd neg pos = zero
rawAdd zero neg = neg
rawAdd zero zero = zero
rawAdd zero pos = pos
rawAdd pos neg = zero
rawAdd pos zero = pos
rawAdd pos pos = pos

record SynthesisPolicy : Set where
  constructor mkPolicy
  field residualBias : Vec3

open SynthesisPolicy public

cancelPolicy : SynthesisPolicy
cancelPolicy = mkPolicy (vec3 zero zero zero)

residualBiasPolicy : SynthesisPolicy
residualBiasPolicy = mkPolicy (vec3 zero zero neg)

synthTrit : Trit → Trit → Trit → Trit
synthTrit bias pos neg = bias
synthTrit bias neg pos = bias
synthTrit _ x y = rawAdd x y

synthVec3 : SynthesisPolicy → Vec3 → Vec3 → Vec3
synthVec3 ρ x y = vec3
  (synthTrit (bAxis (residualBias ρ)) (bAxis x) (bAxis y))
  (synthTrit (hAxis (residualBias ρ)) (hAxis x) (hAxis y))
  (synthTrit (fAxis (residualBias ρ)) (fAxis x) (fAxis y))

cancel-antipodal-is-zero :
  synthVec3 cancelPolicy (vec3 pos pos pos) (vec3 neg neg neg)
  ≡ vec3 zero zero zero
cancel-antipodal-is-zero = refl

residual-policy-is-00neg :
  synthVec3 residualBiasPolicy (vec3 pos pos pos) (vec3 neg neg neg)
  ≡ vec3 zero zero neg
residual-policy-is-00neg = refl

fineCarrierSize : Nat
fineCarrierSize = 3 ^ 9

bulkCarrierSize : Nat
bulkCarrierSize = (5 * 2) * fineCarrierSize

residualShellSize : Nat
residualShellSize = (3 * 2) * (3 ^ 2)

monsterCarrierSize : Nat
monsterCarrierSize = bulkCarrierSize + residualShellSize

monster-split-exact : monsterCarrierSize ≡ 196884
monster-split-exact = refl

modeOfQuotient : Nat → Nat
modeOfQuotient q9 = (q9 % 10) / 2

orientOfQuotient : Nat → Nat
orientOfQuotient q9 = q9 % 2

packBulk : Nat → Nat → Nat → Nat
packBulk mode orient q9 = ((mode * 2) + orient) * fineCarrierSize + q9

record Appraisal6 : Set where
  constructor mkAppraisal
  field support separation measurement residual provenance authority : Trit

record UnifiedState : Set where
  constructor mkUnified
  field
    q9 fine : Nat
    bhf : Vec3
    appraisal : Appraisal6
    mode orient : Nat
    policy : SynthesisPolicy

record FieldEnvironment (R : Set) : Set where
  constructor mkFieldEnv
  field sharpness tieGamma tieStrength : R
  field seed : Nat

record Interaction : Set where
  constructor interaction
  field interactionToken : Nat

record SliceCoordinate (R : Set) : Set where
  constructor mkSliceCoord
  field u v : R

record RGB (R : Set) : Set where
  constructor mkRGB
  field red green blue : R

record WeldSpec (R FieldParams : Set) : Set where
  constructor weld-spec
  field
    κ : UnifiedState → FieldEnvironment R → FieldParams
    σ : UnifiedState → Interaction → SliceCoordinate R
    evalU : UnifiedState → RGB R
    evalF : FieldParams → SliceCoordinate R → RGB R
    subRGB : RGB R → RGB R → RGB R

weldDelta : {R FieldParams : Set} → WeldSpec R FieldParams →
  UnifiedState → FieldEnvironment R → Interaction → RGB R
weldDelta W U E I = WeldSpec.subRGB W (WeldSpec.evalU W U)
  (WeldSpec.evalF W (WeldSpec.κ W U E) (WeldSpec.σ W U I))

record RetainedResidual (Support Val : Set) : Set where
  constructor retained-residual
  field
    disjoint : Support → Support → Set
    _⊔_ : Support → Support → Support
    _·_ : Val → Val → Val
    ζ : Support → Val
    factorize : ∀ {γ₁ γ₂} → disjoint γ₁ γ₂ →
      ζ (γ₁ ⊔ γ₂) ≡ (ζ γ₁ · ζ γ₂)

record ResidualFactorizationTarget : Set where
  constructor residual-factorization-target
  field statement : String; candidateOnly : Bool

canonicalResidualFactorizationTarget : ResidualFactorizationTarget
canonicalResidualFactorizationTarget = residual-factorization-target
  "zeta (gamma1 union gamma2) = zeta gamma1 multiplied by zeta gamma2 on disjoint collars"
  true

