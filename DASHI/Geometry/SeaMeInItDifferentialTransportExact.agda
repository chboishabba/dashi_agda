module DASHI.Geometry.SeaMeInItDifferentialTransportExact where

open import DASHI.Core.Prelude
import DASHI.Core.ReopenableConsumerInterventionKernelExact as I

-- Exact discrete interventions, not an assertion that arbitrary finite
-- secants equal a continuous derivative. The existing Intertwiner owns
-- the correspondence law. Here the input is a state/direction probe.
Probe : Set → Set → Set
Probe State Direction = State × Direction

ResponseLaw : ∀ {State Direction Response : Set} →
  (Probe State Direction → Response) →
  (Probe State Direction → Response) → Set₁
ResponseLaw expected executed =
  I.Intertwiner (λ x → x) (λ x → x) expected executed

-- Composition along a material-addressed route: every stage must agree
-- on the actual probe, not merely agree at the unperturbed geometry.
composeResponse :
  ∀ {A B C : Set} {f f′ : A → B} {g g′ : B → C} →
  I.Intertwiner (λ x → x) (λ x → x) f f′ →
  I.Intertwiner (λ x → x) (λ x → x) g g′ →
  I.Intertwiner (λ x → x) (λ x → x)
    (λ a → g (f a)) (λ a → g′ (f′ a))
composeResponse {f = f} {f′ = f′} {g′ = g′} p q =
  I.intertwiner λ a →
    trans (I.commutes q (f a)) (cong g′ (I.commutes p a))

-- A legitimate stationary/unobservable direction has a connected
-- zero response. It is not the same object as an absent derivative.
data Derivative (A : Set) : Set where
  connected : A → Derivative A
  disconnected : Derivative A

connectedNotAbsent : ∀ {A : Set} (a : A) →
  connected a ≡ disconnected → ⊥
connectedNotAbsent a ()

expectedIdentity : Probe Nat Nat → Derivative Nat
expectedIdentity (x , dx) = connected dx

stoppedIdentity : Probe Nat Nat → Derivative Nat
stoppedIdentity _ = disconnected

-- Forward values are identical, but intervention semantics differ.
forwardIdentity : Nat → Nat
forwardIdentity x = x

forwardAgreement : (x : Nat) → forwardIdentity x ≡ x
forwardAgreement x = refl

stoppedDefect : I.IntertwiningDefect (λ x → x) (λ x → x)
  expectedIdentity stoppedIdentity
stoppedDefect = I.intertwiningDefect (0 , 1) (connectedNotAbsent 1)

stopCannotRealiseResponse :
  ResponseLaw expectedIdentity stoppedIdentity → ⊥
stopCannotRealiseResponse p =
  I.intertwiningDefectContradictsIntertwiner p stoppedDefect

zeroIsNotDisconnected :
  expectedIdentity (0 , 0) ≡ stoppedIdentity (0 , 0) → ⊥
zeroIsNotDisconnected = connectedNotAbsent 0

-- Pelvis centering cancels a common translation exactly. This finite
-- natural-coordinate model avoids mistaking a known gauge for a fault.
center : Nat → Nat → Nat
center origin joint = joint ∸ origin

cancelOrigin : (o d : Nat) → (o + d) ∸ o ≡ d
cancelOrigin zero d = refl
cancelOrigin (suc o) d = cancelOrigin o d

translationGauge : (origin offset shift : Nat) →
  center (origin + shift) ((origin + offset) + shift) ≡
  center origin (origin + offset)
translationGauge origin offset shift =
  trans (cong (λ x → x ∸ (origin + shift)) (+-assoc origin offset shift))
    (trans (cong (λ x → (origin + x) ∸ (origin + shift)) (+-comm offset shift))
      (trans (cong (λ x → x ∸ (origin + shift)) (sym (+-assoc origin shift offset)))
        (trans (cancelOrigin (origin + shift) offset)
               (sym (cancelOrigin origin offset)))))

-- The target outgoing direction must be pulled back through the actual
-- parent transform. A direction observed in a world chart is not itself
-- a local rotation. No twist is inferred from a single direction.
parentRelativeReadback :
  ∀ {Direction : Set} (parent inverse : Direction → Direction) →
  ((x : Direction) → parent (inverse x) ≡ x) →
  (world : Direction) → parent (inverse world) ≡ world
parentRelativeReadback parent inverse rightInverse world = rightInverse world

-- Straight travel along a limb: incoming and outgoing travel agree,
-- but the outward vector towards the previous joint has the opposite sign.
data Ray : Set where
  forwardRay backwardRay : Ray

reverseRay : Ray → Ray
reverseRay forwardRay = backwardRay
reverseRay backwardRay = forwardRay

sameRay : Ray → Ray → Nat
sameRay forwardRay forwardRay = 1
sameRay forwardRay backwardRay = 0
sameRay backwardRay forwardRay = 0
sameRay backwardRay backwardRay = 1

straightTravel : sameRay forwardRay forwardRay ≡ 1
straightTravel = refl

outwardConventionDiffers : sameRay (reverseRay forwardRay) forwardRay ≡ 0
outwardConventionDiffers = refl

straightOutwardNotTravel :
  sameRay (reverseRay forwardRay) forwardRay ≡
  sameRay forwardRay forwardRay → ⊥
straightOutwardNotTravel ()
