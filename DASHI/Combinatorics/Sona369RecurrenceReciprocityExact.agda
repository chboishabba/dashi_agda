module DASHI.Combinatorics.Sona369RecurrenceReciprocityExact where

open import DASHI.Core.Prelude
import DASHI.Core.AttributedSourceCore as Source
import DASHI.Core.CoarseFineRelativeFibreExact as CF

-- Source: Daniel Thanyani Rambane and Mashudu C Mashige,
-- The role of mathematics and scientific thought in Africa: A Renaissance
-- perspective, pp.194-195, fig.3. Cokwe creation tradition, not physics.
-- Source: Gerdes, Drawings from Angola (2007), p.10, stork and leopard.
-- DASHI owns the following finite consumer charts, not either narrative.

data Visitor : Set where sun moon human : Visitor
data Return : Set where daily every28Days atDeath : Return
data InitialGift : Set where chicken : InitialGift
gift : Visitor → InitialGift
gift _ = chicken
returnMode : Visitor → Return
returnMode sun = daily
returnMode moon = every28Days
returnMode human = atDeath

giftReopening : CF.CoarseFineReopening Visitor
giftReopening = CF.coarseFineReopening InitialGift Visitor gift
  (λ x → x) (λ _ x → x) (λ x → refl)

sameGiftDifferentReturn : CF.FineSensitiveConsumer giftReopening returnMode
sameGiftDifferentReturn = CF.fineSensitiveConsumer sun moon refl (λ ())
  "N03 shared initial gift, distinct reported recurrence"

-- The human returns at death; do not identify mortality with no future event.
data LifeCondition : Set where notDieInNarrative mortalInNarrative : LifeCondition
lifeCondition : Visitor → LifeCondition
lifeCondition human = mortalInNarrative
lifeCondition _ = notDieInNarrative

lifeReopening : CF.CoarseFineReopening Visitor
lifeReopening = CF.coarseFineReopening LifeCondition Visitor lifeCondition
  (λ x → x) (λ _ x → x) (λ x → refl)

lifeDoesNotDetermineReturn : CF.FineSensitiveConsumer lifeReopening returnMode
lifeDoesNotDetermineReturn = CF.fineSensitiveConsumer sun moon refl (λ ())
  "N03 identical reported nonmortality, daily versus 28-day recurrence"

data Animal : Set where kajama kumbi : Animal
data Request : Set where feathers skin : Request
requester : Request → Animal
requester feathers = kajama
requester skin = kumbi
recipient : Request → Animal
recipient feathers = kumbi
recipient skin = kajama

reverseEndpointsA : requester feathers ≡ recipient skin
reverseEndpointsA = refl
reverseEndpointsB : recipient feathers ≡ requester skin
reverseEndpointsB = refl

requestsDistinct : feathers ≡ skin → ⊥
requestsDistinct ()

-- The first request is documented, not its fulfilment in the inspected text.
data Outcome : Set where notSpecified fatalCompliance : Outcome
outcome : Request → Outcome
outcome feathers = notSpecified
outcome skin = fatalCompliance
outcomesDistinct : outcome feathers ≡ outcome skin → ⊥
outcomesDistinct ()

-- Schematic coarse observer discards direction, object and outcome.
data Pair : Set where sameAnimalPair : Pair
pair : Request → Pair
pair _ = sameAnimalPair
requestReopening : CF.CoarseFineReopening Request
requestReopening = CF.coarseFineReopening Pair Request pair
  (λ x → x) (λ _ x → x) (λ x → refl)
pairDoesNotDetermineOutcome : CF.FineSensitiveConsumer requestReopening outcome
pairDoesNotDetermineOutcome = CF.fineSensitiveConsumer feathers skin refl (λ ())
  "N04 same unordered pair, different requests and documented outcome status"

-- Stork escape and familiarity with swamp are recorded together. Do not
-- equate this with a verified causal counterfactual or a digitized path.
