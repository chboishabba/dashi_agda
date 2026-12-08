module DASHI.Economics.MaterialRepricingStrategicOptionality20261208Exact where

open import DASHI.Core.Prelude
import DASHI.Culture.XiDialecticalStrategicSource20261208Exact as Xi
import DASHI.Core.ConsumerDescentMinimalObserverExact as Descent
import DASHI.Core.DialecticalMaterialRevisionExact as Revision
import DASHI.Economics.FinancialPhysicalBackingMarketControlExact as Backing
import DASHI.Economics.ChinaRetailGoldMarketTopology2026Exact as Gold
import DASHI.Economics.AICapitalBurdenRelocation20261012Exact as Burden
import DASHI.Economics.AIUbiquityRentInversionExact as Rent
import DASHI.Economics.MacroFinancialTemporalConsumer20261121Exact as Macro

-- Ratios represented by cross multiplication; meaningful monetary references
-- must be positive and comparable in units, object, time and settlement.
commonScaleCross : (k a b : Nat) → (k * a) * b ≡ a * (k * b)
commonScaleCross k a b =
  trans (cong (λ x → x * b) (*-comm k a)) (*-assoc a k b)

record RelativePrice : Set where
  constructor relative-price
  field
    asset : Nat
    reference : Nat
    referencePositive : 0 < reference

-- An actual same-service inventory receipt is required; financial exposure
-- is not a substitute for physical access. Units refer to one fixed horizon.
record InventoryCoverage (need : Nat) : Set where
  constructor inventory-coverage
  field
    usableStock : Nat
    remainder : Nat
    balance : usableStock ≡ need + remainder

-- Constructive abstention from a purchase at the current quote.
record PurchaseChoice (need : Nat) : Set where
  constructor purchase-choice
  field
    unitsFromStock : Nat
    unitsFromMarket : Nat
    served : unitsFromStock + unitsFromMarket ≡ need

abstain : ∀ {need} → InventoryCoverage need → PurchaseChoice need
abstain {need} coverage = purchase-choice need 0 (+-identityʳ need)

abstentionUsesNoMarket : ∀ {need} (c : InventoryCoverage need) →
  PurchaseChoice.unitsFromMarket (abstain c) ≡ 0
abstentionUsesNoMarket c = refl

-- Same paper holdings, different physical capacity: price observation is
-- insufficient for the option to refuse the current market price.
data AccessWorld : Set where
  deliverable undeliverable : AccessWorld

paperQuote : AccessWorld → Nat
paperQuote _ = 100

canAbstain : AccessWorld → Bool
canAbstain deliverable = true
canAbstain undeliverable = false

paperAccessCollision :
  Descent.ConsumerNonDescentWitness paperQuote canAbstain
paperAccessCollision =
  Descent.consumerNonDescentWitness deliverable undeliverable refl (λ ())

paperQuoteNotEnough :
  Descent.FactorsThrough paperQuote canAbstain → ⊥
paperQuoteNotEnough =
  Descent.nonDescentWitnessBlocksFactorization paperAccessCollision

-- Both actors can become poorer in absolute units while one improves its
-- relative position. No necessary absolute gain from a rival's loss.
record TwoActorState : Set where
  constructor two-actor-state
  field
    first second : Nat

before after : TwoActorState
before = two-actor-state 100 100
after = two-actor-state 80 50

bothLose : (TwoActorState.first after < TwoActorState.first before) ×
           (TwoActorState.second after < TwoActorState.second before)
bothLose = s≤s (m≤m+n 80 19) , s≤s (m≤m+n 50 49)

relativePositionImproves :
  TwoActorState.first before * TwoActorState.second after <
  TwoActorState.first after * TwoActorState.second before
relativePositionImproves = s≤s (m≤m+n 5000 2999)

-- Unit of useful work must be quality-matched. Synthetic exact scenario,
-- not observed elasticity or an estimate of any company's revenue.
record OutputEconomics : Set where
  constructor output-economics
  field
    usefulUnits : Nat
    incumbentUnits : Nat
    pricePerUnit : Nat

revenue : OutputEconomics → Nat
revenue s = OutputEconomics.incumbentUnits s * OutputEconomics.pricePerUnit s

initial later : OutputEconomics
initial = output-economics 100 100 10
later = output-economics 500 350 1

fivefoldOutput : OutputEconomics.usefulUnits later ≡
  5 * OutputEconomics.usefulUnits initial
fivefoldOutput = refl

revenueFallsTo35Percent : 100 * revenue later ≡ 35 * revenue initial
revenueFallsTo35Percent = refl

-- Recognition and source-of-payment are separate consumers. No market cap,
-- collateral repricing or refinancing alone closes external repayment.
existingBurden : Burden.CapitalBurdenRelocationBoundary
existingBurden = Burden.currentRelocationBoundary

existingRent : Rent.TechnologySuccessCapitalLossBoundary
existingRent = Rent.canonicalTechnologySuccessCapitalLossBoundary

existingGold : Gold.ChinaRetailGoldTopologyBoundary
existingGold = Gold.canonicalChinaRetailGoldTopologyBoundary

existingBacking : Backing.FinancialPhysicalBackingBoundary
existingBacking = Backing.canonicalFinancialPhysicalBackingBoundary

-- The source prior never determines actual intent or the time of correction.
existingIntentNonDescent :
  ∀ {t} (s : Macro.ExistingStateAttachment t) →
  Descent.FactorsThrough (Macro.observed {asOf = t})
    (Macro.objective {asOf = t}) → ⊥
existingIntentNonDescent = Macro.observationDoesNotDetermineIntent
