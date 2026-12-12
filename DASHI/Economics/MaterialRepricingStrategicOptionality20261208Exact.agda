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
import DASHI.Economics.AIExternalPayerConductance2026Exact as Payer
import DASHI.Environment.QuantitiesConservation as Q
import DASHI.Reasoning.TernaryComparisonSynthesisExact as Synthesis
import Base369 as Base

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
record PurchaseChoice (stock need : Nat) : Set where
  constructor purchase-choice
  field
    unitsFromStock : Nat
    unitsFromMarket : Nat
    stockRemaining : Nat
    served : unitsFromStock + unitsFromMarket ≡ need
    stockConserved : unitsFromStock + stockRemaining ≡ stock

abstain : ∀ {need} (c : InventoryCoverage need) →
  PurchaseChoice (InventoryCoverage.usableStock c) need
abstain {need} coverage =
  purchase-choice need 0 (InventoryCoverage.remainder coverage)
    (+-identityʳ need) (sym (InventoryCoverage.balance coverage))

abstentionUsesNoMarket : ∀ {need} (c : InventoryCoverage need) →
  PurchaseChoice.unitsFromMarket (abstain c) ≡ 0
abstentionUsesNoMarket c = refl

-- Same paper holdings, different physical capacity: price observation is
-- insufficient for the option to refuse the current market price.
data AccessWorld : Set where
  deliverable undeliverable : AccessWorld

paperQuote : AccessWorld → Nat
paperQuote _ = 100

-- Compute the observed distinction from underlying material coordinates.
atLeast : Nat → Nat → Bool
atLeast n zero = true
atLeast zero (suc n) = false
atLeast (suc n) (suc m) = atLeast n m

availableStock : AccessWorld → Nat
availableStock deliverable = 10
availableStock undeliverable = 0

canAbstain : AccessWorld → Bool
canAbstain w = atLeast (availableStock w) 10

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

-- Closed two-account cash transfer: payer's pre-transfer balance must
-- decompose into retained balance and the transferred amount.
-- This is conservation within the perimeter, not a welfare theorem.
transferConserves : (retained payment recipient : Nat) →
  (retained + payment) + recipient ≡ retained + (recipient + payment)
transferConserves retained payment recipient =
  trans (+-assoc retained payment recipient)
    (cong (λ x → retained + x) (+-comm payment recipient))

data IncidenceWorld : Set where
  householdSqueeze householdRecovery : IncidenceWorld

householdResources : IncidenceWorld → Nat
householdResources householdSqueeze = 8
householdResources householdRecovery = 12

assetOwnerResources : IncidenceWorld → Nat
assetOwnerResources householdSqueeze = 12
assetOwnerResources householdRecovery = 8

aggregateResources : IncidenceWorld → Nat
aggregateResources w = householdResources w + assetOwnerResources w

householdAtLeastBaseline : IncidenceWorld → Bool
householdAtLeastBaseline w = atLeast (householdResources w) 10

sameAggregateDifferentIncidence :
  Descent.ConsumerNonDescentWitness aggregateResources householdAtLeastBaseline
sameAggregateDifferentIncidence =
  Descent.consumerNonDescentWitness householdSqueeze householdRecovery refl (λ ())

aggregateDoesNotDetermineHouseholdRecovery :
  Descent.FactorsThrough aggregateResources householdAtLeastBaseline → ⊥
aggregateDoesNotDetermineHouseholdRecovery =
  Descent.nonDescentWitnessBlocksFactorization sameAggregateDifferentIncidence

-- Independent cash available for repayment, not gross reported sales.
-- A lender's access to liquid collateral is not the borrower's terminal
-- cash recovery. Both worlds below have the same secondary-market turnover.
data FundingWorld : Set where
  cashCovered refinancingDependent : FundingWorld

secondaryTurnover : FundingWorld → Nat
secondaryTurnover _ = 100

independentCash : FundingWorld → Nat
independentCash cashCovered = 12
independentCash refinancingDependent = 4

requiredService : Nat
requiredService = 10

serviceCovered : FundingWorld → Bool
serviceCovered w = atLeast (independentCash w) requiredService

coveredCashReceipt : requiredService ≤ independentCash cashCovered
coveredCashReceipt = m≤m+n 10 2

shortCashReceipt : independentCash refinancingDependent < requiredService
shortCashReceipt = s≤s (m≤m+n 4 5)

sameTurnoverDifferentCoverage :
  Descent.ConsumerNonDescentWitness secondaryTurnover serviceCovered
sameTurnoverDifferentCoverage =
  Descent.consumerNonDescentWitness cashCovered refinancingDependent refl (λ ())

turnoverDoesNotDetermineCashCoverage :
  Descent.FactorsThrough secondaryTurnover serviceCovered → ⊥
turnoverDoesNotDetermineCashCoverage =
  Descent.nonDescentWitnessBlocksFactorization sameTurnoverDifferentCoverage

------------------------------------------------------------------------
-- Exact constructive cut solver. Stock and demand are same-object usable
-- quantities on one clock; external acquisition is a residual, not a label.
------------------------------------------------------------------------
open PurchaseChoice public

record MinimalPurchase (stock need : Nat) : Set where
  constructor minimal-purchase
  field
    choice : PurchaseChoice stock need
    noWasteWhileBuying : stockRemaining choice ≡ zero ⊎ unitsFromMarket choice ≡ zero

open MinimalPurchase public

solvePurchase : (stock need : Nat) → MinimalPurchase stock need
solvePurchase stock zero =
  minimal-purchase (purchase-choice zero zero stock refl refl) (inj₂ refl)
solvePurchase zero (suc need) =
  minimal-purchase (purchase-choice zero (suc need) zero refl refl) (inj₁ refl)
solvePurchase (suc stock) (suc need) with solvePurchase stock need
... | minimal-purchase (purchase-choice used bought spare servedEq stockEq) tight =
  minimal-purchase
    (purchase-choice (suc used) bought spare (cong suc servedEq) (cong suc stockEq))
    tight

cancelPrefix : (k : Nat) {a b : Nat} → k + a ≡ k + b → a ≡ b
cancelPrefix zero e = e
cancelPrefix (suc k) e = cancelPrefix k (suc-injective e)

-- Reverse solve: every other admissible purchase has at least this much
-- external acquisition, with an explicit additive excess witness.
purchaseOptimal : ∀ {stock need} (p : MinimalPurchase stock need)
  (alternative : PurchaseChoice stock need) →
  Σ Nat (λ excess → unitsFromMarket alternative ≡
    unitsFromMarket (choice p) + excess)
purchaseOptimal (minimal-purchase (purchase-choice u b r se st) (inj₂ noBuy)) alt =
  unitsFromMarket alt , sym (cong (λ x → x + unitsFromMarket alt) noBuy)
purchaseOptimal (minimal-purchase (purchase-choice u b .zero se st) (inj₁ refl)) alt =
  stockRemaining alt ,
  trans (cancelPrefix (unitsFromStock alt)
    (trans (served alt)
      (trans (sym se)
        (trans (cong (λ x → x + b)
          (trans (sym (+-identityʳ u)) (trans st (sym (stockConserved alt)))))
          (+-assoc (unitsFromStock alt) (stockRemaining alt) b)))))
    (+-comm (stockRemaining alt) b)

optimalExternal : ∀ {stock need} (alt : PurchaseChoice stock need) →
  Σ Nat (λ excess → unitsFromMarket alt ≡
    unitsFromMarket (choice (solvePurchase stock need)) + excess)
optimalExternal {stock} {need} = purchaseOptimal (solvePurchase stock need)

-- Feasible zero purchases are equivalent to physical coverage, in both
-- directions, not a newly declared permission or a Bool assertion.
zeroPurchaseCoverage : ∀ {stock need} (p : PurchaseChoice stock need) →
  unitsFromMarket p ≡ zero → Σ Nat (λ r → stock ≡ need + r)
zeroPurchaseCoverage p z =
  stockRemaining p ,
  trans (sym (stockConserved p))
    (cong (λ x → x + stockRemaining p)
      (trans (sym (+-identityʳ (unitsFromStock p)))
        (trans (cong (λ x → unitsFromStock p + x) (sym z)) (served p))))

coverageOptimalZero : ∀ {need} (c : InventoryCoverage need) →
  unitsFromMarket (choice (solvePurchase (InventoryCoverage.usableStock c) need)) ≡ zero
coverageOptimalZero c with optimalExternal (abstain c)
... | excess , e = zeroSumLeft excess e
  where
  zeroSumLeft : (x : Nat) {y : Nat} → zero ≡ y + x → y ≡ zero
  zeroSumLeft x {zero} e = refl
  zeroSumLeft x {suc y} ()

-- Reserve/funding/household floors are one shared cut calculus but not
-- the same commodity. Preserve typed coordinate separation at ingress.
data ResourceCoordinate : Set where
  food housing energy compute settlementCash independentDebtCash : ResourceCoordinate

record ResourceCut : Set where
  constructor resource-cut
  field
    resource : ResourceCoordinate
    accessible : Nat
    obligation : Nat

cutResidual : ResourceCut → Nat
cutResidual c = unitsFromMarket (choice
  (solvePurchase (ResourceCut.accessible c) (ResourceCut.obligation c)))

-- Retain the full declared scenario/coordinate domain. Expanding usable
-- stocks by an additive delta preserves any existing feasible allocation.
expandChoice : ∀ {stock need} → PurchaseChoice stock need → (delta : Nat) →
  PurchaseChoice (stock + delta) need
expandChoice p delta =
  purchase-choice (unitsFromStock p) (unitsFromMarket p)
    (stockRemaining p + delta) (served p)
    (trans (sym (+-assoc (unitsFromStock p) (stockRemaining p) delta))
      (cong (λ x → x + delta) (stockConserved p)))

expansionCannotIncreaseMinimalPurchase : (stock need delta : Nat) →
  Σ Nat (λ excess →
    unitsFromMarket (choice (solvePurchase stock need)) ≡
    unitsFromMarket (choice (solvePurchase (stock + delta) need)) + excess)
expansionCannotIncreaseMinimalPurchase stock need delta =
  optimalExternal (expandChoice (choice (solvePurchase stock need)) delta)

-- Two clocks, one debt claim: refinancing can satisfy today's payment while
-- preserving the outstanding principal. It is not independent cash recovery.
record DebtRoll (opening : Nat) : Set where
  constructor debt-roll
  field
    drawn repaid closing : Nat
    principalBalance : opening + drawn ≡ closing + repaid

rollSamePrincipal : (opening repayment : Nat) → DebtRoll opening
rollSamePrincipal opening repayment = debt-roll repayment repayment opening refl

rollPreservesPrincipal : (opening repayment : Nat) →
  DebtRoll.closing (rollSamePrincipal opening repayment) ≡ opening
rollPreservesPrincipal opening repayment = refl

-- Same claim, different settlement accessibility. Conversion is a transfer
-- between mutually exclusive states, not additional underlying issuance.
record CollateralState : Set where
  constructor collateral-state
  field
    accessibleCollateral lockedCollateral : Nat

collateralTotal : CollateralState → Nat
collateralTotal s = CollateralState.accessibleCollateral s + CollateralState.lockedCollateral s

releaseBefore releaseAfter : (free release locked : Nat) → CollateralState
releaseBefore free release locked = collateral-state free (release + locked)
releaseAfter free release locked = collateral-state (free + release) locked

releaseConservesUnderlying : (free release locked : Nat) →
  collateralTotal (releaseBefore free release locked) ≡
  collateralTotal (releaseAfter free release locked)
releaseConservesUnderlying free release locked = sym (+-assoc free release locked)

-- Exact gross prefunding versus sequential reuse counterexample. Two
-- opposite 10-unit payments net to zero; with sequential finality the first
-- payment still needs 10. No implication from zero net to zero liquidity.
data SettlementSchedule : Set where
  grossFirst nettedAtomic : SettlementSchedule

openingCashNeeded : SettlementSchedule → Nat
openingCashNeeded grossFirst = 10
openingCashNeeded nettedAtomic = 0

netObligation : SettlementSchedule → Nat
netObligation _ = 0

netPositionDoesNotDeterminePrefunding :
  Descent.FactorsThrough netObligation openingCashNeeded → ⊥
netPositionDoesNotDeterminePrefunding =
  Descent.nonDescentWitnessBlocksFactorization
    (Descent.consumerNonDescentWitness grossFirst nettedAtomic refl (λ ()))

-- Portfolio payoff incidence: management fees plus residual assets versus
-- liabilities. The manager can receive fees in both regimes even as investor
-- residual deteriorates. Not a claim of universal positive manager profit.
record IntermediationPeriod : Set where
  constructor intermediation-period
  field
    grossAssets fees debtDue : Nat

investorResidual : IntermediationPeriod → Nat
investorResidual p =
  stockRemaining (choice (solvePurchase (IntermediationPeriod.grossAssets p)
    (IntermediationPeriod.fees p + IntermediationPeriod.debtDue p)))

boom bust : IntermediationPeriod
boom = intermediation-period 20 2 10
bust = intermediation-period 12 2 10

feesPersist :
  IntermediationPeriod.fees boom ≡ IntermediationPeriod.fees bust
feesPersist = refl

investorResidualContracts :
  (investorResidual boom ≡ 8) × (investorResidual bust ≡ 0)
investorResidualContracts = refl , refl

------------------------------------------------------------------------
-- Backward temporal cut: minimum opening liquid reserve for a declared
-- ordered stream of already admissible incoming cash and due payments.
-- No future inflow may pay an earlier due amount. A refinancing draw enters
-- only the funding schedule, not the independent-payer schedule.
------------------------------------------------------------------------

gap : Nat → Nat → Nat
gap incoming due = unitsFromMarket (choice (solvePurchase incoming due))

swapTail : (a b c : Nat) → (a + b) + c ≡ (a + c) + b
swapTail a b c = trans (+-assoc a b c)
  (trans (cong (λ x → a + x) (+-comm b c)) (sym (+-assoc a c b)))

openingBalanceFor : ∀ {incoming due} (p : MinimalPurchase incoming due) →
  Σ Nat (λ spare → unitsFromMarket (choice p) + incoming ≡ due + spare)
openingBalanceFor (minimal-purchase (purchase-choice u b r se st) tight) =
  r , trans (cong (λ x → b + x) (sym st))
      (trans (sym (+-assoc b u r))
        (trans (cong (λ x → x + r) (+-comm b u))
          (cong (λ x → x + r) se)))

openingBalance : (incoming due : Nat) →
  Σ Nat (λ spare → gap incoming due + incoming ≡ due + spare)
openingBalance incoming due = openingBalanceFor (solvePurchase incoming due)

openingOptimalFor : ∀ {incoming due} (p : MinimalPurchase incoming due) →
  (opening spare : Nat) → opening + incoming ≡ due + spare →
  Σ Nat (λ excess → opening ≡ unitsFromMarket (choice p) + excess)
openingOptimalFor
  (minimal-purchase (purchase-choice u b r se st) (inj₂ z)) opening spare eq =
  opening , sym (cong (λ x → x + opening) z)
openingOptimalFor
  (minimal-purchase (purchase-choice u b .zero se st) (inj₁ refl)) opening spare eq =
  spare , cancelPrefix u
    (trans (+-comm u opening)
      (trans (cong (λ x → opening + x)
        (trans (sym (+-identityʳ u)) st))
        (trans eq
          (trans (cong (λ x → x + spare) (sym se))
            (+-assoc u b spare)))))

openingOptimal : (incoming due opening spare : Nat) →
  opening + incoming ≡ due + spare →
  Σ Nat (λ excess → opening ≡ gap incoming due + excess)
openingOptimal incoming due = openingOptimalFor (solvePurchase incoming due)

record CashWindow : Set where
  constructor cash-window
  field
    receivedBeforeDue dueNow : Nat

open CashWindow public

minimumOpening : List CashWindow → Nat → Nat
minimumOpening [] floor = floor
minimumOpening (w ∷ ws) floor =
  gap (receivedBeforeDue w) (dueNow w + minimumOpening ws floor)

data CashTrace : Nat → List CashWindow → Nat → Set where
  final : ∀ {opening floor} (extra : Nat) →
    opening ≡ floor + extra → CashTrace opening [] floor
  advance : ∀ {opening closing floor w ws} →
    opening + receivedBeforeDue w ≡ dueNow w + closing →
    CashTrace closing ws floor → CashTrace opening (w ∷ ws) floor

extendTrace : ∀ {opening ws floor} →
  CashTrace opening ws floor → (extra : Nat) → CashTrace (opening + extra) ws floor
extendTrace {floor = floor} (final spare eq) extra =
  final (spare + extra)
    (trans (cong (λ x → x + extra) eq) (+-assoc floor spare extra))
extendTrace {opening = opening}
  (advance {closing = closing} {w = w} eq rest) extra =
  advance
    (trans (swapTail opening extra (receivedBeforeDue w))
      (trans (cong (λ x → x + extra) eq) (+-assoc (dueNow w) closing extra)))
    (extendTrace rest extra)

-- Reverse construction gives a fully feasible trace at the computed lower
-- bound, including the final reserve floor.
minimumTrace : (ws : List CashWindow) (floor : Nat) →
  CashTrace (minimumOpening ws floor) ws floor
minimumTrace [] floor = final zero (sym (+-identityʳ floor))
minimumTrace (w ∷ ws) floor with
  openingBalance (receivedBeforeDue w) (dueNow w + minimumOpening ws floor)
... | spare , eq =
  advance (trans eq (+-assoc (dueNow w) (minimumOpening ws floor) spare))
    (extendTrace (minimumTrace ws floor) spare)

-- Forward proof: any feasible trajectory has opening reserve at least
-- the backward solution. The returned excess is an exact Nat witness.
traceOptimal : ∀ {opening ws floor} → CashTrace opening ws floor →
  Σ Nat (λ excess → opening ≡ minimumOpening ws floor + excess)
traceOptimal (final spare eq) = spare , eq
traceOptimal {opening = opening} {floor = floor}
  (advance {closing = closing} {w = w} {ws = ws} eq rest)
  with traceOptimal rest
... | excess , e =
  openingOptimal (receivedBeforeDue w) (dueNow w + minimumOpening ws floor)
    opening excess
    (trans eq
      (trans (cong (λ x → dueNow w + x) e)
        (sym (+-assoc (dueNow w) (minimumOpening ws floor) excess))))

-- Explicit netting/order negative control: same receipts and payments,
-- different prefix ordering, hence different opening reserve.
earlyDebit lateDebit : List CashWindow
earlyDebit = cash-window 0 10 ∷ cash-window 10 0 ∷ []
lateDebit = cash-window 10 0 ∷ cash-window 0 10 ∷ []

orderingChangesReserve :
  (minimumOpening earlyDebit 0 ≡ 10) × (minimumOpening lateDebit 0 ≡ 0)
orderingChangesReserve = refl , refl

-- Anticipatory preparation is not a scalar prediction. For every declared
-- future window sequence, expansion of reserves preserves its feasible trace.
scenarioExpansion : ∀ {Scenario : Set} {opening floor : Nat}
  (schedule : Scenario → List CashWindow) →
  ((s : Scenario) → CashTrace opening (schedule s) floor) →
  (extra : Nat) →
  (s : Scenario) → CashTrace (opening + extra) (schedule s) floor
scenarioExpansion schedule viable extra s = extendTrace (viable s) extra

-- Aggregate inflation cannot identify a principal causal contribution even
-- in an additive nonnegative toy model. Actual contributions can interact
-- and have signs; no empirical share is obtained from this fixture.
data InflationWorld : Set where
  aiDominant otherDominant : InflationWorld

aiContribution : InflationWorld → Nat
aiContribution aiDominant = 4
aiContribution otherDominant = 1

otherContribution : InflationWorld → Nat
otherContribution aiDominant = 2
otherContribution otherDominant = 5

totalInflation : InflationWorld → Nat
totalInflation w = aiContribution w + otherContribution w

aiIsMajority : InflationWorld → Bool
aiIsMajority w = atLeast (aiContribution w) (suc (otherContribution w))

totalCannotIdentifyPrincipalCause :
  Descent.FactorsThrough totalInflation aiIsMajority → ⊥
totalCannotIdentifyPrincipalCause =
  Descent.nonDescentWitnessBlocksFactorization
    (Descent.consumerNonDescentWitness aiDominant otherDominant refl (λ ()))

------------------------------------------------------------------------
-- Actual receiver welds: typed units, 369 comparison geometry, ultimate
-- payer conductance and robust multi-scenario reserve.
------------------------------------------------------------------------

typedGap : ∀ {u} → Q.Quantity u → Q.Quantity u → Q.Quantity u
typedGap a b = Q.qty (gap (Q.magnitude a) (Q.magnitude b))

typedOpeningBalance : ∀ {u} (a b : Q.Quantity u) →
  Σ (Q.Quantity u) (λ spare → typedGap a b Q.⊕ a ≡ b Q.⊕ spare)
typedOpeningBalance a b with openingBalance (Q.magnitude a) (Q.magnitude b)
... | spare , eq = Q.qty spare , cong Q.qty eq

reading : ∀ {stock need} → PurchaseChoice stock need → Base.TriTruth
reading (purchase-choice used (suc bought) spare se st) = Base.tri-low
reading (purchase-choice used zero zero se st) = Base.tri-mid
reading (purchase-choice used zero (suc spare) se st) = Base.tri-high

cutReading : ResourceCut → Base.TriTruth
cutReading c = reading (choice (solvePurchase
  (ResourceCut.accessible c) (ResourceCut.obligation c)))

-- The third coordinate is computed from the candidate material state.
-- Keep both original positions and the full underlying receipts.
materialComparison : ResourceCut → ResourceCut → ResourceCut → Synthesis.SynthesisChoice27
materialComparison a b candidate =
  Synthesis.makeSynthesisChoice (cutReading a) (cutReading b) (cutReading candidate)

materialComparisonRetainsInputs : (a b candidate : ResourceCut) →
  Synthesis.comparisonOfSynthesis (materialComparison a b candidate) ≡
  (cutReading a , cutReading b)
materialComparisonRetainsInputs a b candidate =
  Synthesis.comparisonBoundaryRetained (cutReading a) (cutReading b) (cutReading candidate)

materialComparisonRetainsCandidate : (a b candidate : ResourceCut) →
  Synthesis.synthesisCoordinate (materialComparison a b candidate) ≡ cutReading candidate
materialComparisonRetainsCandidate a b candidate =
  Synthesis.synthesisCoordinateRetained (cutReading a) (cutReading b) (cutReading candidate)

-- No arbitrary same-currency comparison across economic perimeters: the
-- lot acquisition owner must already validate source, settlement and scope.
record OriginWindow : Set where
  constructor origin-window
  field
    receipts : List Payer.CashLot
    costsAndServiceDue : Nat

open OriginWindow public

grossSchedule : List OriginWindow → List CashWindow
grossSchedule [] = []
grossSchedule (w ∷ ws) =
  cash-window (Payer.grossCash (receipts w)) (costsAndServiceDue w) ∷ grossSchedule ws

terminalSchedule : List OriginWindow → List CashWindow
terminalSchedule [] = []
terminalSchedule (w ∷ ws) =
  cash-window (Payer.terminalCash (receipts w)) (costsAndServiceDue w) ∷ terminalSchedule ws

-- All independently cash-covered schedules are also gross-cash covered
-- when gross receipts add nonnegative settled lots before the same deadlines.
-- Reverse is false; refinancing does not imply terminal revenue.
liftTerminalTrace : ∀ {opening floor} (ws : List OriginWindow) →
  CashTrace opening (terminalSchedule ws) floor →
  CashTrace opening (grossSchedule ws) floor
liftTerminalTrace [] (final spare eq) = final spare eq
liftTerminalTrace {opening = opening} (w ∷ ws)
  (advance {closing = closing} eq rest) =
  advance
    (trans (cong (λ x → opening + x) (Payer.grossCashPartition (receipts w)))
      (trans (sym (+-assoc opening (Payer.terminalCash (receipts w))
        (Payer.unvalidatedCash (receipts w))))
        (trans (cong (λ x → x + Payer.unvalidatedCash (receipts w)) eq)
          (+-assoc (costsAndServiceDue w) closing (Payer.unvalidatedCash (receipts w))))))
    (extendTrace (liftTerminalTrace ws rest) (Payer.unvalidatedCash (receipts w)))

independentReserveDominatesGross : (ws : List OriginWindow) (floor : Nat) →
  Σ Nat (λ excess → minimumOpening (terminalSchedule ws) floor ≡
    minimumOpening (grossSchedule ws) floor + excess)
independentReserveDominatesGross ws floor =
  traceOptimal (liftTerminalTrace ws (minimumTrace (terminalSchedule ws) floor))

refinancedWindow : List OriginWindow
refinancedWindow = origin-window
  (Payer.cash-lot 4 Payer.terminalCustomerCash ∷
   Payer.cash-lot 6 Payer.debtDrawCash ∷ []) 10 ∷ []

fundingCoverageNotTerminalCoverage :
  (minimumOpening (grossSchedule refinancedWindow) 0 ≡ 0) ×
  (minimumOpening (terminalSchedule refinancedWindow) 0 ≡ 6)
fundingCoverageNotTerminalCoverage = refl , refl

-- Exact robust reserve is the maximum of the per-scenario minima. No
-- probabilities, unique optimum policy or exhaustive real-world scenario
-- coverage are manufactured. Different units require separate instances.
maxReserve : Nat → Nat → Nat
maxReserve a b = a + gap a b

maxRight : (a b : Nat) →
  Σ Nat (λ spare → maxReserve a b ≡ b + spare)
maxRight a b with openingBalance a b
... | spare , eq = spare , trans (+-comm a (gap a b)) eq

maxOptimal : (a b opening ea eb : Nat) →
  opening ≡ a + ea → opening ≡ b + eb →
  Σ Nat (λ extra → opening ≡ maxReserve a b + extra)
maxOptimal a b opening ea eb first second with
  openingOptimal a b ea eb (trans (+-comm ea a) (trans (sym first) second))
... | extra , e =
  extra , trans first
    (trans (cong (λ x → a + x) e) (sym (+-assoc a (gap a b) extra)))

AllTraces : Nat → Nat → List (List CashWindow) → Set
AllTraces opening floor [] = ⊤
AllTraces opening floor (ws ∷ scenarios) =
  CashTrace opening ws floor × AllTraces opening floor scenarios

worstOpening : List (List CashWindow) → Nat → Nat
worstOpening [] floor = 0
worstOpening (ws ∷ scenarios) floor =
  maxReserve (minimumOpening ws floor) (worstOpening scenarios floor)

extendAll : ∀ {opening floor} (scenarios : List (List CashWindow)) →
  AllTraces opening floor scenarios → (extra : Nat) →
  AllTraces (opening + extra) floor scenarios
extendAll [] traces extra = tt
extendAll (ws ∷ scenarios) (trace , rest) extra =
  extendTrace trace extra , extendAll scenarios rest extra

allAtWorst : (scenarios : List (List CashWindow)) (floor : Nat) →
  AllTraces (worstOpening scenarios floor) floor scenarios
allAtWorst [] floor = tt
allAtWorst (ws ∷ scenarios) floor with
  maxRight (minimumOpening ws floor) (worstOpening scenarios floor)
... | spare , eq =
  extendTrace (minimumTrace ws floor)
    (gap (minimumOpening ws floor) (worstOpening scenarios floor)) ,
  subst (λ n → AllTraces n floor scenarios) (sym eq)
    (extendAll scenarios (allAtWorst scenarios floor) spare)

allTraceOptimal : ∀ {opening floor} (scenarios : List (List CashWindow)) →
  AllTraces opening floor scenarios →
  Σ Nat (λ extra → opening ≡ worstOpening scenarios floor + extra)
allTraceOptimal {opening = opening} [] traces = opening , refl
allTraceOptimal {opening = opening} {floor = floor}
  (ws ∷ scenarios) (trace , rest) with traceOptimal trace | allTraceOptimal scenarios rest
... | a , ea | b , eb =
  maxOptimal (minimumOpening ws floor) (worstOpening scenarios floor)
    opening a b ea eb

robustSettlementControl :
  worstOpening (lateDebit ∷ earlyDebit ∷ []) 0 ≡ 10
robustSettlementControl = refl

------------------------------------------------------------------------
-- Intermediate survival floors, not just endpoint feasibility. A schedule
-- may be terminally solvent yet fail the household / liquidity floor early.
------------------------------------------------------------------------
record FloorWindow : Set where
  constructor floor-window
  field
    incomingBeforeDue paymentDue floorAfter : Nat

open FloorWindow public

minimumFloorOpening : List FloorWindow → Nat → Nat
minimumFloorOpening [] floor = floor
minimumFloorOpening (w ∷ ws) floor =
  gap (incomingBeforeDue w)
    (paymentDue w + maxReserve (floorAfter w) (minimumFloorOpening ws floor))

data FloorTrace : Nat → List FloorWindow → Nat → Set where
  floorFinal : ∀ {opening floor} (extra : Nat) →
    opening ≡ floor + extra → FloorTrace opening [] floor
  floorAdvance : ∀ {opening closing floor w ws} →
    opening + incomingBeforeDue w ≡ paymentDue w + closing →
    (floorExcess : Nat) → closing ≡ floorAfter w + floorExcess →
    FloorTrace closing ws floor → FloorTrace opening (w ∷ ws) floor

extendFloorTrace : ∀ {opening ws floor} →
  FloorTrace opening ws floor → (extra : Nat) →
  FloorTrace (opening + extra) ws floor
extendFloorTrace {floor = floor} (floorFinal spare eq) extra =
  floorFinal (spare + extra)
    (trans (cong (λ x → x + extra) eq) (+-assoc floor spare extra))
extendFloorTrace {opening = opening}
  (floorAdvance {closing = closing} {w = w} eq spare floorEq rest) extra =
  floorAdvance
    (trans (swapTail opening extra (incomingBeforeDue w))
      (trans (cong (λ x → x + extra) eq) (+-assoc (paymentDue w) closing extra)))
    (spare + extra)
    (trans (cong (λ x → x + extra) floorEq) (+-assoc (floorAfter w) spare extra))
    (extendFloorTrace rest extra)

minimumFloorTrace : (ws : List FloorWindow) (floor : Nat) →
  FloorTrace (minimumFloorOpening ws floor) ws floor
minimumFloorTrace [] floor = floorFinal zero (sym (+-identityʳ floor))
minimumFloorTrace (w ∷ ws) floor with
  openingBalance (incomingBeforeDue w)
    (paymentDue w + maxReserve (floorAfter w) (minimumFloorOpening ws floor))
  | maxRight (floorAfter w) (minimumFloorOpening ws floor)
... | spare , eq | tailSpare , tailEq =
  floorAdvance
    (trans eq (+-assoc (paymentDue w)
      (maxReserve (floorAfter w) (minimumFloorOpening ws floor)) spare))
    (gap (floorAfter w) (minimumFloorOpening ws floor) + spare)
    (+-assoc (floorAfter w) (gap (floorAfter w) (minimumFloorOpening ws floor)) spare)
    (subst (λ n → FloorTrace n ws floor)
      (sym (cong (λ x → x + spare) tailEq))
      (extendFloorTrace (extendFloorTrace (minimumFloorTrace ws floor) tailSpare) spare))

floorTraceOptimal : ∀ {opening ws floor} →
  FloorTrace opening ws floor →
  Σ Nat (λ extra → opening ≡ minimumFloorOpening ws floor + extra)
floorTraceOptimal (floorFinal spare eq) = spare , eq
floorTraceOptimal {opening = opening} {floor = floor}
  (floorAdvance {closing = closing} {w = w} {ws = ws} eq spare floorEq rest)
  with floorTraceOptimal rest
... | tailExtra , tailEq with
  maxOptimal (floorAfter w) (minimumFloorOpening ws floor)
    closing spare tailExtra floorEq tailEq
... | extra , closeEq =
  openingOptimal (incomingBeforeDue w)
    (paymentDue w + maxReserve (floorAfter w) (minimumFloorOpening ws floor))
    opening extra
    (trans eq
      (trans (cong (λ x → paymentDue w + x) closeEq)
        (sym (+-assoc (paymentDue w)
          (maxReserve (floorAfter w) (minimumFloorOpening ws floor)) extra))))

earlySurvivalFloor : List FloorWindow
earlySurvivalFloor = floor-window 0 0 5 ∷ floor-window 5 0 0 ∷ []

intermediateFloorCannotBeErased :
  minimumFloorOpening earlySurvivalFloor 0 ≡ 5
intermediateFloorCannotBeErased = refl

------------------------------------------------------------------------
-- Binding shared physical pool: exact displacement, not an empirical claim
-- that a data-centre project always displaces a residential project.
------------------------------------------------------------------------
cancelSuffix : (k : Nat) {a b : Nat} → a + k ≡ b + k → a ≡ b
cancelSuffix k {a} {b} e =
  cancelPrefix k (trans (+-comm k a) (trans e (+-comm b k)))

bindingPoolDisplacement : (oldEssential newEssential oldDiscretionary delta : Nat) →
  oldEssential + oldDiscretionary ≡ newEssential + (oldDiscretionary + delta) →
  oldEssential ≡ newEssential + delta
bindingPoolDisplacement oldEssential newEssential oldDiscretionary delta e =
  cancelSuffix oldDiscretionary
    (trans e (trans (cong (λ x → newEssential + x) (+-comm oldDiscretionary delta))
      (sym (+-assoc newEssential delta oldDiscretionary))))

-- The theorem requires a fixed fully allocated pool. Capacity expansion,
-- slack, substitution, additional imports and time changes must be modelled
-- before attributing observed housing displacement to discretionary demand.
typedBindingPoolDisplacement : ∀ {u}
  (oldEssential newEssential oldDiscretionary delta : Q.Quantity u) →
  oldEssential Q.⊕ oldDiscretionary ≡
    newEssential Q.⊕ (oldDiscretionary Q.⊕ delta) →
  oldEssential ≡ newEssential Q.⊕ delta
typedBindingPoolDisplacement (Q.qty a) (Q.qty b) (Q.qty c) (Q.qty d) eq =
  cong Q.qty (bindingPoolDisplacement a b c d (cong Q.magnitude eq))

-- Direct producer-to-consumer attachment: consume the conserved root trace,
-- not a manually re-entered cash total. Independent root admission remains
-- separate from the arithmetic trace and source-lot IDs must be unique.
rootWindow : ∀ {opening remaining} → Payer.CashOrigin →
  Payer.RootBudgetTrace opening remaining → Nat → OriginWindow
rootWindow o trace due = origin-window (Payer.cutLots o trace) due

rootWindowConserved : ∀ {opening remaining} (o : Payer.CashOrigin)
  (trace : Payer.RootBudgetTrace opening remaining) (due : Nat) →
  Payer.grossCash (receipts (rootWindow o trace due)) + remaining ≡ opening
rootWindowConserved o trace due = Payer.rootBudgetConserved o trace

rootWindowTerminalConserved : ∀ {opening remaining}
  (trace : Payer.RootBudgetTrace opening remaining) (due : Nat) →
  Payer.terminalCash (receipts (rootWindow Payer.terminalCustomerCash trace due)) +
    remaining ≡ opening
rootWindowTerminalConserved trace due = Payer.terminalRootBudgetConserved trace

-- Compare purchasing power by cross-products, without integer division.
-- Inputs must be positive-denominator same-reference dated prices.
relativeNondecreasing : RelativePrice → RelativePrice → Bool
relativeNondecreasing a b = atLeast
  (RelativePrice.asset b * RelativePrice.reference a)
  (RelativePrice.asset a * RelativePrice.reference b)
