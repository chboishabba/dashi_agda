module DASHI.Economics.CantonTokenisedCollateral20261210Exact where

open import DASHI.Core.Prelude
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Economics.MaterialRepricingStrategicOptionality20261208Exact as M
import DASHI.Economics.AIExternalPayerConductance2026Exact as P
import DASHI.Economics.MacroRivalMultiFactor20261121Exact as R

-- All CC quantities below are integer minimal units, same entity/perimeter,
-- same clock, freely usable before the due event. No price prediction.
-- Borrowed/transferred inventory can enter only with an admitted receipt.
record BurnInventory : Set where
  constructor inventory
  field
    openingCC availableRewards otherAvailableCC : Nat
    dueBurn requiredClosingInventory : Nat

usable : BurnInventory → Nat
usable i = BurnInventory.openingCC i +
  (BurnInventory.availableRewards i + BurnInventory.otherAvailableCC i)

obligation : BurnInventory → Nat
obligation i = BurnInventory.dueBurn i + BurnInventory.requiredClosingInventory i

minimumAcquisition : BurnInventory → Nat
minimumAcquisition i = M.gap (usable i) (obligation i)

-- Reuse the original reverse cut, not a parallel tokenomics solver.
acquisitionOptimal : (i : BurnInventory) →
  (alternative : M.PurchaseChoice (usable i) (obligation i)) →
  Σ Nat (λ excess → M.unitsFromMarket alternative ≡
    minimumAcquisition i + excess)
acquisitionOptimal i = M.optimalExternal

inventoryExpansion : (stock need delta : Nat) →
  Σ Nat (λ excess → M.gap stock need ≡ M.gap (stock + delta) need + excess)
inventoryExpansion = M.expansionCannotIncreaseMinimalPurchase

-- Same gross burn, unequal minimum incremental procurement.
-- Synthetic one-window witnesses, not observations of Canton.
data BurnWorld : Set where
  fundedByInventory freshProcurement : BurnWorld

inventoryOf : BurnWorld → BurnInventory
inventoryOf fundedByInventory = inventory 10 0 0 10 0
inventoryOf freshProcurement = inventory 0 0 0 10 0

observedBurn : BurnWorld → Nat
observedBurn w = BurnInventory.dueBurn (inventoryOf w)

acquisition : BurnWorld → Nat
acquisition w = minimumAcquisition (inventoryOf w)

sameBurnDifferentProcurement : D.ConsumerNonDescentWitness observedBurn acquisition
sameBurnDifferentProcurement =
  D.consumerNonDescentWitness fundedByInventory freshProcurement refl (λ ())

burnDoesNotDetermineProcurement :
  D.FactorsThrough observedBurn acquisition → ⊥
burnDoesNotDetermineProcurement =
  D.nonDescentWitnessBlocksFactorization sameBurnDifferentProcurement

-- Same cash gross, different independently funded cash. Reuse owner tags;
-- the tags are not self-authenticating. CC and fiat amounts are not equated.
data CashWorld : Set where
  independentlyFunded rewardRecycled : CashWorld

acquisitionLots : CashWorld → List P.CashLot
acquisitionLots independentlyFunded = P.cash-lot 10 P.terminalCustomerCash ∷ []
acquisitionLots rewardRecycled = P.cash-lot 10 P.supplierRecycledCash ∷ []

grossPurchaseCash : CashWorld → Nat
grossPurchaseCash w = P.grossCash (acquisitionLots w)

terminalPurchaseCash : CashWorld → Nat
terminalPurchaseCash w = P.terminalCash (acquisitionLots w)

purchaseCashPartition : (lots : List P.CashLot) →
  P.grossCash lots ≡ P.terminalCash lots + P.unvalidatedCash lots
purchaseCashPartition = P.grossCashPartition

grossCashNotExternalDemand :
  D.FactorsThrough grossPurchaseCash terminalPurchaseCash → ⊥
grossCashNotExternalDemand = D.nonDescentWitnessBlocksFactorization
  (D.consumerNonDescentWitness independentlyFunded rewardRecycled refl (λ ()))

-- Distinguish actual supply conservation from liquidity lockup.
-- Nonnegative units; no netting of burn and mint before custody receipts.
record SupplyWindow : Set where
  field
    opening minted burned closing : Nat
    supplyBalance : opening + minted ≡ closing + burned

-- Governance and underlying security representation are independent.
collateralReleaseConservesClaim : (free released locked : Nat) →
  M.collateralTotal (M.releaseBefore free released locked) ≡
  M.collateralTotal (M.releaseAfter free released locked)
collateralReleaseConservesClaim = M.releaseConservesUnderlying

-- Same activity with distinct settlement network. No automatic CC fee on Besu.
data Rail : Set where
  cantonMainNet otherRail : Rail

record Workload : Set where
  constructor workload
  field
    rail : Rail
    bytes : Nat

-- Route-qualified usage, not a burn receipt and not a pricing formula.
cantonBytes : Workload → Nat
cantonBytes (workload cantonMainNet n) = n
cantonBytes (workload otherRail n) = zero

nominalBytes : Workload → Nat
nominalBytes = Workload.bytes

nominalTrafficNotCantonTraffic :
  D.FactorsThrough nominalBytes cantonBytes → ⊥
nominalTrafficNotCantonTraffic = D.nonDescentWitnessBlocksFactorization
  (D.consumerNonDescentWitness (workload cantonMainNet 10)
    (workload otherRail 10) refl (λ ()))

-- Phase-1 obligation is a due-window receipt, not an assertion of enforcement.
-- Keep issuer, pricing version, interval, reporting/actual burn and provenance
-- as indexed inputs. Discounts and conversion rounding are upstream evidence.
record DueWindow (SourceKey : Set) : Set where
  field
    key : SourceKey
    activity : Workload
    reportedBytes billableBytes : Nat
    dueCC actualBurnCC : Nat

settled : ∀ {K} → DueWindow K → Nat
settled = DueWindow.actualBurnCC

arrears : ∀ {K} → DueWindow K → Nat
arrears w = M.gap (settled w) (DueWindow.dueCC w)

-- Existing intent firewall applies unchanged to the macro observation.
intentStillNotIdentified :
  D.FactorsThrough R.observation R.regime → ⊥
intentStillNotIdentified = R.noTotalIntentClassifier

-- Synthetic checks of the exact reduction, not chain data.
inventoryCanPayWithoutBuying : acquisition fundedByInventory ≡ 0
inventoryCanPayWithoutBuying = refl

emptyInventoryNeedsTen : acquisition freshProcurement ≡ 10
emptyInventoryNeedsTen = refl

-- Schedule reuse in CC units only. Receipts cannot be counted before due.
minimumScheduledInventory : List M.FloorWindow → Nat → Nat
minimumScheduledInventory = M.minimumFloorOpening

scheduledInventoryOptimal : ∀ {opening ws floor} →
  M.FloorTrace opening ws floor →
  Σ Nat (λ extra → opening ≡ minimumScheduledInventory ws floor + extra)
scheduledInventoryOptimal = M.floorTraceOptimal

earlyBurn lateBurn : List M.FloorWindow
earlyBurn = M.floor-window 0 10 0 ∷ M.floor-window 10 0 0 ∷ []
lateBurn = M.floor-window 10 0 0 ∷ M.floor-window 0 10 0 ∷ []

sameTotalsDifferentOpening :
  (minimumScheduledInventory earlyBurn 0 ≡ 10) ×
  (minimumScheduledInventory lateBurn 0 ≡ 0)
sameTotalsDifferentOpening = refl , refl

-- Fixed-horizon, comparable-risk cost scenarios, all in fiat minimal units.
-- These are incremental costs relative to the same service, including
-- procurement, carry, shortfall, liquidity risk and compliance. Benefits
-- are admitted fee savings/rewards, not mark-to-market hypothetical gains.
record CommitmentComparison : Set where
  constructor commitment
  field
    feeSavings realisedRewardBenefit
    carryingCost shortfallCost riskAndComplianceCost : Nat

benefit : CommitmentComparison → Nat
benefit c = CommitmentComparison.feeSavings c +
  CommitmentComparison.realisedRewardBenefit c

cost : CommitmentComparison → Nat
cost c = CommitmentComparison.carryingCost c +
  (CommitmentComparison.shortfallCost c + CommitmentComparison.riskAndComplianceCost c)

-- A surplus and a deficit are distinct, unsigned residuals of one cut.
uncoveredCost : CommitmentComparison → Nat
uncoveredCost c = M.gap (benefit c) (cost c)

surplusBenefit : CommitmentComparison → Nat
surplusBenefit c = M.gap (cost c) (benefit c)

positiveCase negativeCase : CommitmentComparison
positiveCase = commitment 8 1 3 1 2
negativeCase = commitment 8 1 3 6 2

sameSavingsOppositeDecision :
  (surplusBenefit positiveCase ≡ 3) ×
  (uncoveredCost negativeCase ≡ 2)
sameSavingsOppositeDecision = refl , refl
