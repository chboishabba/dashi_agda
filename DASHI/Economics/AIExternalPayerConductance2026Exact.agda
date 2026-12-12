module DASHI.Economics.AIExternalPayerConductance2026Exact where

open import DASHI.Core.Prelude

import DASHI.Economics.ReflexiveFlowValidationExact as Flow
import DASHI.Economics.AICapitalRecoveryEntanglement2026Exact as Capital

------------------------------------------------------------------------
-- TERMINAL-PAYER CONDUCTANCE INTERFACE
--
-- Graph conductance is used here as an economic analogy/interface: how much
-- weighted flow crosses from the internally financing AI component to declared
-- external terminal payers.  No numeric conductance is asserted without a
-- concrete weighted graph and a source-backed terminal-payer partition.
------------------------------------------------------------------------

record TerminalConductanceSystem : Set₁ where
  field
    flowSystem : Flow.EconomicFlowSystem
    partition : Flow.TerminalPayerPartition flowSystem
    InternalWeightedFlow : Set
    ExternalCrossingFlow : Set
    Conductance : Set
    internalWeightedFlow : InternalWeightedFlow
    externalCrossingFlow : ExternalCrossingFlow
    conductance : Conductance

open TerminalConductanceSystem public

record IndependentRevenueFraction : Set₁ where
  field
    TotalRevenue ExternalTerminalRevenue Fraction : Set
    totalRevenue : TotalRevenue
    externalTerminalRevenue : ExternalTerminalRevenue
    fraction : Fraction

record ReflexiveFinancingFraction : Set₁ where
  field
    TotalRevenue ReflexivelyLinkedRevenue Fraction : Set
    totalRevenue : TotalRevenue
    reflexivelyLinkedRevenue : ReflexivelyLinkedRevenue
    fraction : Fraction

record SupplierFinancedDemandFraction : Set₁ where
  field
    TotalPurchases SupplierFinancedPurchases Fraction : Set
    totalPurchases : TotalPurchases
    supplierFinancedPurchases : SupplierFinancedPurchases
    fraction : Fraction

------------------------------------------------------------------------
-- Firewalls.
------------------------------------------------------------------------

data LowConductanceImpliesFakeDemandPermission : Set where
data HighReflexiveFractionImpliesFraudPermission : Set where
data LowIndependentRevenueImpliesZeroSocialValuePermission : Set where

lowConductanceDoesNotAutoProveFakeDemand :
  LowConductanceImpliesFakeDemandPermission → ⊥
lowConductanceDoesNotAutoProveFakeDemand ()

highReflexiveFractionDoesNotAutoProveFraud :
  HighReflexiveFractionImpliesFraudPermission → ⊥
highReflexiveFractionDoesNotAutoProveFraud ()

lowIndependentRevenueDoesNotAutoEraseSocialValue :
  LowIndependentRevenueImpliesZeroSocialValuePermission → ⊥
lowIndependentRevenueDoesNotAutoEraseSocialValue ()

entanglementCalibration : Capital.EntanglementCoordinates
entanglementCalibration = Capital.candidateOctober2026Entanglement

------------------------------------------------------------------------
-- Quantitative cut receiver. The ultimate financing origin must be supplied
-- by an independently verified lot lineage, not inferred from legal payer.
-- Unknown origin remains unresolved, never counted as terminal cash.
------------------------------------------------------------------------
data CashOrigin : Set where
  terminalCustomerCash supplierRecycledCash debtDrawCash unresolvedCash : CashOrigin

record CashLot : Set where
  constructor cash-lot
  field
    amount : Nat
    origin : CashOrigin

open CashLot public

grossCash : List CashLot → Nat
grossCash [] = zero
grossCash (lot ∷ lots) = amount lot + grossCash lots

terminalCash : List CashLot → Nat
terminalCash [] = zero
terminalCash (cash-lot n terminalCustomerCash ∷ lots) = n + terminalCash lots
terminalCash (cash-lot n supplierRecycledCash ∷ lots) = terminalCash lots
terminalCash (cash-lot n debtDrawCash ∷ lots) = terminalCash lots
terminalCash (cash-lot n unresolvedCash ∷ lots) = terminalCash lots

unvalidatedCash : List CashLot → Nat
unvalidatedCash [] = zero
unvalidatedCash (cash-lot n terminalCustomerCash ∷ lots) = unvalidatedCash lots
unvalidatedCash (cash-lot n supplierRecycledCash ∷ lots) = n + unvalidatedCash lots
unvalidatedCash (cash-lot n debtDrawCash ∷ lots) = n + unvalidatedCash lots
unvalidatedCash (cash-lot n unresolvedCash ∷ lots) = n + unvalidatedCash lots

frontSwap : (a b c : Nat) → a + (b + c) ≡ b + (a + c)
frontSwap a b c =
  trans (sym (+-assoc a b c))
    (trans (cong (λ x → x + c) (+-comm a b)) (+-assoc b a c))

-- Exact exhaustive accounting split, not a claim that all unvalidated cash
-- is fraudulent, or that terminal receipts are net profit.
grossCashPartition : (lots : List CashLot) →
  grossCash lots ≡ terminalCash lots + unvalidatedCash lots
grossCashPartition [] = refl
grossCashPartition (cash-lot n terminalCustomerCash ∷ lots) =
  trans (cong (λ x → n + x) (grossCashPartition lots))
    (sym (+-assoc n (terminalCash lots) (unvalidatedCash lots)))
grossCashPartition (cash-lot n supplierRecycledCash ∷ lots) =
  trans (cong (λ x → n + x) (grossCashPartition lots))
    (frontSwap n (terminalCash lots) (unvalidatedCash lots))
grossCashPartition (cash-lot n debtDrawCash ∷ lots) =
  trans (cong (λ x → n + x) (grossCashPartition lots))
    (frontSwap n (terminalCash lots) (unvalidatedCash lots))
grossCashPartition (cash-lot n unresolvedCash ∷ lots) =
  trans (cong (λ x → n + x) (grossCashPartition lots))
    (frontSwap n (terminalCash lots) (unvalidatedCash lots))

-- Origin-preserving split, needed when one cash receipt is allocated across
-- multiple downstream obligations. Does not create a second cash lot.
splitLot : (a b : Nat) → CashOrigin → List CashLot
splitLot a b o = cash-lot a o ∷ cash-lot b o ∷ []

splitGross : (a b : Nat) (o : CashOrigin) →
  grossCash (splitLot a b o) ≡ a + b
splitGross a b o = cong (λ x → a + x) (+-identityʳ b)

splitTerminal : (a b : Nat) (o : CashOrigin) →
  terminalCash (splitLot a b o) ≡
  terminalCash (cash-lot (a + b) o ∷ [])
splitTerminal a b terminalCustomerCash =
  trans (cong (λ x → a + x) (+-identityʳ b)) (sym (+-identityʳ (a + b)))
splitTerminal a b supplierRecycledCash = refl
splitTerminal a b debtDrawCash = refl
splitTerminal a b unresolvedCash = refl

-- Existing direct payer receipt does not by itself identify origin.
-- Admit only the terminal-tagged lot plus disjointness of the declared
-- external and internal payer partitions; upstream lineage remains an
-- independently supplied predicate with its actual witness.
record OriginValidatedExternalReceipt
  (sys : Flow.EconomicFlowSystem)
  (partition : Flow.TerminalPayerPartition sys)
  (seller payer : Flow.Entity sys)
  (lot : CashLot)
  (LineageValidated : CashLot → Set) : Set where
  field
    directReceipt : Flow.ExternalCashReceipt sys partition seller payer
    notInternal : Flow.InternalEcosystemPayer partition payer → ⊥
    terminalOrigin : origin lot ≡ terminalCustomerCash
    lineage : LineageValidated lot

externalOriginReceiptCounts :
  ∀ {sys partition seller payer lot L} →
  OriginValidatedExternalReceipt sys partition seller payer lot L →
  terminalCash (lot ∷ []) ≡ amount lot
externalOriginReceiptCounts {lot = cash-lot n terminalCustomerCash} receipt =
  +-identityʳ n
externalOriginReceiptCounts {lot = cash-lot n supplierRecycledCash} receipt
  with OriginValidatedExternalReceipt.terminalOrigin receipt
... | ()
externalOriginReceiptCounts {lot = cash-lot n debtDrawCash} receipt
  with OriginValidatedExternalReceipt.terminalOrigin receipt
... | ()
externalOriginReceiptCounts {lot = cash-lot n unresolvedCash} receipt
  with OriginValidatedExternalReceipt.terminalOrigin receipt
... | ()

------------------------------------------------------------------------
-- One-root consuming allocation ledger. A cash lineage cannot be counted
-- twice simply because it crosses multiple legal entities or is split.
-- A registered root ID must be unique at the acquisition boundary; the
-- trace proves conservation for that root rather than trusting list totals.
------------------------------------------------------------------------
data RootBudgetTrace : Nat → Nat → Set where
  rootDone : ∀ {remaining} → RootBudgetTrace remaining remaining
  rootSpend : ∀ {opening closing remaining} (paid : Nat) →
    opening ≡ paid + closing →
    RootBudgetTrace closing remaining → RootBudgetTrace opening remaining

cutLots : ∀ {opening remaining} → CashOrigin →
  RootBudgetTrace opening remaining → List CashLot
cutLots o rootDone = []
cutLots o (rootSpend paid eq rest) = cash-lot paid o ∷ cutLots o rest

rootBudgetConserved : ∀ {opening remaining} (o : CashOrigin)
  (trace : RootBudgetTrace opening remaining) →
  grossCash (cutLots o trace) + remaining ≡ opening
rootBudgetConserved o rootDone = refl
rootBudgetConserved {remaining = remaining} o (rootSpend paid eq rest) =
  trans (+-assoc paid (grossCash (cutLots o rest)) remaining)
    (trans (cong (λ x → paid + x) (rootBudgetConserved o rest)) (sym eq))

terminalRootAllTerminal : ∀ {opening remaining}
  (trace : RootBudgetTrace opening remaining) →
  terminalCash (cutLots terminalCustomerCash trace) ≡
  grossCash (cutLots terminalCustomerCash trace)
terminalRootAllTerminal rootDone = refl
terminalRootAllTerminal (rootSpend paid eq rest) =
  cong (λ x → paid + x) (terminalRootAllTerminal rest)

terminalRootBudgetConserved : ∀ {opening remaining}
  (trace : RootBudgetTrace opening remaining) →
  terminalCash (cutLots terminalCustomerCash trace) + remaining ≡ opening
terminalRootBudgetConserved {remaining = remaining} trace =
  trans (cong (λ x → x + remaining) (terminalRootAllTerminal trace))
    (rootBudgetConserved terminalCustomerCash trace)

-- Synthetic original receipt, allocated 4 and 6 exactly once at the cut.
splitTenRoot : RootBudgetTrace 10 0
splitTenRoot = rootSpend 4 refl (rootSpend 6 refl rootDone)

tenRootTerminal : terminalCash (cutLots terminalCustomerCash splitTenRoot) ≡ 10
tenRootTerminal = refl

recycledRootNotTerminal : terminalCash (cutLots supplierRecycledCash splitTenRoot) ≡ 0
recycledRootNotTerminal = refl

-- An attempted repeated full payment from the same root is impossible.
cancelRootPrefix : (n : Nat) {a b : Nat} → n + a ≡ n + b → a ≡ b
cancelRootPrefix zero e = e
cancelRootPrefix (suc n) e = cancelRootPrefix n (suc-injective e)

noDuplicateFullRoot : ∀ {remaining} → 10 ≡ 10 + (10 + remaining) → ⊥
noDuplicateFullRoot e with cancelRootPrefix 10 (trans (+-identityʳ 10) e)
... | ()
