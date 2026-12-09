module DASHI.Governance.RelationalFederationTemporalReproductionExact where

-- Conditional same-state trajectory binding. Finance and physical quantities
-- remain independent; a viable aggregate cannot substitute for a local floor.
open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-assoc; +-comm)
open import Relation.Binary.PropositionalEquality using (cong; sym; trans)
open import Data.Vec using (Vec)
open import Data.Fin using (Fin)
import Data.List as L
import DASHI.Environment.QuantitiesConservation as Q
import DASHI.Environment.SpatialTransport as S
import DASHI.Governance.RelationalFederationLESTemporalExact as T
import DASHI.Governance.RelationalFederationCircularReproductionExact as F
import DASHI.Governance.FederatedSubsidiarityGovernanceExact as Base
import DASHI.Governance.RelationalFederationScopedViabilityExact as Scope
import DASHI.Governance.RelationalFederationSystemVOptionConeExact as Option

-- Explicit AUD cents; cross-currency conversion is not licensed here.
record FinanceFrame : Set where
  constructor financeFrame
  field
    time : ℕ
    cash principal : Q.Quantity Q.audCents

open FinanceFrame public

record FinanceWindow (a b : FinanceFrame) : Set where
  field
    advances : suc (time a) ≤ time b
    service grants draw internalIn internalOut operating maintenance care interest repaid : ℕ
    cashFloor principalDue : ℕ
    cashReceipt : F.FinancePeriod
      (Q.magnitude (cash a)) service grants draw internalIn internalOut
      operating maintenance care interest repaid (Q.magnitude (cash b))
    debtReceipt : F.LiabilityPeriod
      (Q.magnitude (principal a)) draw repaid (Q.magnitude (principal b))
    openingReserve : cashFloor ≤ Q.magnitude (cash a)
    closingReserve : cashFloor ≤ Q.magnitude (cash b)
    duePaid : principalDue ≤ repaid

open FinanceWindow public

debtStep : ∀ {a b} (p : FinanceWindow a b) →
  Q.magnitude (principal a) + draw p ≡ Q.magnitude (principal b) + repaid p
debtStep {b = b} p =
  trans (F.LiabilityPeriod.principalBalance (debtReceipt p))
    (+-comm (repaid p) (Q.magnitude (principal b)))

sum : L.List ℕ → ℕ
sum L.[] = zero
sum (x L.∷ xs) = x + sum xs

sumWith : L.List ℕ → ℕ → ℕ
sumWith L.[] end = end
sumWith (x L.∷ xs) end = x + sumWith xs end

sumWithEnd : (xs : L.List ℕ) (end : ℕ) →
  sumWith xs end ≡ end + sum xs
sumWithEnd L.[] end = +-comm zero end
sumWithEnd (x L.∷ xs) end =
  trans (cong (x +_) (sumWithEnd xs end))
    (trans (sym (+-assoc x end (sum xs)))
      (trans (cong (_+ sum xs) (+-comm x end))
        (+-assoc end x (sum xs))))

cashIn : ∀ {a b} → FinanceWindow a b → ℕ
cashIn p = service p + (grants p + (draw p + internalIn p))

cashOutList : ∀ {a b} → FinanceWindow a b → L.List ℕ
cashOutList p =
  internalOut p L.∷ operating p L.∷ maintenance p L.∷ care p L.∷
  interest p L.∷ repaid p L.∷ L.[]

cashOut : ∀ {a b} → FinanceWindow a b → ℕ
cashOut p = sum (cashOutList p)

cashStep : ∀ {a b} (p : FinanceWindow a b) →
  Q.magnitude (cash a) + cashIn p ≡ Q.magnitude (cash b) + cashOut p
cashStep {b = b} p =
  trans (F.FinancePeriod.cashBalance (cashReceipt p))
    (sumWithEnd (cashOutList p) (Q.magnitude (cash b)))

data FinanceTrace : FinanceFrame → FinanceFrame → Set where
  done : ∀ {a} → FinanceTrace a a
  next : ∀ {a b c} → FinanceWindow a b → FinanceTrace b c → FinanceTrace a c

traceDraw : ∀ {a b} → FinanceTrace a b → ℕ
traceDraw done = zero
traceDraw (next p ps) = draw p + traceDraw ps

traceRepay : ∀ {a b} → FinanceTrace a b → ℕ
traceRepay done = zero
traceRepay (next p ps) = repaid p + traceRepay ps

traceCashIn : ∀ {a b} → FinanceTrace a b → ℕ
traceCashIn done = zero
traceCashIn (next p ps) = cashIn p + traceCashIn ps

traceCashOut : ∀ {a b} → FinanceTrace a b → ℕ
traceCashOut done = zero
traceCashOut (next p ps) = cashOut p + traceCashOut ps

debtTrajectory : ∀ {a b} (ps : FinanceTrace a b) →
  Q.magnitude (principal a) + traceDraw ps ≡
  Q.magnitude (principal b) + traceRepay ps
debtTrajectory done = refl
debtTrajectory {a} {c} (next {b = b} p ps) =
  T.splice (Q.magnitude (principal a)) (Q.magnitude (principal b))
    (Q.magnitude (principal c)) (draw p) (traceDraw ps)
    (repaid p) (traceRepay ps) (debtStep p) (debtTrajectory ps)

cashTrajectory : ∀ {a b} (ps : FinanceTrace a b) →
  Q.magnitude (cash a) + traceCashIn ps ≡ Q.magnitude (cash b) + traceCashOut ps
cashTrajectory done = refl
cashTrajectory {a} {c} (next {b = b} p ps) =
  T.splice (Q.magnitude (cash a)) (Q.magnitude (cash b))
    (Q.magnitude (cash c)) (cashIn p) (traceCashIn ps)
    (cashOut p) (traceCashOut ps) (cashStep p) (cashTrajectory ps)

appendFinance : ∀ {a b c} → FinanceTrace a b → FinanceTrace b c → FinanceTrace a c
appendFinance done q = q
appendFinance (next p ps) q = next p (appendFinance ps q)

-- One independently chosen physical resource per instantiation; multiple
-- units use separate instances. Each finance site must map to the same time.
record Projection {State : Set} {n : ℕ}
  (u : Q.Unit) (nodes : Vec S.SpatialNode n) : Set where
  field
    material : State → T.Frame u nodes
    finances : State → Fin n → FinanceFrame
    sameClock : (s : State) (i : Fin n) → time (finances s i) ≡ T.time (material s)

open Projection public

-- Consume an actual edge witness, including its admission. This constructor
-- is a contract to be inhabited by native producers, not fabricated from
-- endpoint equality. Each step has material and local finance receipts.
record EdgeLedgers {State ScopeID : Set} {n : ℕ} {u : Q.Unit}
  {nodes : Vec S.SpatialNode n} {ts : Base.TransitionSystem State}
  {e : Scope.ScopedExtension State ScopeID}
  (c : Scope.ScopedStepContract ts e) (p : Projection {State} u nodes)
  : Set where
  field
    period : ∀ {k s t} → Base.step (Scope.admittedSystem c) k s t →
      T.Period (material p s) (material p t)
    floor : ∀ {k s t} → Base.step (Scope.admittedSystem c) k s t → Vec ℕ n
    startFloor : ∀ {k s t} (edge : Base.step (Scope.admittedSystem c) k s t) →
      T.Above (floor edge) (T.stock (material p s))
    endFloor : ∀ {k s t} (edge : Base.step (Scope.admittedSystem c) k s t) →
      T.Above (floor edge) (T.stock (material p t))
    financePeriod : ∀ {k s t} → Base.step (Scope.admittedSystem c) k s t →
      (i : Fin n) → FinanceWindow (finances p s i) (finances p t i)

open EdgeLedgers public

materialPath :
  ∀ {State ScopeID : Set} {n u} {nodes : Vec S.SpatialNode n}
    {ts : Base.TransitionSystem State} {e : Scope.ScopedExtension State ScopeID}
    {c : Scope.ScopedStepContract ts e} {p : Projection {State} u nodes} →
  EdgeLedgers c p → ∀ {s t} → Base.Reachable (Scope.admittedSystem c) s t →
  T.Trace (material p s) (material p t)
materialPath ledger Base.reachableRefl = T.done
materialPath ledger (Base.reachableByStep edge) =
  T.next (period ledger edge) (floor ledger edge)
    (startFloor ledger edge) (endFloor ledger edge) T.done
materialPath ledger (Base.reachableTrans x y) =
  T.appendTrace (materialPath ledger x) (materialPath ledger y)

financePath :
  ∀ {State ScopeID : Set} {n u} {nodes : Vec S.SpatialNode n}
    {ts : Base.TransitionSystem State} {e : Scope.ScopedExtension State ScopeID}
    {c : Scope.ScopedStepContract ts e} {p : Projection {State} u nodes} →
  EdgeLedgers c p → ∀ {s t} → Base.Reachable (Scope.admittedSystem c) s t →
  (i : Fin n) → FinanceTrace (finances p s i) (finances p t i)
financePath ledger Base.reachableRefl i = done
financePath ledger (Base.reachableByStep edge) i = next (financePeriod ledger edge i) done
financePath ledger (Base.reachableTrans x y) i =
  appendFinance (financePath ledger x i) (financePath ledger y i)

candidateMaterial :
  ∀ {State ScopeID : Set} {n u} {nodes : Vec S.SpatialNode n}
    {ts : Base.TransitionSystem State} {e : Scope.ScopedExtension State ScopeID}
    {c : Scope.ScopedStepContract ts e} {p : Projection {State} u nodes} {s} →
  EdgeLedgers c p → (candidate : Option.CandidatePath c s) →
  T.Trace (material p s) (material p (Option.CandidatePath.target candidate))
candidateMaterial ledger candidate =
  materialPath ledger (Option.CandidatePath.admittedPath candidate)

candidateFinance :
  ∀ {State ScopeID : Set} {n u} {nodes : Vec S.SpatialNode n}
    {ts : Base.TransitionSystem State} {e : Scope.ScopedExtension State ScopeID}
    {c : Scope.ScopedStepContract ts e} {p : Projection {State} u nodes} {s} →
  EdgeLedgers c p → (candidate : Option.CandidatePath c s) → (i : Fin n) →
  FinanceTrace (finances p s i) (finances p (Option.CandidatePath.target candidate) i)
candidateFinance ledger candidate i =
  financePath ledger (Option.CandidatePath.admittedPath candidate) i
