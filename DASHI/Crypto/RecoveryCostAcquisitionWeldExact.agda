module DASHI.Crypto.RecoveryCostAcquisitionWeldExact where

-- Extend the EXISTING algorithm-relative cost, preserving its declared
-- units. Costs are for supplied observations/certificates, not a search
-- procedure or a classical/quantum conversion.
open import DASHI.Core.Prelude
import DASHI.Crypto.AlgorithmRelativeRecoveryCostExact as A

record Charged (architecture : A.RecoveryArchitecture) : Set where
  constructor charged
  field
    acquisition verification output : Nat

open Charged public

overhead : ∀ {a} → Charged a → Nat
overhead c = acquisition c + (verification c + output c)

total : ∀ {a} → Charged a → Nat
total {a} c = A.totalRecoveryCost a + overhead c

-- The already certified local saving pays an overhead increment only
-- when the arithmetic accounting witnesses exactly cover that increment.
netDrop : ∀ {cmp : A.ObservationCostComparison}
  (saving : A.ComputationalImprovement cmp)
  (before : Charged (A.before cmp)) (after : Charged (A.after cmp))
  (extra net : Nat) →
  overhead after ≡ extra + overhead before →
  A.CostDrop saving ≡ extra + net →
  total before ≡ total after + net
netDrop {cmp} saving before after extra net hOver hDrop =
  let b = A.totalRecoveryCost (A.after cmp)
      o = overhead before
  in
  trans (cong (_+ o) (A.dropAccounting saving))
    (trans (cong (λ d → (b + d) + o) hDrop)
      (trans (+-assoc b (extra + net) o)
        (trans (cong (b +_) (+-assoc extra net o))
          (trans (cong (λ z → b + (extra + z)) (+-comm net o))
            (trans (cong (b +_) (sym (+-assoc extra o net)))
              (trans (sym (+-assoc b (extra + o) net))
                (cong (λ z → (b + z) + net) (sym hOver))))))))

-- Local saving 7 can pay an overhead increment 4 and leave net 3.
example : total (charged {architecture = A.beneficialBefore} 0 0 0) ≡
  total (charged {architecture = A.beneficialAfter} 4 0 0) + 3
example = netDrop A.beneficialCostDrop (charged 0 0 0)
  (charged 4 0 0) 4 3 refl refl
