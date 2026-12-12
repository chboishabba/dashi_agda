module DASHI.ComputerScience.HyperfabricFirstApplicablePassiveFibreExact where

-- Product-fibre specialization of the ORIGINAL ordered FRACTRAN relation.
-- Source support analysis must prove that every original guard and update
-- factors in this form before applying the theorem to a compiled table.
-- Source-written; kernel acceptance pending.

open import DASHI.Core.Prelude
import DASHI.Programmes.FRACDASHNumericInterpreterTargetExact as O

module PassiveFibre {Active Passive Rule : Set}
  (Applies : Active → Rule → Set)
  (apply : Active → Rule → Active) where

  activeOf : Active × Passive → Active
  activeOf (a , b) = a

  passiveOf : Active × Passive → Passive
  passiveOf (a , b) = b

  liftApplies : Active × Passive → Rule → Set
  liftApplies (a , b) r = Applies a r

  liftApply : Active × Passive → Rule → Active × Passive
  liftApply (a , b) r = apply a r , b

  liftStep :
    ∀ {rs x y} (p : Passive) →
    O.FirstApplicableStep Applies apply rs x y →
    O.FirstApplicableStep liftApplies liftApply rs (x , p) (y , p)
  liftStep p (O.choose-head yes) = O.choose-head yes
  liftStep p (O.skip-head no rest) = O.skip-head no (liftStep p rest)

  projectStep :
    ∀ {rs x y} →
    O.FirstApplicableStep liftApplies liftApply rs x y →
    O.FirstApplicableStep Applies apply rs (activeOf x) (activeOf y)
  projectStep {x = (a , b)} (O.choose-head yes) = O.choose-head yes
  projectStep {x = (a , b)} (O.skip-head no rest) =
    O.skip-head no (projectStep rest)

  passivePreserved :
    ∀ {rs x y} →
    O.FirstApplicableStep liftApplies liftApply rs x y →
    passiveOf x ≡ passiveOf y
  passivePreserved {x = (a , b)} (O.choose-head yes) = refl
  passivePreserved (O.skip-head no rest) = passivePreserved rest

  liftBlocked :
    ∀ {rs x} (p : Passive) →
    O.PrefixBlocked Applies x rs →
    O.PrefixBlocked liftApplies (x , p) rs
  liftBlocked {rs = []} p blocked = tt
  liftBlocked {rs = r ∷ rs} p (no , rest) =
    no , liftBlocked {rs = rs} p rest

  projectBlocked :
    ∀ {rs x} →
    O.PrefixBlocked liftApplies x rs →
    O.PrefixBlocked Applies (activeOf x) rs
  projectBlocked {rs = []} blocked = tt
  projectBlocked {rs = r ∷ rs} {x = (a , b)} (no , rest) =
    no , projectBlocked {rs = rs} {x = (a , b)} rest
