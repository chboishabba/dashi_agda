module DASHI.Physics.Motors.SmithFilsingerHistoryReturnBudgetExact where

-- DASHI normalized 599D / 451D history campaign arithmetic consumer.
-- Reuse ordered-product majorant owner; no ultrametric assumption.
-- Rational gates do not establish the continuous DDE interpretation.
-- Physical source/port work remains in the original independent owners.

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _<_)
open import Agda.Builtin.Bool using (true; Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String)
import DASHI.Physics.YangMills.BalabanUniformResidualMajorant as Majorant

-- Nonnegative rational with strictly positive denominator by construction.
record Ratio : Set where
  constructor ratio
  field
    numerator denominatorTail : Nat

den : Ratio → Nat
den x = suc (Ratio.denominatorTail x)

oneR zeroR : Ratio
oneR = ratio 1 0
zeroR = ratio 0 0

infixl 6 _+r_
infixl 7 _*r_
_+r_ : Ratio → Ratio → Ratio
ratio n d +r ratio m e =
  ratio (n * suc e + m * suc d) (d + e + d * e)

_*r_ : Ratio → Ratio → Ratio
ratio n d *r ratio m e = ratio (n * m) (d + e + d * e)

less : Ratio → Ratio → Bool
less x y = (Ratio.numerator x * den y) < (Ratio.numerator y * den x)

positive : Ratio → Bool
positive = less zeroR

len : List Ratio → Nat
len [] = zero
len (_ ∷ xs) = suc (len xs)

pow : Ratio → Nat → Ratio
pow x zero = oneR
pow x (suc n) = x *r pow x n

weighted : Ratio → List Ratio → Ratio
weighted g [] = zeroR
weighted g (x ∷ xs) = (x *r pow g (len xs)) +r weighted g xs

record ReturnBudget : Set where
  constructor returnBudget
  field
    tailProfile : List Ratio
    finalPower g e u : Ratio

-- c_0=1; tailProfile contains c_1,...,c_(p-1). p>=1.
powerCount : ReturnBudget → Nat
powerCount b = suc (len (ReturnBudget.tailProfile b))

linearCap : ReturnBudget → Ratio
linearCap b = (finalPower *r g) +r (pow g (powerCount b) *r e)
  +r ((e +r u) *r g *r weighted g (oneR ∷ tailProfile))
  where open ReturnBudget b

record TubeBudget : Set where
  constructor tubeBudget
  field
    remainder radius ambientRadius ambientCap bootstrapMargin branchMargin : Ratio

record StrictReturn (manifest : String) (b : ReturnBudget) : Set where
  constructor strictReturn
  field
    linearStrict : less (linearCap b) oneR ≡ true

record StrictTube (manifest : String) (b : ReturnBudget) (t : TubeBudget) : Set where
  constructor strictTube
  field
    linear : StrictReturn manifest b
    nonlinearStrict : less (linearCap b +r TubeBudget.remainder t) oneR ≡ true
    radiusPositive : positive (TubeBudget.radius t) ≡ true
    ambientPositive : positive (TubeBudget.ambientRadius t) ≡ true
    ambientInterior : less (TubeBudget.ambientRadius t) (TubeBudget.ambientCap t) ≡ true
    bootstrapPositive : positive (TubeBudget.bootstrapMargin t) ≡ true
    branchPositive : positive (TubeBudget.branchMargin t) ≡ true

-- This fixture is an arithmetic example only, not the original model.
exampleBudget : ReturnBudget
exampleBudget = returnBudget [] (ratio 1 3) oneR zeroR zeroR

exampleStrict : StrictReturn "synthetic-arithmetic-only" exampleBudget
exampleStrict = strictReturn refl

-- Analytic interface on an already selected history state and norm.
-- The numeric strictness gate above is intentionally NOT an inhabitant
-- of this interface. Actual real-valued continuous-history semantics
-- must supply the distance estimate and monotone embedding of its cap.
returnMajorantTransport :
  ∀ {State Bound : Set} →
  (order : Majorant.OrderedProduct Bound) →
  (T : State → State) →
  (distance : State → State → Bound) →
  (certifiedFactor targetFactor : Bound) →
  (∀ x y → Majorant.LessEqual order (distance (T x) (T y))
    (Majorant.multiply order certifiedFactor (distance x y))) →
  Majorant.LessEqual order certifiedFactor targetFactor →
  ∀ x y → Majorant.LessEqual order (distance (T x) (T y))
    (Majorant.multiply order targetFactor (distance x y))
returnMajorantTransport order T distance c q local factor x y =
  Majorant.transitive order (local x y)
    (Majorant.monotoneFirst order (distance x y) factor)
