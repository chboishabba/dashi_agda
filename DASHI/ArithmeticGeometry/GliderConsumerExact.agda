module DASHI.ArithmeticGeometry.GliderConsumerExact where

-- DASHI extension of 606582547393e1eb97809789a0e60485f1c39cb2.
-- JMD SSP15 / Conway fixture in scripts/check_ssp15_life_compiler_20261212.py.
-- Gas owner scripts/ssp15_life_pattern_20261212.py. Numeric rows are data
-- verified by scripts/check_glider_consumer.py, not formal board executions.
-- See Docs/proofs/GliderConsumer.md for attribution and scope.
open import DASHI.Core.Prelude using
  (Nat; _×_; _,_; ⊥; ⊤; tt; _≡_; refl; cong; sym; trans; []; _∷_)
import DASHI.Core.ConsumerDescentMinimalObserverExact as D
import DASHI.Core.IndexedRelationalHyperfabricSpineExact as Spine
import DASHI.Core.IntersectionalNonFactorability as NF
import DASHI.Core.ConsumerFibreRepairExact as R
import DASHI.Core.ObserverRefinementLatticeExact as O
import DASHI.Core.ObserverFactorizedRefinementExact as F
import DASHI.Mathematics.Complexity.PNPHyperfabricConsumerExact as P
import DASHI.Reasoning.TypedHyperfabricCore as H
import DASHI.ArithmeticGeometry.GliderShtukaExact as G

-- The TOE spine asks for an explicit interpreter, whereas D.ConsumerSufficient
-- asks only for fibre equality. Transport the actual interpreter both ways.
toSpine : ∀ {X K A : Set} {k : X → K} {a : X → A} →
  D.FactorsThrough k a → Spine.ConsumerSufficient k a
toSpine f = NF.factorsThrough (F.factor f) (F.factorizes f)

fromSpine : ∀ {X K A : Set} {k : X → K} {a : X → A} →
  Spine.ConsumerSufficient k a → D.FactorsThrough k a
fromSpine f = F.factorizedRefinement (NF.interpretFlat f) (NF.factorisation f)

data Site : Set where
  original readout : Site

-- The edge demands agreement on the declared answer. The chosen section
-- fixes both vertex values to the same run and its actual observed key.
module Weld {X K A : Set} (key : X → K) (answer : X → A)
            (factor : D.FactorsThrough key answer) where
  module Epoch = P.Actual X ⊤ K A ⊤ (λ _ → key) (λ _ → answer) (λ _ → tt)

  spine : Spine.ConsumerSufficient key answer
  spine = toSpine factor

  sufficient : D.ConsumerSufficient key answer
  sufficient = D.factorsThroughImpliesFibreConstant factor

  closed : Epoch.closesAll tt
  closed = Epoch.preservesToClosure tt sufficient

  stalk : Site → Set
  stalk original = X
  stalk readout = K

  restrictAt : (s : Site) → stalk s → A
  restrictAt original = answer
  restrictAt readout = F.factor factor

  fabric : H.TypedHyperfabric Site ⊤
  fabric = record
    { vertexStalk = stalk
    ; edgeStalk = λ _ → A
    ; incidence = λ _ _ → ⊤
    ; restrict = λ {v} {_} _ → restrictAt v
    ; edgeProvenance = λ _ → "SSP15 / declared decoder" ∷ []
    ; edgeSalience = λ _ → 1
    ; fabricLabel = "Same input, same consumer"
    }

  values : X → (s : Site) → stalk s
  values x original = x
  values x readout = key x

  agree : (x : X) (s : Site) → restrictAt s (values x s) ≡ answer x
  agree x original = refl
  agree x readout = sym (F.factorizes factor x)

  section : X → H.GlobalSection fabric
  section x = record
    { vertexValue = values x
    ; edgeValue = λ _ → answer x
    ; compatible = λ {v} {_} _ → agree x v
    ; sectionReceipt = "source and decoded observation"
    }

-- A real use of the glider square, with arithmetic sections as the key.
nextFactors : D.FactorsThrough G.encode (λ x → G.encode (G.tick x))
nextFactors = F.factorizedRefinement G.transport (λ x → sym (G.square x))
module Next = Weld G.encode (λ x → G.encode (G.tick x)) nextFactors

-- A single three-element fibre. The full Boolean domain is checked separately.
data Row : Set where
  n66 n85 n187 : Row

output : Row → Nat
output _ = 187

gas : Row → Nat
gas n66 = 3264880
gas n85 = 1998880
gas n187 = 1972640

source : Row → Row
source x = x

collision : D.ConsumerNonDescentWitness output source
collision = D.consumerNonDescentWitness n66 n85 refl (λ ())

blocked : D.FactorsThrough output source → ⊥
blocked = D.nonDescentWitnessBlocksFactorization collision

mustSeparate : ∀ {B : Set} (tag : Row → B) →
  R.RefinementRepairs output tag source → tag n66 ≡ tag n85 → ⊥
mustSeparate tag = R.refinementRepairSeparatesWitness {refine = tag} collision

-- Three distinct answers cannot be recovered with a Boolean tag.
open import Agda.Builtin.Bool using (Bool; true; false)

three : (a b c : Bool) → (a ≡ b → ⊥) → (a ≡ c → ⊥) → (b ≡ c → ⊥) → ⊥
three true true _ ab _ _ = ab refl
three false false _ ab _ _ = ab refl
three true false true _ ac _ = ac refl
three false true false _ ac _ = ac refl
three true false false _ _ bc = bc refl
three false true true _ _ bc = bc refl

noBit : (b : Row → Bool) → R.RefinementRepairs output b source → ⊥
noBit b ok = three (b n66) (b n85) (b n187)
  (mustSeparate b ok)
  (R.refinementRepairSeparatesWitness {refine = b} ac ok)
  (R.refinementRepairSeparatesWitness {refine = b} bc ok)
  where
  ac : D.ConsumerNonDescentWitness output source
  ac = D.consumerNonDescentWitness n66 n187 refl (λ ())
  bc : D.ConsumerNonDescentWitness output source
  bc = D.consumerNonDescentWitness n85 n187 refl (λ ())

-- Use primitive equality to avoid successor expansion of large literals.
open import Agda.Builtin.Nat using (_==_)

decode : Nat × Nat → Row
decode (y , cost) with cost == 3264880 | cost == 1998880
... | true | _ = n66
... | false | true = n85
... | false | false = n187

roundTrip : (x : Row) → source x ≡ decode (output x , gas x)
roundTrip n66 = refl
roundTrip n85 = refl
roundTrip n187 = refl

gasFactors : D.FactorsThrough (O.pairObserver output gas) source
gasFactors = F.factorizedRefinement decode roundTrip

module Recovered = Weld (O.pairObserver output gas) source gasFactors
